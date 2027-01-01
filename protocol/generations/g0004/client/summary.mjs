// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a transaction does, read out of the instructions that are about to be signed and, where they only name a record,
// out of that record. An instruction that cannot be read here is not signed.
import {ALT_PROGRAM} from './close-table.mjs';
import {PRICE_SIZE} from './price-steps.mjs';
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {ATA_PROGRAM, TOKEN_PROGRAM, curveAddresses, slotAddress} from './addresses.mjs';
import {CURVE_SIZE} from './curve-accounts.mjs';
import {KINDS, offerKey, termsOf} from './offer.mjs';
import {unpack} from './bytes.mjs';
import {readPurchase} from './purchase.mjs';
import {lotPayment} from './lots.mjs';
import {RECORD_SIZE, REQUEST_KIND, readRecord} from './pool-accounts.mjs';
import {depositPreview, redemptionPreview} from './pool-snapshot.mjs';
import {REDEEM_EXIT_FEE_BPS, REDEEM_FLAGS, redemptionLimitsForBurn} from './pool-values.mjs';
import {OWN_EXECUTION, WAITING, executionReturnReason, sameRequest} from './requests.mjs';
import {TOKEN_ACCOUNT_SIZE} from './site.mjs';

const key32 = (data, at) => unpack('key', data, at);
const u8 = (data, at) => data.readUInt8(at);
const u16 = (data, at) => data.readUInt16LE(at);
const u32 = (data, at) => data.readUInt32LE(at);
const u64 = (data, at) => data.readBigUInt64LE(at);
const step = (does, fields = {}) => ({does, ...fields});
const funds = (what, size, lamports) => ({for: what, size, lamports});

/** Sizes of the accounts that every opening creates, and of the offer's slot, which its first one creates. */
const OPENING_SIZE = {curve: CURVE_SIZE, 'share mint': 82, 'reserve escrow': TOKEN_ACCOUNT_SIZE, 'fee escrow': TOKEN_ACCOUNT_SIZE};
const SLOT_SIZE = 160;
const OPENING_BYTES = 105;
/** How the pool fills, as it is told to whoever signs. */
const POOL_FILLS = kind => (kind === KINDS.fair ? 'at one price' : 'along the price path');

function curveTerms(site, address, epoch, chosen, action) {
  if (!chosen) throw new Error(`a ${action} without the terms of its curve is not signed`);
  const terms = termsOf(chosen);
  const coin = site.mint;
  if (address !== curveAddresses(site.curve, offerKey({coin, ...terms}), epoch).curve) {
    throw new Error(`a ${action} on a curve that is not the one of the chosen terms is not signed`);
  }
  return {curve: address, coin, epoch, targetUsdcBaseUnits: terms.target, curveFeeBps: terms.curveFee, tradingFeeBps: terms.tradingFee,
    leverage: terms.leverage, priceAccount: terms.priceAccount, poolFills: POOL_FILLS(terms.kind)};
}

const CURVE = {
  0: ({site, data, key, keys, fund, terms}) => {
    if (data.length !== OPENING_BYTES) throw new Error('an opening that does not name all its terms is not signed');
    const signed = termsOf({target: u64(data, 59), curveFee: BigInt(u16(data, 67)), tradingFee: BigInt(u16(data, 69)),
      leverage: BigInt(u8(data, 71)), priceAccount: key32(data, 72), kind: BigInt(u8(data, 104))});
    if (terms && Object.entries(signed).some(([name, value]) => terms[name] !== value)) throw new Error('an opening with other terms than those chosen is not signed');
    const coin = key32(data, 1);
    const offer = offerKey({coin, ...signed});
    const [base, perByte] = [u64(data, 35), u64(data, 43)];
    for (const [what, size] of Object.entries(OPENING_SIZE)) fund(funds(what, size, base + perByte * BigInt(size)));
    const epoch = u16(data, 33);
    if (key(1) !== curveAddresses(site.curve, offer, epoch).curve || key(9) !== slotAddress(site.register, offer) || key(11) !== coin
      || keys !== 14 || key(13) !== signed.priceAccount) {
      throw new Error('an opening whose accounts are not those of its terms is not signed');
    }
    if (epoch === 0) fund(funds("offer's slot", SLOT_SIZE, u64(data, 51)));
    return step('opens a curve', {...curveTerms({...site, mint: coin}, key(1), epoch, signed, 'opening'), payer: key(0),
      shareMint: key(2), reserveEscrow: key(3), feeEscrow: key(4)});
  },
  2: ({site, data, key, terms, overtaken}) => {
    // A purchase names only the curve. Its terms are told if they give that address, and nothing is signed otherwise.
    const {net, maxSpend, minShares, epoch, release} = readPurchase(data);
    return step('buys shares of the curve', {...curveTerms(site, key(1), epoch, terms ?? site.terms, 'purchase'),
      ...(overtaken && {curvePhase: 'overtaken'}),
      releaseVersion: release, usdcBaseUnits: net, mostUsdcBaseUnits: maxSpend, leastShares: minShares, paidFrom: key(6), sharesTo: key(3)});
  },
  3: ({site, data, key, terms, released}) => {
    if (data.length !== 18 || u8(data, 17) > 1) throw new Error('a sale in another layout is not signed');
    const market = released ? {} : curveTerms(site, key(1), site.epoch, terms ?? site.terms, 'sale');
    return step('sells shares to the curve', {...market, shares: u64(data, 1), from: key(3), leastUsdcBaseUnits: u64(data, 9), paidTo: key(6),
      acceptsNothing: u8(data, 17) === 1});
  },
  5: ({key}) => step('reopens the curve', {curve: key(0)}),
};

/** The two marks that anyone may put in front of an opening. The Register refuses them in any other form. */
const marks = (does, count) => ({data, key, keys}) => {
  if (data.length !== 1 || keys !== count) throw new Error('a mark of the Register in another form is not signed');
  return step(does, {record: key(1), market: key(4), pool: key(5)});
};
const REGISTER = {
  10: marks('marks the market as ended, so that its offer can get a new curve', 6),
  13: marks('marks the pool as emptied, so that its offer can get a new curve', 7),
};

/** What a request holds and is owed, as its record on the chain says. */
async function recordAt(site, node, kind, address) {
  const [account] = await node.load([address]);
  const record = readRecord(kind, account, site.wrapper);
  if (!record) throw new Error(`there is no such ${kind} at ${address}`);
  return record;
}
const heldByRequest = record => `${record.amount} ${record.kind === REQUEST_KIND.deposit ? 'USDC base units' : 'shares'}`;

async function requestAt(site, node, address, pool, known) {
  const [account] = await node.load([address]);
  const record = readRecord('request', account, site.wrapper);
  if (known?.address === address) sameRequest(known, record);
  if (!record) throw new Error(`there is no such request at ${address}`);
  if (record.pool !== pool) throw new Error(`the request at ${address} belongs to another pool`);
  return record;
}

async function redemptionFields(limits, snapshot) {
  const {shares, minOut, maxForfeit, flags} = limits;
  const partial = (flags & REDEEM_FLAGS.takeFree) !== 0;
  const signed = {shares, burnedAtMostShares: shares, flags, redemptionMode: partial ? 'take what is free' : 'in full or nothing',
    acceptsNothing: (flags & REDEEM_FLAGS.acceptZero) !== 0,
    forAllRequestedShares: {leastUsdcBaseUnits: minOut, mostUnpaidGainGivenUpUsdcBaseUnits: maxForfeit},
    exitFeeBps: REDEEM_EXIT_FEE_BPS};
  signed.waiting = WAITING;
  if (partial) signed.partialFillRule = 'Multiply each signed limit by shares burned / shares requested. '
    + 'Round the least payment up and the largest unpaid gain given up down.';
  if (snapshot) {
    const {pricedAt, ...read} = await snapshot();
    const preview = redemptionPreview(read, limits);
    if (pricedAt) signed.pricedAt = pricedAt;
    signed.atCurrentMark = preview.sharesBurned > 0n
      ? {...preview, limitsForSharesBurned: redemptionLimitsForBurn(limits, preview.sharesBurned)} : preview;
  }
  return signed;
}

/** What a deposit within `limits` gives at the pool's snapshot, and where that was read. */
async function depositFields(limits, snapshot) {
  const {pricedAt, ...read} = await snapshot();
  return {...(pricedAt && {pricedAt}), atCurrentMark: depositPreview(read, limits)};
}

/** The Wrapper's instructions. Those that the released line's table does not replace name the same accounts in the same
    places there, but for the mint reference, which the released line has behind the Core program. */
const WRAPPER = {
  7: ({site, data, key, released}) => {
    const shares = u64(data, 1);
    return step('redeems shares of an ended market', {shares, from: key(released ? 14 : 13), leastUsdcBaseUnits: u64(data, 9),
      paidTo: key(released ? 15 : 14), flags: u8(data, 17), ...(!released && {coin: site.mint, pool: key(1), market: key(3),
        burnedAtMostShares: shares, exitFeeBps: 0n, sharesKeptOnSuccess: 0n})});
  },
  9: ({site, key}) => step('settles the fees of the pool', {coin: site.mint, pool: key(0), market: key(1)}),
  12: async ({site, data, key, keys, fund, released, snapshot}) => {
    if (!released && (data.length !== 37 || keys !== 11)) throw new Error('a deposit request in another layout is not signed');
    fund(funds('request', RECORD_SIZE.request, u64(data, 21)));
    const record = {amount: u64(data, 1), minOut: u64(data, 9), ...(!released && {maxLoss: u64(data, 29)})};
    return step('asks to deposit', {coin: site.mint, pool: key(1), market: key(2), usdcBaseUnits: record.amount, from: key(5),
      leastShares: record.minOut, sharesTo: key(6), nonce: u32(data, 17), request: key(4),
      ...(!released && {maxLossUsdcBaseUnits: record.maxLoss, waiting: WAITING,
        ...(snapshot && await depositFields(record, snapshot))})});
  },
  16: async ({site, data, key, keys, fund, snapshot}) => {
    if (data.length !== 38 || keys !== 10 || u8(data, 17) > 3) throw new Error('a redemption request in another layout is not signed');
    const limits = {shares: u64(data, 1), minOut: u64(data, 9), flags: u8(data, 17), maxForfeit: u64(data, 22)};
    fund(funds('request', RECORD_SIZE.request, u64(data, 30)));
    return step('asks to redeem', {coin: site.mint, pool: key(1), market: key(2), ...await redemptionFields(limits, snapshot),
      from: key(5), paidTo: key(6), sharesReturnedTo: key(5), nonce: u32(data, 18), request: key(4)});
  },
  17: ({key}) => step('asserts the position, or the transaction fails', {portfolio: key(0), market: key(1)}),
  25: ({key}) => step('brings the market to the price of this slot', {market: key(0)}),
  21: async ({site, node, key, released, marketState, snapshot, record: known}) => {
    const at = released ? 14 : 13;
    const record = await requestAt(site, node, key(at), key(1), known);
    const fields = {coin: site.mint, pool: key(1), market: key(3), nonce: record.nonce,
      request: key(at), holds: heldByRequest(record), usdcTo: key(at + 2), sharesTo: key(at + 3)};
    const deposit = record.kind === REQUEST_KIND.deposit;
    if (released) return step('executes a request', {...fields, leastReceived: `${record.minOut} ${deposit ? 'shares' : 'USDC base units'}`});
    const slot = marketState === 'active' ? (await node.clock()).slot : undefined;
    const returnReason = executionReturnReason(marketState, record, slot);
    if (returnReason) return step('returns a request', {...fields, returns: heldByRequest(record), returnReason});
    // The signer of an execution is the first account. What the holder's own one does is decided by what holds then.
    const own = preview => preview?.returnReason && key(0) === record.user && {outcome: OWN_EXECUTION};
    if (deposit) {
      const priced = snapshot && await depositFields(record, snapshot);
      return step('executes a deposit request', {...fields,
        outcome: `At least ${record.minOut} shares, max loss ${record.maxForfeit} USDC base units, or the deposit back.`,
        ...priced, ...own(priced?.atCurrentMark)});
    }
    const redemption = await redemptionFields({...record, shares: record.amount}, snapshot);
    return step('executes a request', {...fields, ...redemption, ...own(redemption.atCurrentMark)});
  },
  22: async ({site, node, key, released, record: known}) => {
    const at = released ? 5 : 4;
    const record = await requestAt(site, node, key(at), key(1), known);
    return step('cancels a request', {coin: site.mint, pool: key(1), market: key(2), nonce: record.nonce,
      request: key(at), returns: heldByRequest(record), to: key(at + 3)});
  },
  23: async ({site, node, key, record: known}) => {
    const record = await requestAt(site, node, key(2), key(1), known);
    return step('collects what a request owes', {coin: site.mint, pool: key(1), nonce: record.nonce,
      request: key(2), usdcBaseUnits: record.owedQuote, shares: record.owedShares, usdcTo: key(5), sharesTo: key(6)});
  },
};

/** The orders of a trade with a matcher that ask for something. Core reads one for each of the `markets` passed. */
const ORDER_SIZE = 18;
const TRADE_ACCOUNTS = 7;
function ordersOf(data, markets, key) {
  if (data.length !== 1 + ORDER_SIZE * markets) throw new Error('a trade whose data are not one order for each market is not signed');
  return Array.from({length: markets}, (_, i) => {
    const at = 1 + i * ORDER_SIZE;
    return {market: key(TRADE_ACCOUNTS + i), side: u8(data, at + 1) ? 'buys' : 'sells', contracts: u64(data, at + 2), worstPrice: u64(data, at + 10)};
  }).filter(order => order.contracts > 0n);
}

/** Core's instructions of this line. */
const CORE = {
  7: ({data, key, keys, released}) => step('withdraws', {usdcBaseUnits: u64(data, 1), from: key(1), paidTo: key(3),
    ...(!released && {dex: key(0), markets: Array.from({length: keys - 7}, (_, i) => key(i + 7))})}),
  10: ({key, keys}) => step('refreshes a portfolio', {portfolio: key(1), dex: key(0), markets: Array.from({length: keys - 2}, (_, i) => key(i + 2))}),
  12: ({key, keys}) => step('liquidates what cannot bear its loss; Core takes its fee from that portfolio', {portfolio: key(1), dex: key(0),
    markets: Array.from({length: keys - 2}, (_, i) => key(i + 2))}),
  13: ({key}) => step('clears a position', {portfolio: key(1), market: key(0)}),
  14: ({key}) => step('winds the market down', {market: key(0)}),
  16: ({key}) => step('resolves the market', {market: key(0)}),
  17: ({key}) => step('claims the gain of a portfolio', {portfolio: key(1), market: key(0)}),
  23: ({data, key, keys}) => step('trades against the pool', {portfolio: key(1), orders: ordersOf(data, keys - TRADE_ACCOUNTS, key)}),
};
/** Core's instructions of the released line that its commands send. */
const RELEASED_CORE = {
  7: CORE[7],
  10: ({key}) => step('refreshes a position', {portfolio: key(2), market: key(1)}),
  23: ({data, key}) => {
    // The side byte names the holder's side in a closing fill (mode 1), and in a hand-over whether the holder buys.
    const sells = u8(data, 2) === 1 ? u8(data, 3) === 1 : u8(data, 3) === 0;
    const order = {side: sells ? 'sells' : 'buys', contracts: u64(data, 4), worstPrice: u64(data, 12)};
    return step('closes against the pool', {portfolio: key(1), market: key(6), orders: [order]});
  },
  13: ({key}) => step('clears a position', {portfolio: key(2), market: key(1)}),
  14: ({key}) => step('winds the market down', {market: key(0)}),
  16: ({key}) => step('resolves the market', {market: key(1)}),
  17: ({key}) => step('claims the gain of a portfolio', {portfolio: key(2), market: key(1)}),
};

/** What the released Wrapper's records say beyond its instruction. */
const RELEASED_WRAPPER = {
  13: ({data, key, fund}) => {
    fund(funds('record of the settlement, which stays', RECORD_SIZE.epochEnd, u64(data, 1)));
    return step('settles the locked shares', {record: key(15)});
  },
  16: ({data, key, keys, fund}) => {
    const [base, perByte] = [u64(data, 34), u64(data, 42)];
    const locks = keys > 10;
    fund(funds('request', RECORD_SIZE.request, base + perByte * BigInt(RECORD_SIZE.request)));
    if (locks) fund(funds('lot', RECORD_SIZE.lot, base + perByte * BigInt(RECORD_SIZE.lot)));
    return step('asks to redeem', {shares: u64(data, 1), from: key(5), leastUsdcBaseUnits: u64(data, 9), mostUnpaidGainGivenUp: u64(data, 26),
      flags: u8(data, 17), paidTo: key(6), sharesReturnedTo: key(5), nonce: u32(data, 22), request: key(4),
      ...(locks && {lot: u32(data, 18), lotAccount: key(10)})});
  },
  14: async ({site, node, key}) => {
    const lot = await recordAt(site, node, 'lot', key(2));
    const [end] = await node.load([key(3)]);
    if (!end) throw new Error('the settlement of this lot cannot be read, so no payment is told');
    return step('collects the payment for locked shares', {lot: lot.number, lockedShares: lot.lock,
      usdcBaseUnits: lotPayment(lot, decodeAccount('epochEnd', end.data)), paidTo: key(5)});
  },
};

const ADAPTER = {1: ({key}) => step('brings the recorded price to the market', {market: key(1)}),
  2: ({key}) => step('records the published price', {from: key(1)})};

/** The matcher's `CheckMark`, which a fill that adds to the pool's position needs in its slot. */
const MATCHER = {3: ({key}) => step('checks that the market is at its current price', {market: key(2), from: key(4)})};

/** The price program's look and reading of Pyth: no signer, nothing but the price account is written. */
const PRICE_MAGIC = 0xcdf47e9d6323f122n;
const PRICE_PROGRAM = {2: ({key}) => step('looks at the pool for the price', {price: key(0)}),
  3: ({key}) => step('looks at the two pools for the price', {price: key(0)}),
  5: ({key}) => step('copies the publication of Pyth', {price: key(0)})};

/** Whether `programId` is the program of the price record that the instruction's first account is. */
async function readsPrice(node, {programId, data, keys}) {
  if (data.length !== 1 || !PRICE_PROGRAM[data[0]] || keys.some(k => k.isSigner) || keys.slice(1).some(k => k.isWritable)) return false;
  const [account] = await node.load([keys[0].pubkey]);
  return account?.owner === programId && account.data.length === PRICE_SIZE && account.data.readBigUInt64LE(0) === PRICE_MAGIC;
}

/**
 * `summary`, one entry for each instruction, and `accounts` that are created, with the lamports the packet names. An opening is
 * told only if its accounts are those of the terms in the packet, and if these are `terms`, where the caller names the chosen ones.
 * `snapshot()` is the pool's reading that the packet's limits were computed from (`pool-snapshot.mjs`), `record` the request as
 * it was chosen for the packet: a request that says anything else by now is not told, and nothing is signed.
 */
export async function describe(site, node, instructions, {released = false, terms = null, overtaken = false, scope = {},
  marketState, snapshot, record} = {}) {
  const summary = [];
  const accounts = [];
  const tables = new Map([[site.register, REGISTER], [site.curve, CURVE],
    [site.wrapper, released ? {...WRAPPER, ...RELEASED_WRAPPER} : WRAPPER], [site.core, released ? RELEASED_CORE : CORE],
    [site.adapterProgram, ADAPTER], ...(released ? [] : [[site.matcherProgram, MATCHER]])]);
  for (const instruction of instructions) {
    const {programId, data, keys} = instruction;
    const key = i => keys[i].pubkey;
    if (programId === ATA_PROGRAM && data.length === 1 && data[0] === 1 && keys.length === 6 && keys[5].pubkey === TOKEN_PROGRAM) {
      summary.push({...scope, ...step('creates your token account', {account: key(1), mint: key(3)})});
      accounts.push(funds(`token account ${key(1)}`, TOKEN_ACCOUNT_SIZE));
      continue;
    }
    if (programId === ALT_PROGRAM && data.length >= 4 && [0, 2].includes(data.readUInt32LE(0))) {
      const created = data.readUInt32LE(0) === 0;
      const added = created ? 0 : Number(data.readBigUInt64LE(4));
      summary.push({...scope, ...step(created ? 'creates a lookup table that you can deactivate and close later'
        : `adds ${added} addresses to the lookup table`, {table: key(0)})});
      // one account, and one rent: what the same packet writes into the table that it creates adds to its size
      const table = accounts.find(account => account.for === `lookup table ${key(0)}`);
      if (table) table.size += 32 * added;
      else accounts.push(funds(`lookup table ${key(0)}`, created ? 56 : 32 * added));
      continue;
    }
    const read = tables.has(programId) || released || !await readsPrice(node, instruction) ? tables.get(programId)?.[data[0]]
      : PRICE_PROGRAM[data[0]];
    if (!read) throw new Error(`an instruction of ${programId} cannot be told, so it is not signed`);
    const entry = await read({site, node, data, key, terms, overtaken, released, marketState, snapshot, record,
      keys: keys.length, fund: account => accounts.push(account)});
    summary.push({...scope, ...entry});
  }
  return {summary, accounts};
}
