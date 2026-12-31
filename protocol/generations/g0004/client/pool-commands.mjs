// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a pool. Nothing that gives something up is signed without the holder's figures: a redemption names its
// least payment and the most unpaid gain it gives up, and is in full or nothing unless `flags` says otherwise.
import {requestAddress} from './addresses.mjs';
import * as lp from './instructions/lp.mjs';
import {RECORD_OWNER, RECORD_SIZE, REQUEST_KIND, REQUEST_STATE, readRecord} from './pool-accounts.mjs';
import {SLIPPAGE_BPS, REDEEM_FLAGS, depositLimit, redemptionLimits, resolvedRedemption} from './pool-values.mjs';
import {TOO_LARGE} from './packet.mjs';
import {pricedAtLook} from './pool-snapshot.mjs';
import {Incomplete, newest, readable} from './reads.mjs';
import {depthLines, depthsOf, instructionsOf, looksOf, priceSource} from './price-steps.mjs';
import {behindPrices, need, refusal, withPrices} from './refreshed.mjs';
import {encodedRent} from './rent.mjs';
import {MARK_BEHIND, NO_LOOK, refuseOther, requestFor, sameRequest} from './requests.mjs';
import {balance, readInputs, tokenAccountOf, usable} from './site.mjs';

const U64 = (1n << 64n) - 1n;

/** The wallet's records of one kind in this pool. */
export async function recordsOf(site, node, kind, poolKey, wallet) {
  return (await newest(node, await node.list(site.wrapper, RECORD_SIZE[kind], RECORD_OWNER[kind], wallet)))
    .map(account => ({address: account.address, ...readable(readRecord(kind, account, site.wrapper), 'a record')}))
    .filter(record => record.pool === poolKey);
}

/** The first request number of the wallet that no request has. */
async function freeNonce(site, node, pool, wallet) {
  const taken = new Set((await recordsOf(site, node, 'request', pool.pool, wallet)).map(({nonce}) => nonce));
  let nonce = 0;
  while (taken.has(nonce)) nonce += 1;
  return nonce;
}

/** `--slippage` in percent, with at most two decimals. */
function slippageBps(text) {
  const [, whole, part = ''] = /^(\d{1,3})(?:\.(\d{1,2}))?$/.exec(text) ?? [];
  if (whole === undefined) throw new Error('--slippage is a percentage such as 1 or 0.5');
  const bps = BigInt(whole) * 100n + BigInt(part.padEnd(2, '0'));
  if (bps > 10_000n) throw new Error('--slippage is at most 100');
  return bps;
}
const percent = bps => `${bps / 100n}${bps % 100n ? `.${String(bps % 100n).padStart(2, '0').replace(/0$/, '')}` : ''}%`;

/** The limits that a redemption signs: those named, and the others from the slippage. */
async function signedLimits(view, {shares, minOut, maxForfeit, slippage}) {
  if (minOut !== undefined && maxForfeit !== undefined) {
    if (slippage !== undefined) throw new Error('name --slippage or --min and --max-forfeit, not both');
    return {minOut, maxForfeit};
  }
  const bps = slippage === undefined ? undefined : slippageBps(slippage);
  const {values, reason} = await view.snapshot();
  if (!values || shares === 0n || shares > values.total) {
    throw new Error(`name --min and --max-forfeit: ${reason ?? 'the requested shares are outside the current supply'}`);
  }
  const limits = redemptionLimits(values, {shares}, bps);
  if (maxForfeit === undefined && limits.neededBps !== null) throw new Error(`needs slippage of ${percent(limits.neededBps)}`);
  return {minOut: minOut ?? limits.minOut, maxForfeit: maxForfeit ?? limits.maxForfeit};
}

/**
 * The limits that a deposit signs: those named, and the others from the slippage. The largest loss is the amount times it,
 * built only while the pool is within it; the least number of shares is what the deposit buys now less it, and has to be
 * named where that is not known.
 */
async function depositLimits(view, {amount, minOut, maxLoss, slippage}) {
  if (maxLoss !== undefined && slippage !== undefined) throw new Error('name --slippage or --max-loss, not both');
  if (minOut !== undefined && maxLoss !== undefined) return {minOut, maxLoss};
  const bps = slippage === undefined ? SLIPPAGE_BPS : slippageBps(slippage);
  const {values, reason} = await view.snapshot();
  const now = values ? depositLimit(values, amount, bps) : {maxLoss: amount * bps / 10_000n, neededBps: null, minOut: null, returnReason: reason};
  if (maxLoss === undefined && now.neededBps !== null && now.neededBps > bps) throw new Error(`needs slippage of ${percent(now.neededBps)}`);
  if (minOut === undefined && now.minOut === null) throw new Error(`name the least number of shares you take (--min): ${now.returnReason}`);
  return {minOut: minOut ?? now.minOut, maxLoss: maxLoss ?? now.maxLoss};
}

const PRICES_FIRST = 'this transaction executes nothing, it only brings the market to the newest price of its source, so that a refused '
  + 'execution cannot take that back. Send it, then send `execute` again';
const NO_LOOK_NOW = 'the pool of the coin cannot be looked at now, or shows no price, and while there is a position the shares are priced only at a '
  + `look of the execution's slot (${NO_LOOK}): nothing is sent, ask again later`;

/**
 * How an execution goes now, `{code, prefix, instructions}` behind a look at most; or the price steps alone
 * (`pricesFirst`) where the market has not taken the newest price, in every round: a refusal of a transaction that holds
 * both would roll the price back with it, and the next one would meet the same. They are given only where they help: the
 * record and the crank bring no look. Else `code` is the refusal and `reason` says it.
 */
export async function executionPlan(site, node, wallet, pool, {steps, old}, execution) {
  const look = looksOf(steps);
  const now = await behindPrices(site, node, wallet, look, execution);
  if (now.code === null) return {code: null, prefix: now.prefix, instructions: [...instructionsOf(now.prefix), ...execution]};
  const lookless = pricedAtLook(pool) && !look.length;
  if (now.code === NO_LOOK || (lookless && now.code === MARK_BEHIND)) return {code: now.code, reason: old ? `${NO_LOOK_NOW} (${old})` : NO_LOOK_NOW};
  if (steps.length > look.length) {
    // Only simulated together, to tell whether the price is what is missing.
    const {code} = await node.simulate([...instructionsOf(steps), ...execution], wallet, []);
    if (code === null || code === MARK_BEHIND || (code === TOO_LARGE && now.code === MARK_BEHIND)) {
      return {code: null, pricesFirst: PRICES_FIRST, instructions: instructionsOf(steps)};
    }
  }
  return {code: now.code, reason: old ?? `the node refuses this now (${now.code}), with and without a new price`
    + (now.code === MARK_BEHIND ? ': the market has moved in this slot already: send it again in the next one' : '')};
}

/** A request read at the address that pool, wallet and number give has to say the same itself. */
export function ownRequest(record, pool, wallet) {
  if (record.pool !== pool || record.user !== wallet) throw new Incomplete('the node gave a request of another pool or wallet');
  return record;
}

/** The request that a command acts on, by `requestFor`: one that has a number is read at its address, so that no listing is needed. */
const requestOf = (site, node, wallet, pool, state, {nonce, choice}) => requestFor(choice, state, nonce, {
  all: () => recordsOf(site, node, 'request', pool.pool, wallet),
  numbered: async number => {
    const address = requestAddress(site.wrapper, pool.pool, wallet, number);
    const [account] = await node.load([address]);
    const record = readRecord('request', account, site.wrapper);
    return record ? [ownRequest({address, ...record}, pool.pool, wallet)] : [];
  },
});

/**
 * `rent` is the node's terms, read once for the transaction. `view` is the pool's of `pool-snapshot.mjs`: the limits that
 * a request signs come out of the same reading as the figures shown beside them, and `limits` of what is returned are
 * those limits.
 */
export const POOL_COMMANDS = {
  'request-redeem': async (site, node, wallet, {shares, held, minOut, maxForfeit, slippage, lot, nonce, flags, rent, userQuote, userShares}, pool, view) => {
    const amount = shares ?? held;
    const chosen = flags ?? REDEEM_FLAGS.takeFree;
    if (lot !== undefined) throw new Error('this pool has no lots: request-redeem does not take --lot here');
    if (!Number.isInteger(chosen) || chosen < 0 || chosen > (REDEEM_FLAGS.acceptZero | REDEEM_FLAGS.takeFree)) {
      throw new Error('--flags is 0 (in full or nothing), 1 (accept a payment of nothing), 2 (take what is free) or 3 (both)');
    }
    if (shares === undefined && held > 0n) {
      view.beside(userShares, account => {
        if (balance(account) !== held) throw new Incomplete('the share account changed while the pool was read');
      });
    }
    const limits = await signedLimits(view, {shares: amount, minOut, maxForfeit, slippage});
    return Object.assign([lp.requestRedeem(pool, {user: wallet, userQuote, userShares, shares: amount, flags: chosen, ...limits,
      nonce: nonce ?? await freeNonce(site, node, pool, wallet), fund: encodedRent(rent, RECORD_SIZE.request)})], {limits});
  },
  /** The way into the pool of a newer release: run `request-redeem` with that release's site left, then this one. */
  'request-deposit': async (site, node, wallet, {amount, minOut, maxLoss, slippage, nonce, rent, userQuote, userShares}, pool, view) => {
    need(amount, 'a deposit needs an amount');
    const limits = await depositLimits(view, {amount, minOut, maxLoss, slippage});
    return Object.assign([lp.requestDeposit(pool, {user: wallet, userQuote, userShares, amount, ...limits,
      nonce: nonce ?? await freeNonce(site, node, pool, wallet), fund: encodedRent(rent, RECORD_SIZE.request)})], {limits});
  },
  execute: async (site, node, wallet, {nonce, choice, named}, pool, view) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.pending, {nonce, choice});
    refuseOther('execute', named, record);
    // The figures are those of this request only if the reading behind them shows it.
    view.beside(record.address, account => sameRequest(record, readRecord('request', account, site.wrapper)));
    const prices = await view.prices();
    const execution = [lp.executeRequest(pool, {payer: wallet, request: record.address, record})];
    if (!prices.steps.length && !prices.old && !pricedAtLook(pool)) return execution;
    const {code, reason, prefix, pricesFirst, instructions} = await executionPlan(site, node, wallet, pool, prices, execution);
    if (code !== null) throw refusal(reason);
    if (pricesFirst) return Object.assign([...instructions], {pricesFirst});
    // The figures are read behind the steps that go with the execution, and no others.
    view.behind(prefix, prices.old);
    return instructions;
  },
  /** The owner gets the asset back on the account named, else on the recorded one, else on the usual one. */
  cancel: async (site, node, wallet, {nonce, choice, named}, pool) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.pending, {nonce, choice});
    const deposit = record.kind === REQUEST_KIND.deposit;
    refuseOther('cancel', named, record, deposit ? 'userQuote' : 'userShares');
    const [recorded, mint] = deposit ? [record.quoteAccount, pool.quoteMint] : [record.shareAccount, pool.shareMint];
    let destination = deposit ? named.userQuote : named.userShares;
    const usual = tokenAccountOf(wallet, mint);
    if (destination === undefined && recorded !== usual && !usable((await node.load([recorded]))[0], wallet, mint)) destination = usual;
    return [lp.cancelRequest(pool, {caller: wallet, request: record.address, record, destination})];
  },
  collect: async (site, node, wallet, {nonce, choice, userQuote, userShares}, pool) => {
    const record = await requestOf(site, node, wallet, pool, REQUEST_STATE.collectible, {nonce, choice});
    return [lp.collectRequest(pool, {owner: wallet, request: record.address, quoteAccount: userQuote, shareAccount: userShares})];
  },
  'settle-fees': async (site, node, wallet, args, pool, view) => {
    const {steps, old} = await view.prices();
    return withPrices(site, node, wallet, steps, [lp.settleFees(pool)], old);
  },
  /**
   * What brings the coin's market to a current price: the source's look or reading, the record and the crank. Anyone may
   * send it. After a silence of a pool source a few of these, some seconds apart, make it publish again.
   */
  price: async (site, node, wallet, args, pool, view) => {
    const {steps} = await view.prices();
    if (steps.length) return instructionsOf(steps);
    const source = await priceSource(node, pool.price);
    throw refusal(source?.pyth ? 'the Pyth publication cannot be copied: it is too old, or not newer than the stored one'
      : ['the pool cannot be looked at now: nothing to send', ...depthLines(await depthsOf(node, pool.price))].join('\n'));
  },
  redeem: async (site, node, wallet, {shares, held, minOut, flags, userQuote, userShares}, pool) => {
    const chosen = flags ?? 0;
    let amount = shares ?? held;
    if (minOut === undefined) {
      const {inputs, others: [holder]} = await readInputs(site, node, pool, [userShares]);
      amount = shares ?? balance(holder);
      const found = resolvedRedemption(inputs, await node.clock(), amount, {held: amount, flags: REDEEM_FLAGS.acceptZero});
      const figure = found.waits ? found.waits.reason : `now ${amount} shares pay ${found.pay}`;
      throw new Error(`name the least you take (--min): ${figure}`);
    }
    return [lp.redeemResolved(pool, {holder: wallet, holderShares: userShares, holderQuote: userQuote, shares: amount, minOut, flags: chosen})];
  },
};
