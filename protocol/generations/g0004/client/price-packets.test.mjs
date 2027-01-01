// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The bytes of the transactions that take a `Refresh` of a pool price, for the pairs of pool kinds. The legacy message
// of the client has 1,232 bytes: a longer account list or one instruction more in one of these fails here.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import test from 'node:test';
import {compileLegacy, compileV0, encodeBase58} from '../../../../client/lib/solana.mjs';
import {COMPUTE_BUDGET_PROGRAM, SYSTEM_PROGRAM, TOKEN_PROGRAM} from './addresses.mjs';
import {pack} from './bytes.mjs';
import {recordPrice} from './instructions/adapter.mjs';
import * as core from './instructions/core.mjs';
import * as lp from './instructions/lp.mjs';
import {open} from './instructions/curve.mjs';
import {readonly, signer, writable} from './instructions/metas.mjs';
import {offerKey} from './offer.mjs';
import {markResolved} from './reopen.mjs';
import {sourceRecord} from './exit-fixtures.mjs';
import {MINTS, PRICE_OP, QUOTE_MINTS, VENUE, filled, initPrice} from './instructions/price.mjs';
import {checkMark} from './matcher.mjs';
import {UNITS, computeLimit, fits, openingTransactions} from './packet.mjs';
import {tableAddresses} from './close-table.mjs';

const k = name => encodeBase58(createHash('sha256').update(name).digest());
const [wallet, priceProgram, price, wrapper, coreProgram, dex, adapterProgram, adapter, authority, market, matcher,
  context, taker, maker, pool, shareMint, portfolio, rewardRecipient, feeEscrow, depositEscrow, shareEscrow, vault,
  quoteMint, user, userQuote, userShares, request, config] = ['wallet', 'price program', 'price', 'wrapper', 'core',
  'dex', 'adapter program', 'adapter', 'authority', 'market', 'matcher', 'context', 'taker', 'maker', 'pool',
  'share mint', 'portfolio', 'reward', 'fee', 'deposit escrow', 'share escrow', 'vault', 'quote mint', 'user',
  'user quote', 'user shares', 'request', 'config'].map(k);

// The longest start of a price account with its opening, with a priority fee, and the same with the mark of the last
// market, which then goes before them.
const LONGEST = {opening: 1203, marked: 1373};
// The places that a pool of each kind takes, `null` for one that is not read. Only the first two kinds are read by the
// program today; the others state the layout that their readers are to keep.
const FOUR = ['pool', 'vault a', 'vault b', 'lp mint'];
const THREE = ['pool', 'vault a', 'vault b', null];
const PLACES = {v4: FOUR, cpmm: FOUR, pumpswap: FOUR, dlmm: ['pair', 'bins', 'vault x', 'vault y'],
  whirlpool: THREE, clmm: THREE, dammv2: THREE};
/** PumpSwap's pause bits stand in one account for all its pools, which takes the shared place. */
const refresh = kinds => {
  const places = [...kinds.flatMap((kind, leg) => PLACES[kind].map(name => name && k(`${kind} ${leg} ${name}`))),
    kinds.includes('pumpswap') ? config : null];
  return {programId: priceProgram, keys: [writable(price), ...filled(priceProgram, places).map(readonly)],
    data: pack(['u8', kinds.length > 1 ? PRICE_OP.refreshHop : PRICE_OP.refresh])};
};

const at = {adapterProgram, adapterState: adapter, oracleAuthority: authority};
const steps = kinds => [refresh(kinds), recordPrice({...at, adapter, feed: price, format: 1}),
  lp.refreshIfStale({wrapper, core: coreProgram, market}, at)];
/** A trade with the pool that opens or closes: the mark check, both refreshes and the two assertions. */
const trade = kinds => {
  const around = lp.assertPortfolio({wrapper, market}, {portfolio: taker, mask: 3, marketId: 1n, side: 1, quantity: 1n,
    pendingProfit: 0n, freeCapital: 0n, backing: 0n, effective: 1n});
  return [...steps(kinds), checkMark({program: matcher, context, portfolio: maker, market, adapter, price}),
    core.refreshPortfolio({core: coreProgram, dex, portfolio: maker, markets: [market]}),
    core.refreshPortfolio({core: coreProgram, dex, portfolio: taker, markets: [market]}), around,
    core.tradeWithMatcher({core: coreProgram, dex, taker, takerOwner: wallet, maker, matcher, context,
      orders: [{market, onlyReduces: true, takerBuys: false, quantity: 1n, limit: 1n}]}), around];
};
/** The execution of a waiting deposit or withdrawal. */
const execute = kinds => [...steps(kinds), lp.executeRequest({wrapper, pool, shareMint, market, portfolio, price,
  rewardRecipient, feeEscrow, depositEscrow, shareEscrow, dex, vault, quoteMint, tokenProgram: TOKEN_PROGRAM,
  core: coreProgram}, {payer: wallet, request, record: {user, quoteAccount: userQuote, shareAccount: userShares}})];

/** `SetComputeUnitPrice`, which a wallet may add. */
const unitPrice = {programId: COMPUTE_BUDGET_PROGRAM, keys: [], data: pack(['u8', 3], ['u64', 1n])};
const bytes = instructions => compileLegacy([computeLimit(UNITS), unitPrice, ...instructions], wallet, '1'.repeat(32))
  .message.length + 65;

// trade, execute, look alone
const TABLE = {
  'v4': [953, 1099, 388],
  'v4+v4': [1085, 1231, 520],
  'cpmm+cpmm': [1085, 1231, 520],
  'pumpswap': [985, 1131, 420],
  'pumpswap+whirlpool': [1085, 1231, 520],
  'pumpswap+clmm': [1085, 1231, 520],
  'pumpswap+dammv2': [1085, 1231, 520],
  'dlmm+v4': [1085, 1231, 520],
  'dlmm+dlmm': [1085, 1231, 520],
  'v4+whirlpool': [1053, 1199, 488],
  'whirlpool+whirlpool': [1053, 1167, 488],
};
// pairs that do not fit, which `Init` is to refuse
const TOO_LONG = {'pumpswap+v4': 1263, 'pumpswap+cpmm': 1263, 'pumpswap+pumpswap': 1263, 'pumpswap+dlmm': 1263};

test('every accepted pair of pool kinds fits the packet with a trade and with an execution', () => {
  for (const [pair, sizes] of Object.entries(TABLE)) {
    const kinds = pair.split('+');
    for (const order of [kinds, [...kinds].reverse()]) {
      assert.deepEqual([trade, execute, kinds => [refresh(kinds)]].map(of => bytes(of(order))), sizes, order.join('+'));
    }
    assert.ok(Math.max(...sizes) <= 1232, pair);
  }
});

test('PumpSwap beside a pool of four places does not fit an execution', () => {
  for (const [pair, size] of Object.entries(TOO_LONG)) assert.equal(bytes(execute(pair.split('+'))), size, pair);
});

const usdcMint = QUOTE_MINTS.usdc;
const hopAccounts = JSON.parse(readFileSync(new URL('../harness/fixtures/price_accounts.json', import.meta.url)));
/** A listed second pool, as it is recorded from Mainnet. */
const listed = (name, venue) => ({address: hopAccounts[name].address, venue,
  data: Buffer.from(hopAccounts[name].data, 'hex')});
const HOPS = {v4: listed('pool.solusdc', VENUE.raydiumV4), whirlpool: listed('whirl.solusdc', VENUE.whirlpool),
  clmm: listed('clmm.solusdc', VENUE.raydiumClmm)};
const FIRSTS = {v4: VENUE.raydiumV4, cpmm: VENUE.raydiumCpmm, whirlpool: VENUE.whirlpool, pumpswap: VENUE.pumpSwap,
  dlmm: VENUE.meteoraDlmm, clmm: VENUE.raydiumClmm, dammv2: VENUE.meteoraDamm};
/** A first pool of `venue` against `quote` whose every account is one more key of the packet: a Whirlpool has adaptive
 * fees and so its `Oracle`. */
const first = (kind, quote, coin) => {
  const venue = FIRSTS[kind];
  const data = Buffer.alloc(1544);
  const [one, two] = MINTS[venue];
  data.set(pack(['key', coin]), one);
  data.set(pack(['key', quote]), two);
  const vaults = {[VENUE.raydiumV4]: [336, 368, 464], [VENUE.raydiumCpmm]: [72, 104, 136], [VENUE.whirlpool]: [133, 213],
    [VENUE.pumpSwap]: [139, 171, 107], [VENUE.meteoraDlmm]: [152, 184], [VENUE.raydiumClmm]: [137, 169],
    [VENUE.meteoraDamm]: [232, 264]}[venue];
  vaults.forEach((at, place) => data.set(pack(['key', k(`${kind} account ${place}`)]), at));
  if (venue === VENUE.whirlpool) data.writeUInt16LE(64, 41);
  const size = {[VENUE.raydiumV4]: 752, [VENUE.raydiumCpmm]: 637, [VENUE.whirlpool]: 653, [VENUE.pumpSwap]: 301,
    [VENUE.meteoraDlmm]: 904, [VENUE.raydiumClmm]: 1544, [VENUE.meteoraDamm]: 1112}[venue];
  return {address: k(`${kind} pool`), venue, data: data.subarray(0, size)};
};

test('the start of a price account and the opening fit one transaction for every route that the program takes', () => {
  const coin = k('coin');
  const [register, curve] = [k('register'), k('curve program')];
  const platform = {curve, register, quoteMint, tokenProgram: TOKEN_PROGRAM, priceProgram};
  const opened = open(platform, {coin, epoch: 1, payer: wallet, rentBase: 1n, rentPerByte: 1n, slotFund: 1n,
    lastInstance: k('last market record'), target: 500_000_000n, curveFee: 95n, tradingFee: 25n, leverage: 3n, kind: 0n,
    priceAccount: price, source: sourceRecord(price, coin, priceProgram)});
  const ended = {offer: offerKey({coin, target: 500_000_000n, curveFee: 95n, tradingFee: 25n, leverage: 3n, kind: 0n,
    priceAccount: price}), epoch: 0, verifier: k('verifier'), release: k('release'), market, pool, shareMint};
  const mark = markResolved(register, ended);
  const create = {programId: SYSTEM_PROGRAM, keys: [signer(wallet), signer(price)],
    data: pack(['u32', 0], ['u64', 1n], ['u64', 304n], ['key', priceProgram])};
  const sampling = {restSlots: 16, restSeconds: 4, gapSlots: 150, capBps: 50, nMin: 4, nInit: 90, confFloorBps: 5,
    confCapBps: 500};
  const size = (instructions, signatures) =>
    compileLegacy([computeLimit(UNITS), unitPrice, ...instructions], wallet, '1'.repeat(32)).message.length
      + 1 + 64 * signatures;
  const routes = Object.keys(FIRSTS).flatMap(kind => [[kind, null], ...Object.keys(HOPS).map(hop => [kind, hop])])
    .filter(([kind, hop]) => kind !== 'pumpswap' || !hop || hop === 'whirlpool');
  const longest = {opening: 0, marked: 0};
  for (const [kind, hop] of routes) {
    const start = [create, initPrice({priceProgram, price, pool: first(kind, hop ? QUOTE_MINTS.wsol : usdcMint, coin),
      hop: hop ? HOPS[hop] : undefined, baseMint: coin, unit: 3, sampling})];
    assert.deepEqual(openingTransactions(start, [opened], wallet), [[...start, opened]], `${kind} ${hop}`);
    const marked = size([...start, mark, opened], 2);
    assert.deepEqual(openingTransactions(start, [opened], wallet, [mark]),
      marked <= 1232 ? [[...start, mark, opened]] : [[mark], [...start, opened]], `${kind} ${hop} with a mark`);
    longest.opening = Math.max(longest.opening, size([...start, opened], 2));
    longest.marked = Math.max(longest.marked, marked);
  }
  assert.equal(routes.length, 26);
  assert.deepEqual(longest, LONGEST);
  // where they do not fit together they go one after the other
  const long = {programId: priceProgram, keys: Array.from({length: 30}, (_, i) => readonly(k(`further ${i}`))),
    data: Buffer.alloc(1)};
  assert.deepEqual(openingTransactions([long], [opened], wallet), [[long], [opened]]);
});

/** A close of the pool's position by a taker who holds positions in `held` markets, the one that closes among them: the
 * look, the record and, where asked, the crank, the mark check, both refreshes and the trade between two assertions. */
const close = (kinds, held, crank) => {
  const markets = [market, ...Array.from({length: held - 1}, (_, i) => k(`held ${i}`))];
  const around = lp.assertPortfolio({wrapper, market}, {portfolio: taker, mask: 3, marketId: 1n, side: 1, quantity: 1n,
    pendingProfit: 0n, freeCapital: 0n, backing: 0n, effective: 1n});
  return [...steps(kinds).slice(0, crank ? 3 : 2), checkMark({program: matcher, context, portfolio: maker, market, adapter, price}),
    core.refreshPortfolio({core: coreProgram, dex, portfolio: maker, markets: [market]}),
    core.refreshPortfolio({core: coreProgram, dex, portfolio: taker, markets}), around,
    core.tradeWithMatcher({core: coreProgram, dex, taker, takerOwner: wallet, maker, matcher, context,
      orders: markets.map((of, i) => ({market: of, onlyReduces: i === 0, takerBuys: false, quantity: i ? 0n : 1n,
        limit: i ? 0n : 1n}))}), around];
};
/** The most markets that the taker can hold for such a close to fit one packet with a priority fee. */
const mostHeld = (kinds, crank) => {
  let held = 0;
  while (bytes(close(kinds, held + 1, crank)) <= 1232) held += 1;
  return held;
};

test('a close behind a new look fits the packet up to these numbers of held markets', () => {
  // [with the crank, without it]: the client leaves the crank out where the whole does not fit
  assert.deepEqual([['v4'], ['cpmm', 'cpmm']].map(kinds => [true, false].map(crank => mostHeld(kinds, crank))),
    [[6, 7], [3, 4]]);
});

/** The most positions that a portfolio holds (`MAX_LEGS` of Core). */
const MOST_HELD = 8;

test('with the lookup table of its market every close fits, assertions and all, at the most positions a portfolio holds', () => {
  const firsts = ['v4', 'cpmm', 'whirlpool', 'pumpswap', 'dlmm', 'clmm', 'dammv2'];
  const pairs = firsts.flatMap(first => (first === 'pumpswap' ? ['whirlpool'] : [null, 'v4', 'whirlpool', 'clmm'])
    .map(hop => (hop ? [first, hop] : [first])));
  for (const kinds of pairs) {
    const reference = close(kinds, 1, true);
    const table = {key: k('table'), addresses: tableAddresses(reference, [taker, wallet])};
    const held = close(kinds, MOST_HELD, true);
    assert.ok(!table.addresses.includes(taker), 'no table carries a holder');
    assert.ok(fits([unitPrice, ...held], wallet, 0, [table]), kinds.join('+'));
    const {message} = compileV0([computeLimit(UNITS), unitPrice, ...held], wallet, '1'.repeat(32), [table]);
    assert.ok(message.length + 65 <= 1000, `${kinds.join('+')}: ${message.length + 65}`);
  }
});
