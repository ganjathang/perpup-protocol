// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The bytes of the transactions that take a `Refresh` of a pool price, for the pairs of pool kinds. The legacy message
// of the client has 1,232 bytes: a longer account list or one instruction more in one of these fails here.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import test from 'node:test';
import {compileLegacy, encodeBase58} from '../../../../client/lib/solana.mjs';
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
import {PRICE_OP, filled} from './instructions/price.mjs';
import {checkMark} from './matcher.mjs';
import {UNITS, computeLimit} from './packet.mjs';

const k = name => encodeBase58(createHash('sha256').update(name).digest());
const [wallet, priceProgram, price, wrapper, coreProgram, dex, adapterProgram, adapter, authority, market, matcher,
  context, taker, maker, pool, shareMint, portfolio, rewardRecipient, feeEscrow, depositEscrow, shareEscrow, vault,
  quoteMint, user, userQuote, userShares, request, config] = ['wallet', 'price program', 'price', 'wrapper', 'core',
  'dex', 'adapter program', 'adapter', 'authority', 'market', 'matcher', 'context', 'taker', 'maker', 'pool',
  'share mint', 'portfolio', 'reward', 'fee', 'deposit escrow', 'share escrow', 'vault', 'quote mint', 'user',
  'user quote', 'user shares', 'request', 'config'].map(k);

// The longest opening: alone, behind a mark of the last market, the start of its price account alone, and start and
// opening in one, which is too long with a priority fee. The wallet sends two transactions then.
const OPEN_BYTES = {alone: 755, marked: 925, start: 761, together: 1234};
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

test('the longest opening fits one packet after the start of its price account, not together with it', () => {
  const coin = k('coin');
  const [register, curve] = [k('register'), k('curve program')];
  const platform = {curve, register, quoteMint, tokenProgram: TOKEN_PROGRAM, priceProgram};
  const opened = open(platform, {coin, epoch: 1, payer: wallet, rentBase: 1n, rentPerByte: 1n, slotFund: 1n,
    lastInstance: k('last market record'), target: 500_000_000n, curveFee: 95n, tradingFee: 25n, leverage: 3n,
    priceAccount: price, source: sourceRecord(price, coin, priceProgram)});
  const ended = {offer: offerKey({coin, target: 500_000_000n, curveFee: 95n, tradingFee: 25n, leverage: 3n,
    priceAccount: price}), epoch: 0, verifier: k('verifier'), release: k('release'), market, pool, shareMint};
  // PumpSwap beside a Whirlpool with adaptive fees: every place of both pools and the shared one
  const places = [...FOUR.map(name => k(`pumpswap ${name}`)), ...['pool', 'vault a', 'vault b', 'oracle'].map(k), config];
  const start = [{programId: SYSTEM_PROGRAM, keys: [signer(wallet), signer(price)],
    data: pack(['u32', 0], ['u64', 1n], ['u64', 304n], ['key', priceProgram])},
  {programId: priceProgram, keys: [signer(price), ...places.map(readonly), readonly(coin)],
    data: Buffer.alloc(24, PRICE_OP.initHop)}];
  const size = (instructions, signatures) =>
    compileLegacy([computeLimit(UNITS), unitPrice, ...instructions], wallet, '1'.repeat(32)).message.length
      + 1 + 64 * signatures;
  const mark = markResolved(register, ended);
  assert.deepEqual([size([opened], 1), size([mark, opened], 1), size(start, 2), size([...start, opened], 2)],
    [OPEN_BYTES.alone, OPEN_BYTES.marked, OPEN_BYTES.start, OPEN_BYTES.together]);
});
