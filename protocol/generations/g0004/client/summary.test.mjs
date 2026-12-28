// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What the summary tells of a trade with the pool, read from the instruction that is to be signed.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {SITE, address} from './exit-fixtures.mjs';
import {CURRENT} from './lines.mjs';
import {describe} from './summary.mjs';
import * as lp from './instructions/lp.mjs';

const ORDER = 18;
const [WALLET, TAKER, MAKER, CONTEXT] = [51, 52, 53, 54].map(address);
const MARKETS = [61, 62, 63].map(address);
const LIMIT = 1_234_567n;

const close = (market, buys) => CURRENT.trade(SITE, {portfolio: MAKER, matcherContext: CONTEXT},
  {taker: {address: TAKER, legs: MARKETS.map(m => ({market: m}))}, wallet: WALLET, market, buys, quantity: 77n, limit: LIMIT});

test('a trade is told by its one order that asks for something, at each place among the markets', async () => {
  for (const market of MARKETS) {
    for (const buys of [false, true]) {
      const {summary} = await describe(SITE, {}, [close(market, buys)]);
      const orders = [{side: buys ? 'buys' : 'sells', contracts: 77n, worstPrice: LIMIT}];
      assert.deepEqual(summary, [{does: 'trades against the pool', portfolio: TAKER, orders}]);
    }
  }
});

test('a trade whose data are not one order for each market is not told, so not signed', async () => {
  const built = close(MARKETS[1], true);
  const row = built.data.subarray(1 + ORDER, 1 + 2 * ORDER);
  for (const data of [Buffer.concat([built.data, row]), Buffer.concat([built.data, Buffer.alloc(1)]), built.data.subarray(0, -ORDER)]) {
    await assert.rejects(describe(SITE, {}, [{...built, data}]), /one order for each market/);
  }
});

test('a redemption request is read back as built, with nine accounts and no lot, and the released line keeps its own', async () => {
  const c = {wrapper: address(1), pool: address(2), market: address(3), shareEscrow: address(4), shareMint: address(5), tokenProgram: address(6)};
  const user = address(7);
  const built = lp.requestRedeem(c, {user, userQuote: address(8), userShares: address(9), shares: 1_000n, minOut: 990n, flags: 2, nonce: 3,
    maxForfeit: 5n, fund: 2_300n});
  assert.equal(built.keys.length, 10);
  assert.equal(built.data.length, 38);
  const {summary, accounts} = await describe({wrapper: c.wrapper}, null, [built]);
  assert.deepEqual(summary, [{does: 'asks to redeem', shares: 1_000n, from: address(9), leastUsdcBaseUnits: 990n, mostUnpaidGainGivenUp: 5n,
    flags: 2, paidTo: address(8), sharesReturnedTo: address(9), nonce: 3, request: built.keys[4].pubkey}]);
  assert.deepEqual(accounts, [{for: 'request', size: 208, lamports: 2_300n}]);
  for (const data of [[13], [14]]) {
    await assert.rejects(describe({wrapper: c.wrapper}, null, [{programId: c.wrapper, keys: built.keys, data: Buffer.from(data)}]), /cannot be told/);
  }
});
