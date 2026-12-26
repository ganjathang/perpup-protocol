// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import {assertPortfolio} from './instructions/lp.mjs';
import {AROUND_EXIT, AROUND_TRADE, CONDITION, contractsOf, holding} from './portfolio-assert.mjs';

const KEY = 'So11111111111111111111111111111111111111112';
const market = {state: 'active', dex: 'D', marketId: 7n, oiLong: 9n, rawBasisLong: 11n, oiShort: 9n, rawBasisShort: 9n};
const leg = {market: 'M', marketId: 7n, side: 1, rawBasis: 7n, posPnl: 4n};
const portfolio = {dex: 'D', capital: 100n, totalLockedMm: 20n, legs: [leg]};

test('the layout is the released one: 51 bytes and two accounts that are only read', () => {
  const built = assertPortfolio({wrapper: 'W', market: KEY}, {portfolio: 'P', mask: 0x89, marketId: 1n, side: 2, quantity: 3n,
    pendingProfit: 4n, freeCapital: 5n, backing: 6n, effective: 7n});
  const at = i => built.data.readBigUInt64LE(i);
  assert.equal(built.data.length, 51);
  assert.deepEqual([built.data[0], built.data[1], at(2), built.data[10]], [17, 0x89, 1n, 2]);
  assert.deepEqual([11, 19, 27, 35, 43].map(at), [3n, 4n, 5n, 6n, 7n]);
  assert.deepEqual(built.keys, ['P', KEY].map(pubkey => ({pubkey, isSigner: false, isWritable: false})));
});

test('the masks are those that the released app signs', () => {
  assert.equal(Object.values(CONDITION).reduce((a, b) => a + b), 255);
  assert.deepEqual([AROUND_TRADE.before, AROUND_TRADE.after, AROUND_EXIT], [0x81, 0x89, 0xf1]);
});

test('the contracts are rounded down on a side that was cut', () => {
  assert.equal(contractsOf(market, 1, 7n), 5n);
  assert.equal(contractsOf(market, 2, 7n), 7n);
  const wide = {...market, oiLong: (1n << 63n) + 1n, rawBasisLong: (1n << 64n) - 1n};
  assert.equal(contractsOf(wide, 1, (1n << 64n) - 3n), ((1n << 64n) - 3n) * ((1n << 63n) + 1n) / ((1n << 64n) - 1n));
});

test('a portfolio without a position in the market holds nothing there', () => {
  assert.deepEqual(holding(portfolio, market, 'M'),
    {marketId: 7n, side: 1, quantity: 7n, pendingProfit: 4n, freeCapital: 100n, backing: 120n, effective: 5n});
  const other = {...leg, market: 'N', marketId: 8n};
  assert.deepEqual(holding({...portfolio, legs: [other]}, market, 'M'),
    {marketId: 7n, side: 0, quantity: 0n, pendingProfit: 0n, freeCapital: 100n, backing: 120n, effective: 0n});
});

test('what the program refuses has no holding', () => {
  for (const legs of [[{...leg, marketId: 6n}], [{...leg, market: 'N'}], [leg, leg]]) {
    assert.equal(holding({...portfolio, legs}, market, 'M'), null);
  }
  for (const other of [{state: 'gone'}, {...market, state: 'tombstoned'}, {...market, dex: 'E'}, {...market, marketId: 0n}]) {
    assert.equal(holding(portfolio, other, 'M'), null);
  }
  assert.equal(holding(null, market, 'M'), null);
});
