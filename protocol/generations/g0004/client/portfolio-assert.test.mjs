// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import {assertPortfolio} from './instructions/lp.mjs';
import {CURRENT} from './lines.mjs';
import {AROUND_EXIT, AROUND_TRADE, CONDITION, afterFill, contractsOf, holding} from './portfolio-assert.mjs';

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
  assert.deepEqual(holding(portfolio, market, 'M', 'D'),
    {marketId: 7n, side: 1, quantity: 7n, pendingProfit: 4n, freeCapital: 100n, backing: 120n, effective: 5n});
  const other = {...leg, market: 'N', marketId: 8n};
  assert.deepEqual(holding({...portfolio, legs: [other]}, market, 'M', 'D'),
    {marketId: 7n, side: 0, quantity: 0n, pendingProfit: 0n, freeCapital: 100n, backing: 120n, effective: 0n});
});

test('what the program refuses has no holding', () => {
  for (const legs of [[{...leg, marketId: 6n}], [{...leg, market: 'N'}], [leg, leg]]) {
    assert.equal(holding({...portfolio, legs}, market, 'M', 'D'), null);
  }
  for (const other of [{state: 'gone'}, {...market, state: 'tombstoned'}, {...market, dex: 'E'}, {...market, marketId: 0n}]) {
    assert.equal(holding(portfolio, other, 'M', 'D'), null);
  }
  assert.equal(holding(null, market, 'M', 'D'), null);
});

test('two records of one foreign DEX are refused, and the DEX has to be named', () => {
  assert.equal(holding({...portfolio, dex: 'E'}, {...market, dex: 'E'}, 'M', 'D'), null);
  assert.throws(() => holding(portfolio, market, 'M'), /needs `dex`/);
});

test('a backing beyond 64 bits is refused only if it is selected', () => {
  const most = (1n << 64n) - 1n;
  const held = holding({...portfolio, capital: most, totalLockedMm: 1n}, market, 'M', 'D');
  const c = {wrapper: 'W', market: KEY};
  const build = (mask, more) => assertPortfolio(c, {portfolio: 'P', mask, ...held, ...more}).data.readBigUInt64LE(35);
  assert.equal(build(AROUND_TRADE.before), 0n);
  assert.throws(() => build(CONDITION.backing), /out of range/);
  assert.throws(() => build(AROUND_EXIT), /out of range/);
  assert.equal(build(AROUND_TRADE.before, {backing: most}), most);
});

const sides = (long, oiLong, short, oiShort) => ({marketId: 7n, rawBasisLong: long, oiLong, rawBasisShort: short, oiShort});
const held = (market, side, quantity) =>
  ({marketId: 7n, side: quantity ? side : 0, quantity, effective: contractsOf(market, side, quantity)});

test('two fills that differ by two millionths can end alike', () => {
  const ends = [[sides(13n, 7n, 7n, 7n), 11n, 5n], [sides(37n, 26n, 26n, 26n), 10n, 7n]].map(([before, sold, quantity]) => {
    const [taker, maker] = [held(before, 1, 2n), held(before, 1, sold)];
    assert.deepEqual([taker.effective, maker.effective], [1n, quantity]);
    return afterFill(before, taker, maker, {buys: true, quantity});
  });
  assert.deepEqual(ends[0], {marketId: 7n, side: 1, quantity: 11n, effective: 7n, pendingProfit: 0n, backing: 0n});
  assert.deepEqual(ends[1], ends[0]);
});

test('fills that begin and end alike differ by no more than the documented bound', () => {
  const bound = {close: 0n, reduce: 1n, flip: 1n, open: 1n, add: 2n};
  const seen = new Map();
  let count = 0;
  const N = 7n;
  const try_ = (before, taker, maker) => {
    for (let quantity = 1n; quantity <= N; quantity++) {
      const end = afterFill(before, taker, maker, {buys: true, quantity});
      if (!end) continue;
      count++;
      const kind = !taker.side ? 'open' : taker.side === 1 ? 'add' : !end.side ? 'close' : end.side === 1 ? 'flip' : 'reduce';
      const key = [kind, taker.quantity, taker.effective, end.quantity, end.effective].join();
      const [low, high] = seen.get(key) ?? [quantity, quantity];
      const now = [quantity < low ? quantity : low, quantity > high ? quantity : high];
      assert.ok(now[1] - now[0] <= bound[kind], `${key}: ${now}`);
      seen.set(key, now);
    }
  };
  const small = Array.from({length: Number(N)}, (_, i) => BigInt(i + 1));
  const markets = small.flatMap(long => small.flatMap(short =>
    small.filter(oi => oi <= long && oi <= short).map(oi => [long, short, oi])));
  for (const [long, short, oi] of markets) {
    const before = sides(long, oi, short, oi);
    for (const [mine, all] of [[1, long], [2, short]]) for (let raw = 0n; raw <= all; raw++) {
      for (const [theirs, room] of [[1, mine === 1 ? long - raw : long], [2, mine === 2 ? short - raw : short]]) {
        for (let other = 0n; other <= room; other++) try_(before, held(before, mine, raw), held(before, theirs, other));
      }
    }
  }
  assert.ok(count > 50_000, `${count}`);
});

test('a fill that Core cannot count has no holding', () => {
  const gone = sides(5n, 0n, 0n, 0n);
  assert.equal(afterFill(gone, held(gone, 1, 0n), held(gone, 1, 0n), {buys: true, quantity: 1n}), null);
  assert.equal(afterFill(market, held(market, 1, 1n), held(market, 2, 1n), {buys: true, quantity: 0n}), null);
  assert.equal(afterFill(market, held(market, 1, 1n), {...held(market, 2, 1n), marketId: 8n}, {buys: true, quantity: 1n}), null);
});

test('a close through flat is told fill by fill, each from the state that the one before leaves', () => {
  const cut = {marketId: 7n, rawBasisLong: 7_000_000n, oiLong: 5_000_000n, rawBasisShort: 5_000_000n, oiShort: 5_000_000n};
  const taker = {marketId: 7n, side: 1, quantity: 6_000_000n, effective: contractsOf(cut, 1, 6_000_000n)};
  const pool = {marketId: 7n, side: 2, quantity: 1_000_001n, effective: 1_000_001n};
  const order = {buys: false, quantity: 2_000_002n};
  const {expected} = CURRENT.plan(null, {}, {state: cut, before: taker, theirs: pool, order});
  // 1,400,002 raw units leave with the first fill and 1,400,002 with the second.
  assert.deepEqual([expected.side, expected.quantity], [1, 6_000_000n - 2_800_004n]);
});
