// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The matcher's client on its own. That the program answers as `quote` does is checked by the harness.
import assert from 'node:assert/strict';
import test from 'node:test';
import {ERROR, MAX_PRICE, POS_SCALE, SIDE, capacity, initData, poolCanFund, quote, requestBytes, settingsFit, workingSettings}
  from './matcher.mjs';
import {cases} from './quote-cases.mjs';

const ONE = POS_SCALE;
const contracts = n => BigInt(n) * ONE;
// A pool of 1,500 at a mark of 1: capacity 100 contracts. The price is at 1,000,000 so that a bps is 100 ticks.
const mark = ONE;
const pool = {money: contracts(1_500), depth: 1n << 62n, halfSpread: 38n, skew: 75n, slope: 200n, maxOi: contracts(200),
  baseCapacity: contracts(100)};
const ask = over => ({takerBuys: 1n, oldPrice: 0n, makerSide: SIDE.flat, qty: contracts(40), mark, bandBps: 1_667n, makerContracts: 0n, ...over});
const distance = (answer, over = {}) => ((over.takerBuys ?? 1n) === 1n ? answer.price - mark : mark - answer.price);

test('the capacity is a fifteenth of the smaller of money and depth risk, at the mark', () => {
  assert.equal(capacity(contracts(1_500), 1n << 62n, mark), contracts(100));
  assert.equal(capacity(contracts(1_500), contracts(750), mark), contracts(50));
  assert.equal(capacity(contracts(1_500), 1n << 62n, 2n * mark), contracts(50));
  assert.equal(capacity(0n, 1n, mark), 0n);
});

test('a fill pays the average of the price line', () => {
  assert.equal(distance(quote(pool, ask({}), false)), 5_300n);
  assert.equal(distance(quote(pool, ask({qty: contracts(20)}), false)), 4_550n);
  assert.equal(distance(quote(pool, ask({qty: contracts(20), makerSide: SIDE.short, makerContracts: contracts(20)}), false)), 6_050n);
});

test('openings end at the capacity, a closing taker may go on to twice the capacity on the steeper line', () => {
  const held = {makerSide: SIDE.short, makerContracts: contracts(90), qty: contracts(30)};
  assert.deepEqual(quote(pool, ask(held), false), {price: mark + 10_925n, qty: contracts(10)});
  // 10 contracts on the line up to the capacity, 20 above it: (10 * 109.25 + 20 * (38 + 75 + 20)) / 30
  assert.deepEqual(quote(pool, ask(held), true), {price: mark + (10n * 10_925n + 20n * 13_300n + 29n) / 30n, qty: contracts(30)});
  assert.equal(quote(pool, ask({...held, makerContracts: contracts(100)}), false).error, ERROR.oiLimitExceeded);
});

test('the room of a close is maxOi or twice the capacity, whichever is less, and a reducing fill keeps its own', () => {
  // at a price of 5 the capacity is 20 contracts
  const dear = {mark: 5n * mark, qty: contracts(500)};
  assert.equal(quote(pool, ask(dear), true).qty, contracts(40));
  assert.equal(quote(pool, ask(dear), false).qty, contracts(20));
  const above = {...dear, makerSide: SIDE.short, makerContracts: contracts(90)};
  assert.equal(quote(pool, ask(above), true).error, ERROR.oiLimitExceeded);
  assert.equal(quote(pool, ask({...above, takerBuys: 0n}), true).qty, contracts(90));
  assert.equal(quote({...pool, money: 1n << 62n, depth: 1n << 62n}, ask({qty: contracts(500)}), true).qty, contracts(200));
});

test('a fill that reduces the pool pays the half-spread, is cut at flat, and at an old price pays nothing', () => {
  // the pool is short: a selling taker makes it buy back
  const held = {takerBuys: 0n, makerSide: SIDE.short, makerContracts: contracts(90), qty: contracts(500)};
  assert.deepEqual(quote(pool, ask(held), false), {price: mark - 3_800n, qty: contracts(90)});
  assert.deepEqual(quote(pool, ask({...held, oldPrice: 1n}), false), {price: mark, qty: contracts(90)});
  assert.equal(quote(pool, ask({...held, takerBuys: 1n, oldPrice: 1n}), true).error, ERROR.oracleStale);
});

test('with capacity 0 nothing is added, whatever Core holds the taker to', () => {
  const empty = {...pool, depth: 0n};
  for (const closes of [false, true]) assert.equal(quote(empty, ask({}), closes).error, ERROR.oiLimitExceeded);
});

test('an opening is quoted only where its whole distance is a price', () => {
  // 100 atoms of a capacity of `base` atoms from a flat pool: 20 bps and 3 bps per capacity, 20.15 on average
  const at = (mark, base, takerBuys, closes = false) => {
    const money = (15n * mark * base + POS_SCALE - 1n) / POS_SCALE;
    return quote({money, depth: 1n << 62n, halfSpread: 20n, skew: 3n, slope: 800n, maxOi: 2n * base, baseCapacity: base},
      ask({takerBuys, mark, qty: base / 10n}), closes);
  };
  const last = MAX_PRICE * 1_000_000n / 1_002_015n;
  assert.equal(at(last, 1_000n, 1n).price, last + (last * 2_015n + 999_999n) / 1_000_000n);
  assert.equal(at(last + 1n, 1_000n, 1n).error, ERROR.execPriceClamp);
  assert.equal(at(MAX_PRICE, 1_000n, 1n).error, ERROR.execPriceClamp);
  // a verified close is quoted at the cut-off price
  assert.deepEqual(at(MAX_PRICE, 1_000n, 1n, true), {price: MAX_PRICE, qty: 100n});
  // a selling taker has the room of the mark
  assert.ok(at(MAX_PRICE, 1_000n, 0n).price < MAX_PRICE);
  // at a mark of 5 the band is no whole tick, at 6 it is one
  for (const takerBuys of [0n, 1n]) {
    assert.equal(at(5n, contracts(1_000), takerBuys).error, ERROR.execPriceClamp);
    assert.equal(distance({price: at(6n, contracts(1_000), takerBuys).price + mark - 6n}, {takerBuys}), 1n);
    assert.equal(at(1n, contracts(1_000), takerBuys).error, ERROR.execPriceClamp);
    assert.equal(at(5n, contracts(1_000), takerBuys, true).price, 5n);
  }
});

// ---- golden vectors, computed with exact fractions and apart from `quote` ----

const F = (num, den = 1n) => ({num, den});
const add = (a, b) => F(a.num * b.den + b.num * a.den, a.den * b.den);
const sub = (a, b) => add(a, F(-b.num, b.den));
const mul = (a, b) => F(a.num * b.num, a.den * b.den);
const less = (a, b) => a.num * b.den < b.num * a.den;

/** The average distance, in basis points, of the positions `from .. to`, by trapezoids between the kinks of the line. */
function average({cap, base, halfSpread, skew, slope, ceiling}, from, to) {
  const width = cap > base ? cap : base;
  const line = x => {
    const raw = cap > 0n && less(x, F(cap))
      ? add(F(halfSpread), mul(F(skew, cap), x))
      : add(F(halfSpread + skew), mul(F(slope, width), sub(x, F(cap))));
    return less(raw, F(ceiling)) ? raw : F(ceiling);
  };
  const kinks = [F(from), F(to), F(cap)];
  if (skew > 0n) kinks.push(F(cap * (ceiling - halfSpread), skew));
  kinks.push(add(F(cap), F(width * (ceiling - halfSpread - skew), slope)));
  const inside = kinks.filter(x => !less(x, F(from)) && !less(F(to), x)).sort((a, b) => (less(a, b) ? -1 : less(b, a) ? 1 : 0));
  let sum = F(0n);
  for (let i = 1; i < inside.length; i++) {
    const [a, b] = [inside[i - 1], inside[i]];
    sum = add(sum, mul(sub(b, a), mul(add(line(a), line(b)), F(1n, 2n))));
  }
  return mul(sum, F(1n, to - from));
}

/** `mark * bps / 10000`, rounded up. */
const ticks = ({num, den}) => (mark * num + 10_000n * den - 1n) / (10_000n * den);

const golden = [
  // [name, capacity, capacity at Init, slope, held, size, ticks]
  ['the line meets the ceiling inside a contract', 5n, 1n, 1_826n, 9n, 1n, 162_105n],
  ['capacity 20 of 100, a gentler slope', contracts(20), contracts(100), 200n, 0n, contracts(40), 3_225n],
  ['capacity 20 of 100', contracts(20), contracts(100), 800n, 0n, contracts(40), 6_225n],
  ['a close of a tenth of the capacity at Init, at the capacity', contracts(100), contracts(100), 800n,
    contracts(100), contracts(10), 6_300n],
];

test('golden vectors', () => {
  for (const [name, cap, base, slope, held, size, expected] of golden) {
    const line = {cap, base, halfSpread: 20n, skew: 3n, slope, ceiling: 1_667n};
    assert.equal(ticks(average(line, held, held + size)), expected, `${name}: by hand`);
    const settings = {money: cap * 15n, depth: 1n << 62n, halfSpread: 20n, skew: 3n, slope, maxOi: contracts(200),
      baseCapacity: base};
    for (const takerBuys of [1n, 0n]) {
      const makerSide = held === 0n ? SIDE.flat : takerBuys === 1n ? SIDE.short : SIDE.long;
      const got = quote(settings, ask({takerBuys, makerSide, makerContracts: held, qty: size}), true);
      assert.deepEqual(got, {price: takerBuys === 1n ? mark + expected : mark - expected, qty: size}, name);
    }
  }
});

test('the client takes what Init takes', () => {
  const good = workingSettings({money: pool.money, depth: pool.depth, mark});
  assert.equal(good.baseCapacity, contracts(100));
  assert.ok(settingsFit(good));
  for (const bad of [{skew: -1n}, {halfSpread: -1n}, {maxOi: -1n}, {slope: 0n}, {baseCapacity: 0n}, {skew: 801n}]) {
    assert.ok(!settingsFit({...good, ...bad}), Object.keys(bad)[0]);
    assert.equal(quote({money: pool.money, depth: pool.depth, ...good, ...bad}, ask({}), false).error, ERROR.invalidParams);
  }
  assert.throws(() => capacity(1n, 1n, 0n), RangeError);
  assert.throws(() => workingSettings({money: 0n, depth: 1n, mark}), RangeError);
  assert.equal(quote(pool, ask({mark: 0n}), false).error, ERROR.invalidParams);
  assert.equal(quote(pool, ask({qty: -1n}), false).error, ERROR.invalidParams);
});

test('a close that the pool cannot fund is quoted and still will not go through', () => {
  const market = {imBps: 3_334n, mmBps: 1_667n, feeBps: 10n, minMargin: 1n};
  const taking = ask({takerBuys: 0n});
  const answer = quote({...pool, money: contracts(300)}, taking, true);
  assert.equal(answer.qty, contracts(40));
  assert.equal(poolCanFund({capital: 0n, totalLockedMm: 0n}, taking, answer, market), false);
  assert.equal(poolCanFund({capital: contracts(14), totalLockedMm: 0n}, taking, answer, market), true);
  const reducing = ask({takerBuys: 0n, makerSide: SIDE.short, makerContracts: contracts(10)});
  assert.equal(poolCanFund({capital: 0n, totalLockedMm: 0n}, reducing, quote(pool, reducing, false), market), true);
});

test('two fills never pay more than one, and one less than a tick per contract more than two', () => {
  const working = {money: pool.money, depth: pool.depth, ...workingSettings({money: pool.money, depth: pool.depth, mark})};
  for (const closes of [false, true]) {
    for (let held = 0n; held < contracts(199); held += contracts(17) + 3n) {
      for (const first of [1n, 7n, ONE, contracts(30) + 1n]) {
        const row = (qty, makerContracts) => quote(working, ask({qty, makerContracts, makerSide: makerContracts ? SIDE.short : SIDE.flat}), closes);
        const one = row(2n * first + 5n, held);
        if (one.error || one.qty <= first) continue;
        const a = row(first, held);
        const b = row(one.qty - first, held + first);
        const whole = distance(one) * one.qty;
        const split = distance(a) * a.qty + distance(b) * b.qty;
        assert.ok(whole < split + one.qty, `splitting from ${held} at ${first}: ${whole} against ${split}`);
      }
    }
  }
});

test('the cases for the harness reach every answer', () => {
  const answers = cases();
  const count = error => answers.filter(c => (c.expect.error ?? 'ok') === error).length;
  for (const answer of ['ok', ...Object.values(ERROR)]) assert.ok(count(answer) > 100, `${answer}: ${count(answer)}`);
});

test('instruction data has the program lengths', () => {
  const key = '11111111111111111111111111111111';
  assert.equal(initData({portfolio: key, marketId: 1n, depth: 2n, halfSpread: 3n, skew: 4n, slope: 5n, maxOi: 6n, baseCapacity: 7n}).length, 96);
  assert.equal(requestBytes({number: 1n, ...ask({}), marketId: 1n}).length, 64);
});
