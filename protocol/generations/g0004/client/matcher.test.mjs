// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The matcher's client on its own. That the program answers as `quote` does is checked by the harness.
import assert from 'node:assert/strict';
import test from 'node:test';
import {readFileSync} from 'node:fs';
import {openingRoom} from './graduation.mjs';
import {ERROR, additionRecord, countedWindow, windowAfter, afterPriceSteps, readPriceLook, MAX_PRICE, POS_SCALE, SIDE, capacity, initData, largestFill, poolCanFund, quote, requestBytes, settingsFit,
  workingSettings} from './matcher.mjs';
import {CURRENT} from './lines.mjs';
import {OP} from './matcher.mjs';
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
  assert.equal(distance(quote(pool, ask({}))), 5_300n);
  assert.equal(distance(quote(pool, ask({qty: contracts(20)}))), 4_550n);
  assert.equal(distance(quote(pool, ask({qty: contracts(20), makerSide: SIDE.short, makerContracts: contracts(20)}))), 6_050n);
});

test('a fill that adds ends at maxOi, whatever the pool\'s money and the mark are', () => {
  const held = {makerSide: SIDE.short, makerContracts: contracts(190), qty: contracts(30)};
  // from 0.9 to 1.0 capacities above the knee: 38 + 75 + 0.95 * 200 bps
  assert.deepEqual(quote(pool, ask(held)), {price: mark + 30_300n, qty: contracts(10)});
  assert.equal(quote(pool, ask({...held, makerContracts: contracts(200)})).error, ERROR.oiLimitExceeded);
  assert.equal(quote({...pool, maxOi: contracts(195)}, ask(held)).qty, contracts(5));
  assert.equal(quote({...pool, money: 1n << 62n, depth: 1n << 62n}, ask({qty: contracts(500)})).qty, contracts(200));
  // at a price of 5 the capacity is 20 contracts, the room stays; a reducing fill keeps its own room
  const dear = {mark: 5n * mark, qty: contracts(500)};
  assert.equal(quote(pool, ask(dear)).qty, contracts(200));
  const above = {...dear, makerSide: SIDE.short, makerContracts: contracts(90)};
  assert.equal(quote(pool, ask(above)).qty, contracts(110));
  assert.equal(quote(pool, ask({...above, takerBuys: 0n})).qty, contracts(90));
});

test('the steep part of the price line starts at the capacity, and never beyond maxOi', () => {
  const working = {money: pool.money, depth: pool.depth, ...workingSettings({money: pool.money, depth: pool.depth, mark, maxOi: contracts(200)})};
  const bps = (settings, at, held) => {
    const answer = quote(settings, ask({mark: at, qty: contracts(100), makerSide: held ? SIDE.short : SIDE.flat, makerContracts: held}));
    assert.equal(answer.qty, contracts(100));
    return (answer.price - at) * 10_000n * 10n / at;
  };
  // capacity 100: 30 + 3/2 up to it, 30 + 3 + 800/2 behind it. Capacity 200 or more: the knee is at 200, and both
  // halves of the room are on the gentle line, 30 + 3/4 and 30 + 9/4
  for (const [settings, at, lower, upper] of [[working, mark, 315n, 4_330n], [{...working, money: 2n * pool.money}, mark, 307n, 322n],
    [working, mark / 2n, 307n, 322n], [{...working, money: 10n * pool.money}, mark / 5n, 307n, 322n]]) {
    assert.equal(bps(settings, at, 0n), lower);
    assert.equal(bps(settings, at, contracts(100)), upper);
    assert.equal(quote(settings, ask({mark: at, makerSide: SIDE.short, makerContracts: contracts(200)})).error, ERROR.oiLimitExceeded);
  }
});

test('an order is sized to its price limit and to the market\'s ceiling', () => {
  const working = {money: pool.money, depth: pool.depth, ...workingSettings({money: pool.money, depth: pool.depth, mark, maxOi: contracts(200)})};
  for (const takerBuys of [1n, 0n]) {
    const all = ask({takerBuys, qty: contracts(500)});
    const away = ticks => (takerBuys === 1n ? mark + ticks : mark - ticks);
    assert.deepEqual(largestFill(working, all), quote(working, all));
    assert.equal(largestFill(working, all, {ceilingRoom: contracts(130)}).qty, contracts(130));
    assert.equal(largestFill(working, all, {ceilingRoom: 0n}), null);
    for (const ticks of [3_001n, 3_150n, 3_500n, 10_000n]) {
      const fill = largestFill(working, all, {limit: away(ticks)});
      const worse = quote(working, {...all, qty: fill.qty + 1n});
      assert.ok(distance(fill, {takerBuys}) <= ticks && distance(worse, {takerBuys}) > ticks, `${ticks}`);
    }
    // under the half-spread nothing fits, and with both bounds the tighter one holds
    assert.equal(largestFill(working, all, {limit: away(2_999n)}), null);
    assert.equal(largestFill(working, all, {limit: away(3_500n), ceilingRoom: contracts(5)}).qty, contracts(5));
    // Core refuses an order whose limit is 0, on both sides
    assert.equal(largestFill(working, all, {limit: 0n}), null);
    // what the taker hands over adds nothing to the market, so only the rest is bound by the ceiling
    const holds = {takerHeld: contracts(60)};
    assert.deepEqual(largestFill(working, all, {...holds, ceilingRoom: 0n}), quote(working, {...all, qty: contracts(60)}));
    assert.equal(largestFill(working, all, {...holds, ceilingRoom: contracts(7)}).qty, contracts(67));
    assert.equal(largestFill(working, {...all, qty: contracts(9)}, {...holds, ceilingRoom: 0n}).qty, contracts(9));
    // a fill that reduces the pool is not bound by the ceiling
    const reducing = {...all, makerSide: takerBuys === 1n ? SIDE.long : SIDE.short, makerContracts: contracts(70)};
    assert.deepEqual(largestFill(working, reducing, {ceilingRoom: 0n, limit: away(3_000n)}), {price: away(3_000n), qty: contracts(70)});
  }
});

test('a fill that reduces the pool pays the half-spread, is cut at flat, and at an old price pays nothing', () => {
  // the pool is short: a selling taker makes it buy back
  const held = {takerBuys: 0n, makerSide: SIDE.short, makerContracts: contracts(90), qty: contracts(500)};
  assert.deepEqual(quote(pool, ask(held)), {price: mark - 3_800n, qty: contracts(90)});
  assert.deepEqual(quote(pool, ask({...held, oldPrice: 1n})), {price: mark, qty: contracts(90)});
  assert.equal(quote(pool, ask({...held, takerBuys: 1n, oldPrice: 1n})).error, ERROR.oracleStale);
});

test('a new pool fills a reduction at 30 basis points in every market, an addition on Pyth at 50 or more', () => {
  const working = {money: pool.money, depth: pool.depth, ...workingSettings({money: pool.money, depth: pool.depth, mark, maxOi: contracts(200)})};
  const bps = change => {
    const answer = quote(working, ask(change));
    return (answer.price > mark ? answer.price - mark : mark - answer.price) * 1_000_000n / mark;
  };
  // one contract of a capacity of 100: the line adds 0.015 basis points to the half-spread of an addition, rounded up to a tick
  const reduce = {makerSide: SIDE.short, makerContracts: contracts(90), takerBuys: 0n, qty: contracts(1)};
  const add = {makerSide: SIDE.flat, qty: contracts(1)};
  // what a `checkMark` records to add: nothing for a calm pool source, 20 for Pyth
  for (const gapBps of [0n, 20n]) assert.equal(bps({...reduce, gapBps}), 3_000n);
  assert.equal(bps(add), 3_002n);
  assert.equal(bps({...add, gapBps: 20n}), 5_002n);
});

test('a fill that adds is priced at the worst of three recorded prices', () => {
  const slot = 1_000n;
  const distance = over => {
    const answer = quote(pool, ask({slot, lookSlot: slot, lookPrice: mark, follower: mark, ...over}));
    return answer.price > mark ? answer.price - mark : mark - answer.price;
  };
  for (const [takerBuys, makerSide, worse] of [[1n, SIDE.short, 20_000n], [0n, SIDE.long, -20_000n]]) {
    const side = {takerBuys, makerSide};
    const plain = distance(side);
    // the follower or the look 200 basis points further against the taker: so much more, and the same from either
    assert.equal(distance({...side, follower: mark + worse}), plain + 20_000n);
    assert.equal(distance({...side, lookPrice: mark + worse}), plain + 20_000n);
    assert.equal(distance({...side, follower: mark + worse, lookPrice: mark + worse / 2n}), plain + 20_000n);
    // on the taker's side of the mark they count for nothing, and so do no price and a look of an earlier slot
    assert.equal(distance({...side, follower: mark - worse, lookPrice: mark - worse}), plain);
    assert.equal(distance({...side, follower: 0n, lookPrice: MAX_PRICE + 1n}), plain);
    assert.equal(distance({...side, lookPrice: mark + worse, lookSlot: slot - 1n}), plain);
  }
});

test('the looks of the window widen an addition up to the band and refuse nothing', () => {
  const distance = over => {
    const answer = quote(pool, ask(over));
    return answer.price > mark ? answer.price - mark : mark - answer.price;
  };
  for (const [takerBuys, makerSide, word, worse] of [[1n, SIDE.short, 'high', 20_000n], [0n, SIDE.long, 'low', -20_000n]]) {
    const side = {takerBuys, makerSide};
    const plain = distance(side);
    assert.equal(distance({...side, [word]: mark + worse}), plain + 20_000n);
    assert.equal(distance({...side, [word]: mark - worse}), plain);
    // beyond the band: at the band, not refused
    const far = distance({...side, [word]: word === 'high' ? 2n * mark : mark / 2n});
    assert.equal(far, mark * ask(side).bandBps / 10_000n);
  }
});

test('the window holds the looks of two buckets of 32 slots', () => {
  const none = {high: 0n, low: 0n, priorHigh: 0n, priorLow: 0n, lookSlot: 0n};
  const record = (lookPrice, lookSlot) => ({lookPrice, lookSlot});
  assert.deepEqual(windowAfter(none, record(10n, 640n)), {high: 10n, low: 10n});
  const held = {...none, high: 12n, low: 9n, priorHigh: 20n, priorLow: 5n, lookSlot: 640n};
  assert.deepEqual(windowAfter(held, record(15n, 671n)), {high: 20n, low: 5n});
  assert.deepEqual(windowAfter(held, record(11n, 672n)), {high: 12n, low: 9n});
  assert.deepEqual(windowAfter(held, record(11n, 704n)), {high: 11n, low: 11n});
  assert.deepEqual(windowAfter(held, record(0n, 0n)), {high: 0n, low: 0n});
  assert.deepEqual([640n, 671n, 672n, 703n, 704n].map(slot => countedWindow(held, 640n, slot)),
    [{high: 20n, low: 5n}, {high: 20n, low: 5n}, {high: 12n, low: 9n}, {high: 12n, low: 9n}, {high: 0n, low: 0n}]);
  assert.deepEqual(countedWindow(held, 0n, 0n), {high: 0n, low: 0n});
});

test('the opening room takes the whole record, whose look refuses an addition that the window alone would only widen', () => {
  const market = {state: 'active', markPrice: mark, imBps: 3_334n, mmBps: 1_667n, maxOi: contracts(200), oiLong: 0n, oiShort: 0n,
    lastOracleSlot: 700n, maxStaleness: 50n};
  const record = {gapBps: 0n, follower: mark, lookPrice: 1_200_000n, lookSlot: 700n, high: 1_200_000n, low: 1_200_000n};
  const taker = {takerBuys: true, market, slot: 700n, makerSide: SIDE.flat, held: 0n};
  assert.deepEqual(openingRoom(pool, {...taker, record}).fills, []);
  // the same price as a look of an earlier slot: at the band, not refused
  assert.equal(openingRoom(pool, {...taker, record: {...record, lookSlot: 699n}}).fills.length, 1);
  assert.throws(() => openingRoom(pool, taker), /record/);
  for (const word of Object.keys(record)) {
    const {[word]: _, ...partial} = record;
    assert.throws(() => openingRoom(pool, {...taker, record: partial}), /record/, word);
  }
});

test('with capacity 0 the steep line starts at the first contract', () => {
  // 38 + 75 + 0.2 * 200 bps
  assert.deepEqual(quote({...pool, depth: 0n}, ask({})), {price: mark + 15_300n, qty: contracts(40)});
});

test('a fill that adds is quoted only where its whole distance is a price', () => {
  // 100 atoms of a capacity of `base` atoms from a flat pool: 20 bps and 3 bps per capacity, 20.15 on average
  const at = (mark, base, takerBuys) => {
    const money = (15n * mark * base + POS_SCALE - 1n) / POS_SCALE;
    return quote({money, depth: 1n << 62n, halfSpread: 20n, skew: 3n, slope: 800n, maxOi: 2n * base, baseCapacity: base},
      ask({takerBuys, mark, qty: base / 10n}));
  };
  const last = MAX_PRICE * 1_000_000n / 1_002_015n;
  assert.equal(at(last, 1_000n, 1n).price, last + (last * 2_015n + 999_999n) / 1_000_000n);
  assert.equal(at(last + 1n, 1_000n, 1n).error, ERROR.execPriceClamp);
  assert.equal(at(MAX_PRICE, 1_000n, 1n).error, ERROR.execPriceClamp);
  // a selling taker has the room of the mark
  assert.ok(at(MAX_PRICE, 1_000n, 0n).price < MAX_PRICE);
  // at a mark of 5 the band is no whole tick, at 6 it is one
  for (const takerBuys of [0n, 1n]) {
    assert.equal(at(5n, contracts(1_000), takerBuys).error, ERROR.execPriceClamp);
    assert.equal(distance({price: at(6n, contracts(1_000), takerBuys).price + mark - 6n}, {takerBuys}), 1n);
    assert.equal(at(1n, contracts(1_000), takerBuys).error, ERROR.execPriceClamp);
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
  // [name, capacity, capacity at Init, skew, slope, band, held, size, ticks]
  ['the last tenth of the capacity', contracts(100), contracts(100), 3n, 800n, 1_667n, contracts(90), contracts(10), 2_285n],
  ['the line meets the ceiling inside a contract', 10n, contracts(100), 7n, 800n, 24n, 4n, 3n, 2_366n],
  ['the line meets the ceiling inside a contract above the capacity', 5n, 1n, 3n, 1_826n, 1_667n, 9n, 1n, 162_105n],
  ['capacity 20 of 100, a gentler slope', contracts(20), contracts(100), 3n, 200n, 1_667n, 0n, contracts(40), 3_225n],
  ['capacity 20 of 100', contracts(20), contracts(100), 3n, 800n, 1_667n, 0n, contracts(40), 6_225n],
  ['a tenth of the capacity at Init, from the knee', contracts(100), contracts(100), 3n, 800n, 1_667n,
    contracts(100), contracts(10), 6_300n],
];

test('golden vectors', () => {
  for (const [name, cap, base, skew, slope, bandBps, held, size, expected] of golden) {
    const line = {cap, base, halfSpread: 20n, skew, slope, ceiling: bandBps};
    assert.equal(ticks(average(line, held, held + size)), expected, `${name}: by hand`);
    const settings = {money: cap * 15n, depth: 1n << 62n, halfSpread: 20n, skew, slope, maxOi: contracts(200), baseCapacity: base};
    for (const takerBuys of [1n, 0n]) {
      const makerSide = takerBuys === 1n ? SIDE.short : SIDE.long;
      assert.deepEqual(quote(settings, ask({takerBuys, makerSide, makerContracts: held, qty: size, bandBps})),
        {price: takerBuys === 1n ? mark + expected : mark - expected, qty: size}, name);
    }
  }
});

test('the client takes what Init takes', () => {
  const good = workingSettings({money: pool.money, depth: pool.depth, mark, maxOi: contracts(200)});
  assert.equal(good.baseCapacity, contracts(100));
  assert.ok(settingsFit(good));
  for (const bad of [{skew: -1n}, {halfSpread: -1n}, {maxOi: -1n}, {slope: 0n}, {baseCapacity: 0n}, {skew: 801n}]) {
    assert.ok(!settingsFit({...good, ...bad}), Object.keys(bad)[0]);
    assert.equal(quote({money: pool.money, depth: pool.depth, ...good, ...bad}, ask({})).error, ERROR.invalidParams);
  }
  assert.throws(() => capacity(1n, 1n, 0n), RangeError);
  assert.throws(() => workingSettings({money: 0n, depth: 1n, mark}), RangeError);
  assert.equal(quote(pool, ask({mark: 0n})).error, ERROR.invalidParams);
  assert.equal(quote(pool, ask({qty: -1n})).error, ERROR.invalidParams);
});

test('a fill that the pool cannot fund is quoted and still will not go through', () => {
  const market = {imBps: 3_334n, mmBps: 1_667n, feeBps: 10n, minMargin: 1n};
  const taking = ask({takerBuys: 0n});
  const answer = quote({...pool, money: contracts(150)}, taking);
  assert.equal(answer.qty, contracts(40));
  assert.equal(poolCanFund({capital: 0n, totalLockedMm: 0n}, taking, answer, market), false);
  assert.equal(poolCanFund({capital: contracts(14), totalLockedMm: 0n}, taking, answer, market), true);
  const reducing = ask({takerBuys: 0n, makerSide: SIDE.short, makerContracts: contracts(10)});
  assert.equal(poolCanFund({capital: 0n, totalLockedMm: 0n}, reducing, quote(pool, reducing), market), true);
});

test('one fill pays less than a tick per contract more than the same quantity in two', () => {
  const working = {money: pool.money, depth: pool.depth, ...workingSettings({money: pool.money, depth: pool.depth, mark, maxOi: contracts(200)})};
  for (let held = 0n; held < contracts(200); held += contracts(8) + 3n) {
    for (const first of [1n, 7n, ONE, contracts(30) + 1n]) {
      const row = (qty, makerContracts) => quote(working, ask({qty, makerContracts, makerSide: makerContracts ? SIDE.short : SIDE.flat}));
      const one = row(2n * first + 5n, held);
      if (one.error || one.qty <= first) continue;
      const a = row(first, held);
      const b = row(one.qty - first, held + first);
      const whole = distance(one) * one.qty;
      const split = distance(a) * a.qty + distance(b) * b.qty;
      assert.ok(whole < split + one.qty, `splitting from ${held} at ${first}: ${whole} against ${split}`);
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
  assert.equal(initData({portfolio: key, marketId: 1n, depth: 2n, halfSpread: 3n, skew: 4n, slope: 5n, maxOi: 6n, baseCapacity: 7n, adapter: key}).length, 128);
  assert.equal(requestBytes({number: 1n, ...ask({}), marketId: 1n}).length, 64);
});

test('an adding fill pays the gap of the last look and of the mark to the follower, a Pyth price what the half-spread lacks to 50', () => {
  const data = Buffer.alloc(304);
  const at = ({published = 50_000_000n, conf = 0n, kind = 0, run = 90, follower = 50_000_000n, publishTime = 1_000n, lookSlot = 700n, gap = 0n, lookPrice = 50_000_000n, settled = 1n}) => {
    data[8] = kind;
    data.writeUInt32LE(run, 12);
    data.writeBigUInt64LE(follower, 16);
    data.writeBigInt64LE(publishTime, 93);
    data.writeBigUInt64LE(lookPrice, 216);
    data.writeBigUInt64LE(lookSlot << 16n | gap, 224);
    data.writeBigUInt64LE(settled, 296);
    data.writeBigUInt64LE(published, 73);
    data.writeBigUInt64LE(conf, 81);
    return readPriceLook(data);
  };
  const clock = {slot: 700n, now: 1_000n};
  const mark = 50_000_000n;
  // The market and the Adapter as `CheckMark` meets them: the mark of this slot, equal to the recorded price.
  const market = (change = {}) => ({state: 'active', markPrice: mark, lastOracleSlot: 700n, maxMoveBps: 75n,
    activeLegs: 1n, oiLong: 1n, oiShort: 1n, rawBasisLong: 1n, rawBasisShort: 1n, ...change});
  const adapter = (change = {}) => ({basePrice: mark, baseTime: 1_000n, baseSeen: 1_000n, baseLive: 1n, baseConf: 0n,
    maxFeedAge: 60n, maxConfBps: 500n, ...change});
  const context = {high: 0n, low: 0n, priorHigh: 0n, priorLow: 0n, lookSlot: 0n};
  const record = (price, {of = market(), held = adapter(), at: when = clock, halfSpread} = {}) =>
    additionRecord({price, adapter: held, market: of, context}, when, halfSpread);
  // A pool source: the follower and the last look, as they stand.
  assert.deepEqual(record(at({follower: mark - 500_000n, lookPrice: mark + 7n})),
    {gapBps: 0n, follower: mark - 500_000n, lookPrice: mark + 7n, lookSlot: 700n, high: mark + 7n, low: mark + 7n});
  const pyth = at({kind: 2, lookSlot: 0n, follower: 0n});
  assert.deepEqual([undefined, 50n, 60n].map(halfSpread => record(pyth, {halfSpread}).gapBps), [20n, 0n, 0n]);
  assert.deepEqual(record(pyth), {gapBps: 20n, follower: 0n, lookPrice: 0n, lookSlot: 0n, high: 0n, low: 0n});
  // Where the check accepts no mark, there is no record to quote on.
  assert.equal(record(at({lookSlot: 699n})), null);
  assert.equal(record(at({settled: 0n, run: 7})), null);
  assert.notEqual(record(at({settled: 0n, run: 8})), null);
  assert.equal(record(at({kind: 2, settled: 0n})), null);
  assert.equal(record(at({}), {of: market({lastOracleSlot: 699n})}), null);
  assert.equal(record(pyth, {of: market({markPrice: 100_750_000n}), held: adapter({basePrice: 110_000_000n})}), null);
  // The age is that of the Adapter's recorded price, not of the price account.
  for (const [kind, most] of [[0, 60n], [2, 120n]]) {
    const price = at({kind, publishTime: 5_000n});
    const when = now => ({at: {slot: 700n, now}});
    assert.notEqual(record(price, when(1_000n + most)), null);
    assert.equal(record(price, when(1_001n + most)), null);
    assert.notEqual(record(price, when(970n)), null);
    assert.equal(record(price, when(969n)), null);
  }
});

test('the record behind a packet\'s own record and refresh is that of the mark one step reaches', () => {
  const clock = {slot: 700n, now: 1_000n};
  const price = (published, change = {}) => ({kind: 2, run: 0, follower: 0n, look: 0n, settled: 1n, publishTime: 1_000n,
    price: published, conf: 0n, ...change});
  const context = {high: 0n, low: 0n, priorHigh: 0n, priorLow: 0n, lookSlot: 0n};
  const state = (published, change) => ({price: price(published, change), context,
    market: {state: 'active', markPrice: 100_000_000n, lastOracleSlot: 600n, maxMoveBps: 75n, activeLegs: 1n, oiLong: 1n,
      oiShort: 1n, rawBasisLong: 1n, rawBasisShort: 1n},
    adapter: {basePrice: 100_000_000n, baseTime: 900n, baseSeen: 900n, baseLive: 1n, baseConf: 0n, maxFeedAge: 120n,
      maxConfBps: 500n}});
  const after = (published, change) => additionRecord(afterPriceSteps(state(published, change), clock), clock);
  assert.equal(after(100_500_000n).gapBps, 20n);
  assert.equal(after(110_000_000n), null);
  // A publication that the record does not take leaves no mark for the check.
  assert.equal(after(100_500_000n, {conf: 6_000_000n}), null);
  // An older publication changes nothing, so the stored price stands; a newer one that is too old ends the price.
  assert.equal(after(100_500_000n, {publishTime: 879n}).gapBps, 20n);
  const stale = {...state(100_500_000n, {publishTime: 879n})};
  stale.adapter = {...stale.adapter, baseTime: 800n, baseSeen: 800n};
  assert.equal(additionRecord(afterPriceSteps(stale, clock), clock), null);
  // Without a mark only an empty market takes a price, from 10,000 on.
  const first = (published, change) => {
    const before = state(published);
    const empty = {activeLegs: 0n, oiLong: 0n, oiShort: 0n, rawBasisLong: 0n, rawBasisShort: 0n};
    return additionRecord(afterPriceSteps({...before, market: {...before.market, ...empty, markPrice: 0n, ...change}}, clock), clock);
  };
  assert.equal(first(9_999n), null);
  assert.equal(first(10_000n).gapBps, 20n);
  assert.equal(first(10_000n, {activeLegs: 1n, oiLong: 1n, oiShort: 1n}), null);
  // A pool source: the packet's look is taken to read as the last one.
  assert.deepEqual(after(100_500_000n, {kind: 0, settled: 1n, follower: 100_400_000n, lookPrice: 100_700_000n, look: 650n << 16n | 40n}),
    {gapBps: 0n, follower: 100_400_000n, lookPrice: 100_700_000n, lookSlot: 700n, high: 100_700_000n, low: 100_700_000n});
});

test('every order of this line goes behind the mark check, and only a part beyond what the pool holds adds', () => {
  const pool = Object.fromEntries(['matcherContext', 'portfolio', 'market', 'adapterState', 'price']
    .map(name => [name, '11111111111111111111111111111111']));
  const site = {matcherProgram: '11111111111111111111111111111111'};
  const [check, ...more] = CURRENT.markCheck(site, pool);
  assert.deepEqual([check.data[0], check.keys.length, more.length], [OP.checkMark, 5, 0]);
  const theirs = {side: SIDE.short, effective: 10n};
  assert.deepEqual([10n, 11n].map(quantity => CURRENT.adds(theirs, {buys: false, quantity})), [false, true]);
  assert.deepEqual([10n, 11n].map(quantity => CURRENT.adds(theirs, {buys: true, quantity})), [true, true]);
  assert.match(CURRENT.declines(1702), /new look of the pool price/);
});

// The quotes that the matcher's `compute` gives in Lean, written by `../sources/matcher/QuoteVectors.lean`.
test('the client quotes and sizes as the program does, by the age and the price of the last look', () => {
  const {rows, mark, bandBps, slot, ...settings} = JSON.parse(readFileSync(new URL('fixtures/quotes.json', import.meta.url)));
  const pool = Object.fromEntries(Object.entries(settings).map(([name, value]) => [name, BigInt(value)]));
  let [looked, flat, waited] = [0, 0, 0];
  for (const row of rows) {
    const {expect, ...asked} = Object.fromEntries(Object.entries(row)
      .map(([name, value]) => [name, name === 'expect' ? value : BigInt(value)]));
    const ask = {...asked, mark: BigInt(mark), bandBps: BigInt(bandBps), slot: BigInt(slot),
      ...countedWindow(asked, asked.lookSlot, BigInt(slot))};
    const wanted = expect.error ? {error: Number(expect.error)} : {price: BigInt(expect.price), qty: BigInt(expect.qty)};
    assert.deepEqual(quote(pool, ask), wanted, JSON.stringify(row));
    waited += wanted.error === ERROR.lookNeeded ? 1 : 0;
    // the opening room asks the same rule, against the pool's own position and on a flat pool
    if (ask.oldPrice !== 0n) continue;
    const record = {gapBps: 0n, follower: ask.follower, lookPrice: ask.lookPrice, lookSlot: ask.lookSlot, high: ask.high,
      low: ask.low};
    // the ceiling leaves the row's quantity, so that the largest fill is the row's
    const market = {state: 'active', markPrice: ask.mark, imBps: ask.bandBps + 1_667n, mmBps: 1_667n, maxOi: ask.qty,
      oiLong: 0n, oiShort: 0n, lastOracleSlot: ask.slot, maxStaleness: 50n};
    const {fills} = openingRoom(pool, {takerBuys: ask.takerBuys !== 0n, market, slot: ask.slot, makerSide: ask.makerSide,
      held: ask.makerContracts, record});
    // a row whose price does not fit whole may fit in a part
    if (wanted.error) assert.ok(fills.length === 0 || fills[0].qty < ask.qty, JSON.stringify(row));
    else {
      assert.equal(fills[0].price, wanted.price, JSON.stringify(row));
      assert.equal(fills[0].qty, ask.makerContracts === 0n ? wanted.qty : ask.makerContracts, JSON.stringify(row));
      if (ask.makerContracts === 0n) flat += 1; else looked += 1;
    }
  }
  assert.ok(rows.length === 348 && looked > 60 && flat > 60 && waited > 40, `${rows.length} rows, ${looked} and ${flat} fills, ${waited} refusals`);
});
