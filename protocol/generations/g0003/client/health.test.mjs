// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {SIDE, readMarket, readPortfolio} from './core-accounts.mjs';
import {loadSuite} from './fixtures/load.mjs';
import {marginsOf} from './evidence.mjs';
import {ALL_ORDERS_LEGS, healthOf, ordersBefore, positionsOf, settleInOrder, takeoverOrder, takeoverRule} from './health.mjs';
import {ORDER, ORDER_MARK, RANGES} from './fixtures/takeover-cases.mjs';
import {atMark} from './mark.mjs';

const {identities: ids, vectors} = loadSuite('risk');
// Courses of a mark toward a price, recorded on the programs: at every step Core was asked to take the position over.
const courses = vectors.filter(({name}) => name.startsWith('Catch-up')).map(vector => {
  const {market: key, owner, steps} = vector.inputs;
  const portfolio = readPortfolio(vector.before.get(owner), ids.core);
  const markets = new Map(portfolio.legs.map(({market}) => [market, readMarket(vector.before.get(market), ids.core)]));
  const slot = BigInt(vector.slot);
  return {name: vector.name, key, portfolio, markets, slot, steps, row: positionsOf(portfolio, markets, slot).legs.find(({market}) => market === key)};
}).filter(({row}) => row);
const priced = courses.filter(({row}) => row.takeablePrice !== null);
const rowAt = ({key, portfolio, markets, slot}, mark) => {
  const {status, legs} = positionsOf(portfolio, new Map([...markets, [key, atMark(markets.get(key), mark)]]), slot);
  return {status, ...legs.find(({market}) => market === key)};
};

test('the price is stated for longs and for shorts', () => {
  assert.deepEqual([...new Set(priced.map(({row}) => row.side))].sort(), [SIDE.long, SIDE.short].sort());
  for (const {row, markets, key} of priced) {
    assert.equal(row.isTakeable, false);
    assert.ok(row.side === SIDE.long ? row.takeablePrice < markets.get(key).mark : row.takeablePrice > markets.get(key).mark);
  }
});

test('at the price the position can be taken or cannot pay, and one atom before it neither', () => {
  for (const course of priced) {
    const {row: {side, takeablePrice: price}, name} = course;
    const [at, before] = [rowAt(course, price), rowAt(course, side === SIDE.long ? price + 1n : price - 1n)];
    assert.ok(at.isTakeable || at.status === 'insolvent', name);
    assert.deepEqual([at.takeablePrice, at.reason], [null, at.isTakeable ? null : 'unstated'], name);
    assert.deepEqual([before.isTakeable, before.status === 'insolvent', before.takeablePrice, before.reason], [false, false, price, null], name);
  }
});

test('Core took the position over at every recorded mark beyond the price, and at none before it', () => {
  let [beyond, short] = [0, 0];
  for (const {row: {side, takeablePrice: price}, steps, name} of priced) {
    for (const {mark, takeover} of steps) {
      const isBeyond = side === SIDE.long ? BigInt(mark) <= price : BigInt(mark) >= price;
      // 116 is Core's "healthy"; an accepted takeover or a loss that cannot be paid (107) are both past the price.
      assert.equal(!takeover.includes('Custom(116)'), isBeyond, `${name} at the mark ${mark}: ${takeover}`);
      if (isBeyond) beyond++; else short++;
    }
  }
  assert.ok(beyond > 0 && short > 0);
});

test('nothing is stated for a position that can be taken already, or in a market that does not trade', () => {
  const course = priced[0];
  const taken = rowAt(course, course.row.takeablePrice);
  if (taken.isTakeable) assert.equal(taken.takeablePrice, null);
  const {key, portfolio, markets, slot} = course;
  const ended = positionsOf(portfolio, new Map([...markets, [key, {...markets.get(key), state: 'windDown'}]]), slot).legs.find(({market}) => market === key);
  // Core refuses a takeover in a market that ended and clears the position instead: that is its own word.
  assert.deepEqual([ended.takeover, ended.isTakeable, ended.takeablePrice, ended.reason], ['ended', false, null, null]);
  const funded = positionsOf(portfolio, new Map([...markets, [key, {...markets.get(key), fundingConfig: 1n}]]), slot).legs.find(({market}) => market === key);
  assert.deepEqual([funded.takeover, funded.takeablePrice, funded.reason, course.row.reason], ['later', null, 'unstated', null]);
  assert.deepEqual([course.row.takeover, taken.isTakeable && taken.takeover], ['later', taken.isTakeable && 'now']);
  assert.deepEqual(positionsOf(portfolio, new Map([...markets, [key, {...markets.get(key), state: 'malformed'}]]), slot), {status: 'unknown', legs: []});
});

// Portfolios made up: one to four positions, long and short, with moves of the mark that are not settled yet, profit
// waiting to be paid, margin locked in full, in part or not at all, and sides that were partly closed. With a `scale`
// of 1 the marks are small enough to try every one.
function madeUp(seed, scale = 1n) {
  let state = BigInt(seed) * 2_654_435_761n + 1n;
  const below = n => { state = (state * 6_364_136_223_846_793_005n + 1_442_695_040_888_963_407n) % 2n ** 64n; return (state >> 33n) % BigInt(n); };
  const pick = (...all) => all[Number(below(all.length))];
  const base = courses[0].markets.get(courses[0].key);
  const markets = new Map();
  let wanted = 0n;
  const legs = Array.from({length: Number(below(4)) + 1}, (_, i) => {
    const [key, side, quantity, mark] = [`market ${i}`, pick(SIDE.long, SIDE.short), (below(400) + 1n) * 1_000_000n, (200n + below(1_200)) * scale + below(scale)];
    const raw = quantity + below(3) * 1_000_000n;
    const open = pick(raw, raw, raw * (30n + below(70)) / 100n);
    const profit = pick(0n, 0n, below(quantity * mark / 20_000_000n + 1n));
    const openProfit = profit + pick(0n, below(1_000n * scale));
    const market = {...base, mark, minMm: pick(1n, 50n * scale, 10_000n * scale), oiLong: open, oiShort: open, rawLong: raw, rawShort: raw,
      openProfit, realizedProfit: pick(openProfit, openProfit, below(openProfit + 1n))};
    markets.set(key, market);
    const index = side === SIDE.long ? market.kLong : market.kShort;
    const moved = pick(0n, 0n, below(mark / 5n + 1n)) * 10_000n * pick(1n, -1n);
    const [mm, im] = marginsOf({quantity}, {...market, mark: mark + pick(0n, mark / 20n, -(mark / 20n))}, open, raw);
    wanted += mm;
    return {...courses[0].portfolio.legs[0], market: key, side, quantity, entryK: index + moved, profit, mm, im, lockedMm: pick(mm, mm, mm / 2n, 0n)};
  });
  const capital = wanted * below(250) / 100n;
  return {portfolio: {...courses[0].portfolio, capital, legs}, markets, slot: base.lastOracleSlot};
}

// Every order in which anyone may refresh before a takeover, counted here once more: each leg at least once, at most one twice, the target last.
function everyOrder(keys, target) {
  const found = [];
  const extend = order => {
    if (order.at(-1) === target && keys.every(key => order.includes(key))) found.push(order);
    if (order.length <= keys.length) for (const key of keys) if (order.at(-1) !== key) extend([...order, key]);
  };
  extend([]);
  return found;
}
/** Whether the position in `key` can be taken over in any order, or the account cannot pay, with its market at `mark`. */
function isDueAt({portfolio, markets, slot}, key, mark) {
  const there = new Map([...markets, [key, atMark(markets.get(key), mark)]]);
  if (healthOf(portfolio, there, slot).status === 'insolvent') return true;
  return everyOrder(portfolio.legs.map(({market}) => market), key).some(order => {
    const state = settleInOrder(portfolio, there, order);
    return state.legs.every(({missing}) => missing === 0n) && takeoverRule(state.portfolio, state.markets, key, slot).isTakeable;
  });
}

test('with two ranges of marks that take a position, no price is stated behind the first', () => {
  const {takeablePrice: price, takeover, reason} = positionsOf(RANGES.portfolio, RANGES.markets, RANGES.slot).legs.find(({market}) => market === 'm1');
  // The account is below its margin already, and the short is only left while the long beside it is taken: no price is ahead.
  assert.deepEqual([takeover, price, reason], ['later', null, 'reached']);
  assert.equal(Array.from({length: 400}, (_, i) => 215n + BigInt(i)).find(mark => isDueAt(RANGES, 'm1', mark)), 228n);
});

test('a position that only another order of the refreshes takes is taken now, and its price is not behind that mark', () => {
  const {portfolio, markets, slot} = ORDER;
  const {takeablePrice: price} = positionsOf(portfolio, markets, slot).legs.find(({market}) => market === 'm0');
  assert.ok(price > markets.get('m0').mark && price <= ORDER_MARK, `the price is ${price}`);
  const there = new Map([...markets, ['m0', atMark(markets.get('m0'), ORDER_MARK)]]);
  const order = takeoverOrder(portfolio, there, slot, 'm0');
  assert.ok(order && !ordersBefore(['m0', 'm1', 'm2'], 'm0').slice(0, 2).some(usual => usual.join() === order.join()), `the order is ${order}`);
  const row = positionsOf(portfolio, there, slot);
  assert.deepEqual([row.status, row.legs.find(({market}) => market === 'm0').takeover], ['below', 'now']);
});

test('every order is tried up to four legs, and the two usual ones above', () => {
  const keys = count => Array.from({length: count}, (_, i) => `m${i}`);
  assert.equal(ALL_ORDERS_LEGS, 4);
  for (const count of [1, 2, 3, 4]) assert.deepEqual(new Set(ordersBefore(keys(count), 'm0').map(String)), new Set([...everyOrder(keys(count), 'm0'), ['m0', ...keys(count).slice(1), 'm0'], [...keys(count).slice(1), 'm0']].map(String)));
  assert.deepEqual(ordersBefore(keys(5), 'm1'), [['m0', 'm2', 'm3', 'm4', 'm1'], ['m1', 'm0', 'm2', 'm3', 'm4', 'm1']]);
});

for (const [scale, seeds, name] of [[1n, 120, 'every mark'], [40_000n, 40, 'four hundred marks on the way, at marks as large as real ones']]) {
  test(`the price is never behind the first mark that takes the position in any order, and without one none does: ${name}, in made-up portfolios`, () => {
    const FURTHEST = 1_500n * scale;
    const seen = {stated: 0, exact: 0, early: 0, percent: 0, most: 0, none: 0, noneOfSeveral: 0, noneWithProfit: 0, reached: 0, now: 0, sides: new Set(), counts: new Set()};
    for (let seed = 1; seed <= Number(process.env.HEALTH_SEEDS ?? seeds); seed++) {
      const made = madeUp(seed, scale);
      const {status, legs} = positionsOf(made.portfolio, made.markets, made.slot);
      for (const {market: key, side, takeover, takeablePrice: price, reason} of legs) {
        const {mark} = made.markets.get(key);
        const step = side === SIDE.long ? -1n : 1n;
        const isDue = at => isDueAt(made, key, at);
        if (status === 'insolvent') { assert.deepEqual([price, reason], [null, takeover === 'later' ? 'unstated' : null]); continue; }
        // `now` is what any order takes: the keeper acts on it.
        assert.equal(takeover === 'now', isDue(mark), `seed ${seed}, ${key}: ${takeover} at the mark ${mark}`);
        if (takeover === 'now') { assert.deepEqual([price, reason], [null, null]); seen.now++; continue; }
        assert.ok(price === null ? reason === 'none' || reason === 'reached' : reason === null && (price - mark) * step > 0n, `seed ${seed}, ${key}: ${price}, ${reason}`);
        if (reason === 'reached') { seen.reached++; continue; }
        const end = price ?? (side === SIDE.long ? 0n : mark + FURTHEST);
        const far = (end - mark) * step;
        if (far > FURTHEST) continue;
        const stride = scale === 1n ? 1n : far / 400n + 1n;
        for (let at = mark + step; (end - at) * step > 0n; at += step * stride) assert.equal(isDue(at), false, `seed ${seed}, ${key}: ${price} is stated at the mark ${mark}, and ${at} takes it already`);
        if (reason === 'none') {
          // No mark at all: every one down to 1 for a long; for a short every one of the next, then marks up to a thousand times this one.
          const last = side === SIDE.long ? 1n : mark * 1_000n;
          for (let at = end; (last - at) * step >= 0n; at += step * ((at - mark) * step / 40n + 1n)) assert.equal(isDue(at), false, `seed ${seed}, ${key}: no mark is said to take it at ${mark}, and ${at} does`);
          assert.equal(isDue(last), false, `seed ${seed}, ${key}: the furthest mark`);
          seen.none++;
          if (made.portfolio.legs.length > 1) seen.noneOfSeveral++;
          if (made.portfolio.legs.some(({profit}) => profit > 0n)) seen.noneWithProfit++;
          continue;
        }
        seen.stated++;
        seen.sides.add(side);
        seen.counts.add(made.portfolio.legs.length);
        if (made.portfolio.legs.length === 1) assert.equal(isDue(price), true, `seed ${seed}, ${key}: alone, ${price} takes it`);
        if (scale !== 1n) continue;
        // How much too early: the first mark that really takes it, looked for as far again as the price is away, and no further than the scan goes.
        let first = price;
        while (!isDue(first) && (first - price) * step < far + 50n) first += step;
        if (first === price) { seen.exact++; continue; }
        const percent = Number((first - price) * step * 10_000n / mark) / 100;
        seen.early++;
        seen.percent += percent;
        seen.most = Math.max(seen.most, percent);
      }
    }
    assert.deepEqual([[...seen.sides].sort(), [...seen.counts].sort()], [[SIDE.long, SIDE.short].sort(), [1, 2, 3, 4]]);
    assert.ok(seen.stated > seeds / 2 && seen.now > 0 && seen.noneOfSeveral > 2 && seen.noneWithProfit > 2, JSON.stringify(seen));
    if (scale === 1n) assert.ok(seen.exact * 2 > seen.stated, `${seen.exact} of ${seen.stated} stated prices are the first mark that takes the position`);
    if (process.env.HEALTH_SEEDS) console.log(name, {...seen, percent: seen.early ? seen.percent / seen.early : 0});
  });
}

test('the rules load in a browser: nothing below them needs Node but the one file the app replaces', () => {
  const REPLACED = /\.\.\/client\/lib\/solana\.mjs$/;
  const [seen, outside] = [new Set(), new Set()];
  const walk = url => {
    if (seen.has(url.href)) return;
    seen.add(url.href);
    for (const [, name] of readFileSync(url, 'utf8').matchAll(/^(?:import|export)\b[^'"]*?from\s*['"]([^'"]+)['"]/gms)) {
      if (!name.startsWith('.')) outside.add(name);
      else if (!REPLACED.test(name)) walk(new URL(name, url));
      else outside.add('the replaced file');
    }
  };
  walk(new URL('./health.mjs', import.meta.url));
  assert.ok(seen.size > 4);
  assert.deepEqual([...outside], ['the replaced file']);
});
