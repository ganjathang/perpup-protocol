// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The matcher's client on its own. That the program answers as `quote` does is checked by the harness.
import assert from 'node:assert/strict';
import test from 'node:test';
import {BPS, ERROR, POS_SCALE, SIDE, capacity, initData, quote, requestBytes, workingSettings} from './matcher.mjs';
import {cases} from './quote-cases.mjs';

const ONE = POS_SCALE;
const contracts = n => BigInt(n) * ONE;
// A pool of 1,500 at a mark of 1: capacity 100 contracts. The price is at 1,000,000 so that a bps is 100 ticks.
const mark = ONE;
const pool = {money: contracts(1_500), depth: 1n << 62n, halfSpread: 38n, skew: 75n, slope: 200n, maxOi: contracts(200)};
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

test('openings end at the capacity, a closing taker may go on to maxOi on the steeper line', () => {
  const held = {makerSide: SIDE.short, makerContracts: contracts(90), qty: contracts(30)};
  assert.deepEqual(quote(pool, ask(held), false), {price: mark + 10_925n, qty: contracts(10)});
  // 10 contracts on the line up to the capacity, 20 above it: (10 * 109.25 + 20 * (38 + 75 + 20)) / 30
  assert.deepEqual(quote(pool, ask(held), true), {price: mark + (10n * 10_925n + 20n * 13_300n + 29n) / 30n, qty: contracts(30)});
  assert.equal(quote(pool, ask({...held, makerContracts: contracts(100)}), false).error, ERROR.oiLimitExceeded);
});

test('a fill that reduces the pool pays the half-spread, is cut at flat, and at an old price pays nothing', () => {
  // the pool is short: a selling taker makes it buy back
  const held = {takerBuys: 0n, makerSide: SIDE.short, makerContracts: contracts(90), qty: contracts(500)};
  assert.deepEqual(quote(pool, ask(held), false), {price: mark - 3_800n, qty: contracts(90)});
  assert.deepEqual(quote(pool, ask({...held, oldPrice: 1n}), false), {price: mark, qty: contracts(90)});
  assert.equal(quote(pool, ask({...held, takerBuys: 1n, oldPrice: 1n}), true).error, ERROR.oracleStale);
});

test('with capacity 0 a closing taker is quoted at the edge of the band', () => {
  const empty = {...pool, depth: 0n};
  assert.equal(quote(empty, ask({}), false).error, ERROR.oiLimitExceeded);
  assert.equal(distance(quote(empty, ask({}), true)), mark * 1_667n / BPS);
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
  assert.equal(initData({portfolio: key, marketId: 1n, depth: 2n, halfSpread: 3n, skew: 4n, slope: 5n, maxOi: 6n}).length, 88);
  assert.equal(requestBytes({number: 1n, ...ask({}), marketId: 1n}).length, 64);
});
