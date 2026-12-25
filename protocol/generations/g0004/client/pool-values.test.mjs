// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import {ZERO_KEY} from './bytes.mjs';
import {afterClaim, asFound, givenUp, lastShares, markSteps, resolvedRedemption} from './pool-values.mjs';

test('a sum above 64 bits is not told as part of the buffer', () => {
  const values = {total: 1n, equity: (1n << 64n) - 2n, profit: 2n, buffer: 0n};
  assert.deepEqual(givenUp(values, 1n), {unpaidProfit: 1n, buffer: 0n});
});

test('a holding too small for the suggested rest is said to be so', () => {
  const values = {total: 100n, profit: 0n, buffer: 1_000n};
  assert.deepEqual(lastShares(values, 100n, 100n), {buffer: 1_000n, keep: 100n, capped: true});
  assert.equal(lastShares({...values, buffer: 3n}, 100n, 100n).capped, false);
  assert.equal(lastShares(values, 99n, 100n), null);
});

test('the claim of the pool leaves no realized pool behind', () => {
  const pool = {market: 'M', marketId: 1n};
  const market = {state: 'resolved', dex: 'D', marketId: 1n, totalPosPnl: 5n, realizedPool: 9n, resolvedNum: 1n, resolvedDen: 1n, buffer: 0n, insurance: 0n,
    rewardAccrued: 0n, insuranceAuth: ZERO_KEY, bufferAuth: ZERO_KEY, rewardRecipient: ZERO_KEY};
  const after = afterClaim({pool, dex: 'D', market, portfolio: {legs: [{market: 'M', posPnl: 5n}]}});
  assert.equal(after.claimed, 5n);
  assert.deepEqual([after.market.realizedPool, after.market.totalPosPnl, after.market.rewardAccrued], [0n, 0n, 4n]);
});

test('half a step in the slot after the last one doubles the cranks the mark needs', () => {
  const market = {markPrice: 50_000_000n, maxMoveBps: 75n, oiLong: 1n, oiShort: 1n, rawBasisLong: 1n, rawBasisShort: 1n, activeLegs: 2n};
  assert.deepEqual(markSteps(market, 51_000_000n), {least: 3, most: 6});
  assert.deepEqual(markSteps(market, 50_000_000n), {least: 0, most: 0});
});

test('a market with another DEX or id at the address is gone for the pool', () => {
  const inputs = {pool: {marketId: 1n}, dex: 'D'};
  const market = {state: 'active', dex: 'D', marketId: 1n};
  assert.equal(asFound(inputs, market), market);
  for (const other of [{dex: 'E'}, {marketId: 2n}]) assert.equal(asFound(inputs, {...market, ...other}).state, 'gone');
  assert.throws(() => asFound({pool: inputs.pool}, market), /need `dex`/);
});

test('a resolved redemption without a clock is a programming error', () => {
  assert.throws(() => resolvedRedemption({}, undefined, 1n), /needs `clock`/);
});
