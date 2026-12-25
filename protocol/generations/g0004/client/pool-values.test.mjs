// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import {ZERO_KEY} from './bytes.mjs';
import {afterClaim, givenUp, lastShares} from './pool-values.mjs';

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
  const pool = {market: 'M'};
  const market = {state: 'resolved', totalPosPnl: 5n, realizedPool: 9n, resolvedNum: 1n, resolvedDen: 1n, buffer: 0n, insurance: 0n,
    rewardAccrued: 0n, insuranceAuth: ZERO_KEY, bufferAuth: ZERO_KEY, rewardRecipient: ZERO_KEY};
  const after = afterClaim({pool, market, portfolio: {legs: [{market: 'M', posPnl: 5n}]}});
  assert.equal(after.claimed, 5n);
  assert.deepEqual([after.market.realizedPool, after.market.totalPosPnl, after.market.rewardAccrued], [0n, 0n, 4n]);
});
