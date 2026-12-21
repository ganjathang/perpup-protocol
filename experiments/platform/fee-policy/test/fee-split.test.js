// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import test from 'node:test';
import { feeSplitVectors, settleAndChangePolicy, splitFees, U64_MAX } from '../src/fee-split.js';

const DEN = 10_000n;

function assertConservation(input, result) {
  const { feesIn, carryInBps, treasuryShareBps } = input;
  const { lpPart, treasuryPart, carryOutBps } = result;
  assert.equal(lpPart + treasuryPart, feesIn);
  // Whole atoms plus the change in fractional allocation conserve the exact fee
  // entitlement on both sides. The change is positive for LP and negative for treasury.
  const carryDelta = carryOutBps - carryInBps;
  assert.equal(lpPart * DEN + carryDelta, feesIn * (DEN - treasuryShareBps));
  assert.equal(treasuryPart * DEN - carryDelta, feesIn * treasuryShareBps);
  assert.ok(carryOutBps >= 0n && carryOutBps < DEN);
  assert.ok(lpPart >= 0n && lpPart <= U64_MAX);
  assert.ok(treasuryPart >= 0n && treasuryPart <= U64_MAX);
}

test('split conserves whole fees and fractional entitlements for all 4,001 shares', () => {
  for (let share = 0n; share <= 4000n; share++) {
    for (const [feesIn, carryInBps] of [[0n, 9999n], [1n, 0n], [1n, 9999n], [123_457n, 4321n], [U64_MAX, 9999n]]) {
      const input = { feesIn, carryInBps, treasuryShareBps: share };
      assertConservation(input, splitFees(input));
    }
  }
});

test('fixed 20% treasury share matches the Generation 2 quotient/remainder algorithm', () => {
  const amounts = Array.from({ length: 256 }, (_, index) => BigInt(index));
  for (let offset = 0n; offset < 5n; offset++) amounts.push(U64_MAX - offset);
  for (const feesIn of amounts) {
    for (const carryInBps of [0n, 1n, 1999n, 2000n, 4000n, 6000n, 7999n, 8000n, 9999n]) {
      // Generation 2 PoolMath.lean:94–97, using its division by five decomposition.
      const tail = (feesIn % 5n) * 8000n + carryInBps;
      const lpPart = (feesIn / 5n) * 4n + tail / 10_000n;
      assert.deepEqual(splitFees({ feesIn, carryInBps, treasuryShareBps: 2000n }), {
        lpPart, treasuryPart: feesIn - lpPart, carryOutBps: tail % 10_000n,
      });
    }
  }
});

test('100 share changes preserve cumulative carry and settle each receipt at the old share', () => {
  const { initialState, changes } = feeSplitVectors().policySequence;
  assert.equal(changes.length, 100);
  let state = initialState;
  let totalFees = 0n;
  let lpEntitlement = 0n;
  for (const [index, { input, expected }] of changes.entries()) {
    totalFees += input.feesIn;
    lpEntitlement += input.feesIn * (DEN - state.treasuryShareBps);
    const result = settleAndChangePolicy(Object.freeze(state), input);
    assert.deepEqual(result, expected);
    assert.deepEqual(result.state, {
      treasuryShareBps: input.nextTreasuryShareBps,
      carryBps: lpEntitlement % DEN,
      lpCapital: lpEntitlement / DEN,
      treasuryAccrued: totalFees - lpEntitlement / DEN,
    });
    if (input.feesIn === 0n || state.treasuryShareBps === 0n) {
      assert.equal(result.state.carryBps, state.carryBps);
    }
    if (index === 0) {
      assert.deepEqual(result.split, { lpPart: 0n, treasuryPart: 1n, carryOutBps: 8000n });
    }
    state = result.state;
  }
});

test('vectors include unique split inputs and reach both u64 balance limits exactly', () => {
  const { vectors, balanceBoundaryCases } = feeSplitVectors();
  assert.equal(vectors.length, 252);
  const keys = new Set(vectors.map(({ input }) =>
    [input.feesIn, input.carryInBps, input.treasuryShareBps].join('/')));
  assert.equal(keys.size, vectors.length);
  for (const { input, expected } of vectors) assertConservation(input, expected);

  assert.equal(U64_MAX, 18_446_744_073_709_551_615n);
  assert.equal(balanceBoundaryCases.length, 2);
  for (const { state, input, expected } of balanceBoundaryCases) {
    assert.deepEqual(settleAndChangePolicy(Object.freeze(state), input), expected);
  }
});

test('invalid inputs and overflowing destinations reject without changing state', () => {
  const { rejectedSplits, rejectedPolicyChanges } = feeSplitVectors();
  assert.equal(rejectedSplits.length, 6);
  assert.equal(rejectedPolicyChanges.length, 4);
  for (const { input, expectedError } of rejectedSplits) {
    assert.throws(() => splitFees(input), { name: 'RangeError', message: expectedError });
  }
  for (const { state, input, expectedError } of rejectedPolicyChanges) {
    assert.throws(() => settleAndChangePolicy(Object.freeze(state), input),
      { name: 'RangeError', message: expectedError });
  }
  assert.throws(() => splitFees({ feesIn: 1, carryInBps: 0n, treasuryShareBps: 0n }),
    { name: 'RangeError', message: 'feesIn' });
});
