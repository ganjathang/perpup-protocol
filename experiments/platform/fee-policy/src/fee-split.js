// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
export const U64_MAX = (1n << 64n) - 1n;
export const BPS = 10_000n;
export const MAX_TREASURY_SHARE_BPS = 4000n;

function requireBigIntInRange(value, max, field) {
  if (typeof value !== 'bigint' || value < 0n || value > max) {
    throw new RangeError(field);
  }
}

// Generation 2 PoolMath.lean:94–97 carries the LP numerator remainder.
// Launch.lean:252–255,276–279 credits the treasury with the whole-atom complement.
export function splitFees({ feesIn, carryInBps, treasuryShareBps }) {
  requireBigIntInRange(feesIn, U64_MAX, 'feesIn');
  requireBigIntInRange(carryInBps, BPS - 1n, 'carryInBps');
  requireBigIntInRange(treasuryShareBps, MAX_TREASURY_SHARE_BPS, 'treasuryShareBps');
  const numerator = feesIn * (BPS - treasuryShareBps) + carryInBps;
  const lpPart = numerator / BPS;
  return { lpPart, treasuryPart: feesIn - lpPart, carryOutBps: numerator % BPS };
}

// The input state is immutable. A successful transition settles accrued fees at
// the current share, checks the destination balances, then installs the new share.
export function settleAndChangePolicy(state, { feesIn, nextTreasuryShareBps }) {
  const { treasuryShareBps, carryBps, lpCapital, treasuryAccrued } = state;
  requireBigIntInRange(lpCapital, U64_MAX, 'lpCapital');
  requireBigIntInRange(treasuryAccrued, U64_MAX, 'treasuryAccrued');
  const split = splitFees({ feesIn, carryInBps: carryBps, treasuryShareBps });
  const nextLpCapital = lpCapital + split.lpPart;
  const nextTreasuryAccrued = treasuryAccrued + split.treasuryPart;
  // Generation 2 Launch.lean:272–278 checks the updated u64 balances.
  requireBigIntInRange(nextLpCapital, U64_MAX, 'lpCapital');
  requireBigIntInRange(nextTreasuryAccrued, U64_MAX, 'treasuryAccrued');
  requireBigIntInRange(nextTreasuryShareBps, MAX_TREASURY_SHARE_BPS, 'nextTreasuryShareBps');
  return {
    split,
    state: {
      treasuryShareBps: nextTreasuryShareBps,
      carryBps: split.carryOutBps,
      lpCapital: nextLpCapital,
      treasuryAccrued: nextTreasuryAccrued,
    },
  };
}

export function feeSplitVectors() {
  const vectors = [];
  for (const treasuryShareBps of [0n, 1n, 1999n, 2000n, 2001n, 3999n, 4000n]) {
    for (const feesIn of [0n, 1n, 2n, 3n, 4n, 5n, 6n, 9999n, 10_000n, 10_001n, U64_MAX - 1n, U64_MAX]) {
      for (const carryInBps of [0n, 8000n, 9999n]) {
        const input = { feesIn, carryInBps, treasuryShareBps };
        vectors.push({ input, expected: splitFees(input) });
      }
    }
  }

  const initialState = { treasuryShareBps: 2000n, carryBps: 0n, lpCapital: 0n, treasuryAccrued: 0n };
  const recurringShares = [0n, 4000n, 2000n, 1n, 3999n];
  let state = initialState;
  const changes = Array.from({ length: 100 }, (_, index) => {
    const input = {
      feesIn: index === 0 ? 1n : BigInt(index % 17),
      nextTreasuryShareBps: recurringShares[index % recurringShares.length],
    };
    const expected = settleAndChangePolicy(state, input);
    state = expected.state;
    return { input, expected };
  });

  const baseSplit = { feesIn: 1n, carryInBps: 0n, treasuryShareBps: 2000n };
  const baseChange = { feesIn: 1n, nextTreasuryShareBps: 0n };
  return {
    denominatorBps: BPS,
    u64Max: U64_MAX,
    treasuryShareRangeBps: { min: 0n, max: MAX_TREASURY_SHARE_BPS },
    vectors,
    policySequence: { initialState, changes },
    balanceBoundaryCases: [
      {
        id: 'maximum-lp-balance',
        state: { ...initialState, carryBps: 9999n, treasuryShareBps: 0n },
        input: { ...baseChange, feesIn: U64_MAX },
        expected: {
          split: { lpPart: U64_MAX, treasuryPart: 0n, carryOutBps: 9999n },
          state: { ...initialState, treasuryShareBps: 0n, lpCapital: U64_MAX, carryBps: 9999n },
        },
      },
      {
        id: 'maximum-treasury-balance',
        state: { ...initialState, treasuryAccrued: U64_MAX - 1n },
        input: baseChange,
        expected: {
          split: { lpPart: 0n, treasuryPart: 1n, carryOutBps: 8000n },
          state: { ...initialState, treasuryShareBps: 0n, treasuryAccrued: U64_MAX, carryBps: 8000n },
        },
      },
    ],
    rejectedSplits: [
      { input: { ...baseSplit, feesIn: -1n }, expectedError: 'feesIn' },
      { input: { ...baseSplit, feesIn: U64_MAX + 1n }, expectedError: 'feesIn' },
      { input: { ...baseSplit, carryInBps: -1n }, expectedError: 'carryInBps' },
      { input: { ...baseSplit, carryInBps: 10_000n }, expectedError: 'carryInBps' },
      { input: { ...baseSplit, treasuryShareBps: -1n }, expectedError: 'treasuryShareBps' },
      { input: { ...baseSplit, treasuryShareBps: 4001n }, expectedError: 'treasuryShareBps' },
    ],
    rejectedPolicyChanges: [
      {
        state: { ...initialState, treasuryShareBps: 0n, lpCapital: U64_MAX },
        input: baseChange, expectedError: 'lpCapital',
      },
      {
        state: { ...initialState, treasuryAccrued: U64_MAX },
        input: baseChange, expectedError: 'treasuryAccrued',
      },
      { state: initialState, input: { ...baseChange, nextTreasuryShareBps: -1n }, expectedError: 'nextTreasuryShareBps' },
      { state: initialState, input: { ...baseChange, nextTreasuryShareBps: 4001n }, expectedError: 'nextTreasuryShareBps' },
    ],
  };
}
