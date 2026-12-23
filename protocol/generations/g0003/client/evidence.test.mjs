// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The borders of the valuation precondition. That its codes are those of the program is tested on
// recorded settlements in lp.test.mjs and in the telemetry.
import assert from 'node:assert/strict';
import test from 'node:test';
import {isEvidenceUsable, valuationClosed} from './evidence.mjs';

const digest = Buffer.alloc(24, 1);
const evidence = (price = {}, mintRef = {}, clock = {}) => ({price: {digest, publishTime: 5_000n, signedSlot: 900n, price: 10n, ...price},
  mintRef: {refDigest: digest, refTime: price.publishTime ?? 5_000n, armed: 0, armedAt: 0n, ...mintRef}, now: 5_000n, slot: 1_000n, ...clock});
const usable = (...parts) => isEvidenceUsable(evidence(...parts));

test('evidence is usable up to 60 seconds and 286 slots back, 30 seconds ahead, and in no slot ahead', () => {
  assert.deepEqual([4_940n, 4_939n, 5_030n, 5_031n].map(publishTime => usable({publishTime})), [true, false, true, false]);
  assert.deepEqual([714n, 713n, 1_000n, 1_001n].map(signedSlot => usable({signedSlot})), [true, false, true, false]);
  assert.equal(usable({digest: Buffer.alloc(24, 2)}), false);
  assert.equal(usable({}, {refTime: 4_999n}), false);
});

test('an armed movement limit counts for 1,200 seconds from its start', () => {
  assert.deepEqual([5_001n, 5_000n, 3_801n, 3_800n].map(armedAt => usable({}, {armed: 1, armedAt})), [true, false, false, true]);
});

test('on a side reduced by deleveraging the margin follows the effective quantity with its cushion', () => {
  const market = {state: 'active', mark: 10_000_000n, lastOracleSlot: 1_000n, imBps: 3_334n, mmBps: 1_667n, minMm: 10_000n, kLong: 7n, kShort: 9n, oiLong: 3_000_000n, oiShort: 0n, rawLong: 4_000_000n, rawShort: 4_000_000n};
  // 4,000,000 held, 3,000,000 effective: 30 USDC, and a cushion of 2 atoms.
  const leg = {market: 'M', side: 1, quantity: 4_000_000n, refreshSlot: 1_000n, postOracle: 1, bankrupt: 0, entryK: 7n, mm: 5_001_002n, im: 10_002_002n, lockedMm: 5_001_002n};
  const closed = (change, edited = market) => valuationClosed({...evidence({price: 10_000_000n}), pool: {market: 'M'}, market: edited, portfolio: {legs: [{...leg, ...change}]}});
  assert.equal(closed({}), null);
  assert.equal(closed({mm: 5_001_000n}), 1417);
  // The other side has no open interest left: only the floor remains.
  assert.equal(closed({side: 2, entryK: 9n, mm: 10_000n, im: 10_000n}), null);
  // The profit of a closed position is no position.
  assert.equal(closed({side: 0, quantity: 0n}), null);
  assert.equal(closed({}, {...market, state: 'resolved'}), null);
});
