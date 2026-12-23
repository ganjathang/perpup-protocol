// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Compute budget instructions and the two limits the contract sets for a sender (10.5 and 14.2).
import {COMPUTE_BUDGET_PROGRAM} from './addresses.mjs';
import {pack} from './bytes.mjs';

export const PROPOSAL_COMPUTE_LIMIT = 400_000;

const GRADUATION_BASE = 111_574;
const UNITS_PER_TRIED_BUMP = 1_500;
/** Largest count whose limit still fits a transaction with its full margin; a limit of the client. */
export const MAX_TRIED_BUMPS = 858;

export const setComputeUnitLimit = units => ({programId: COMPUTE_BUDGET_PROGRAM, keys: [], data: pack(['u8', 2], ['u32', units])});
export const setComputeUnitPrice = microLamports => ({programId: COMPUTE_BUDGET_PROGRAM, keys: [], data: pack(['u8', 3], ['u64', microLamports])});

const [REFRESH_BASE, REFRESH_VARIANTS] = [6_000, 1_000]; // at most 2,780 units measured, the budget instructions included
export const PUBLISH_LIMIT = 10_000; // 953 units measured for a round that is shown already
export const MAX_REFRESH_LIMIT = REFRESH_BASE + REFRESH_VARIANTS - 1;
/** Another limit for each of a thousand refreshes in a row, so that no two of a market have the same signature. */
export const refreshComputeLimit = attempt => REFRESH_BASE + attempt % REFRESH_VARIANTS;

export function graduationComputeLimit(triedBumps) {
  if (triedBumps > MAX_TRIED_BUMPS) throw new RangeError(`${triedBumps} tried bumps do not fit a transaction; the limit is ${MAX_TRIED_BUMPS}`);
  return GRADUATION_BASE + UNITS_PER_TRIED_BUMP * triedBumps;
}
