// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The order-size and position limits the Matcher applies to a market, at the offsets of the pinned Matcher.
import {unpack} from './bytes.mjs';

const [SIZE, MAGIC] = [1_856, Buffer.from('MRET')];
/** The Wrapper makes a context for one market, which is the first of its table. */
const [PAUSED_AT, EXIT_REQUEST_AT, EXIT_UNLOCK_AT] = [168, 320, 328];
const [MARKET_ID_AT, INVENTORY_AT, LARGEST_FILL_AT] = [176, 392, 400];

/** `{fill, inventory}`: the largest quantity one trade can fill and the largest position the pool takes; null when the account is not the context of this market. */
export function matcherLimits(account, matcher, marketId) {
  if (account?.owner !== matcher || account.data.length !== SIZE || !account.data.subarray(0, 4).equals(MAGIC)) return null;
  return unpack('u64', account.data, MARKET_ID_AT) === marketId ? {fill: unpack('u64', account.data, LARGEST_FILL_AT), inventory: unpack('u64', account.data, INVENTORY_AT)} : null;
}
export function matcherStatus(account, matcher, marketId) {
  if (!matcherLimits(account, matcher, marketId)) return null;
  const {data} = account;
  return {paused: data[PAUSED_AT] !== 0, exiting: unpack('u64', data, EXIT_REQUEST_AT) !== 0n,
    exitUnlockSlot: unpack('u64', data, EXIT_UNLOCK_AT)};
}

export const largestFill = (...of) => matcherLimits(...of)?.fill ?? null;
