// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How one refresh moves the mark of a market and what it does to the results of its positions
// (section 9.5; Adapter `computeCrankStep`, Core operation 4).
import {isEmpty} from './core-accounts.mjs';

const BPS = 10_000n;
const INDEX_SCALE = 10_000n;
/** Slots between two refreshes: in the slot directly after one, Core permits only half a step. */
export const PACE_SLOTS = 2n;
const quotientUp = (a, b, divisor) => (a * b + divisor - 1n) / divisor;

/** The mark after a refresh in `slot` toward `price`. */
export function nextMark(market, price, slot) {
  if (isEmpty(market)) return price;
  const {mark, maxMoveBps, lastOracleSlot} = market;
  const limit = mark * (slot === lastOracleSlot + 1n && maxMoveBps > 1n ? maxMoveBps / 2n : maxMoveBps) / BPS;
  if (price >= mark) return price - mark < limit ? price : mark + limit;
  return mark - price < limit ? price : mark - limit;
}

/** Refreshes until mark and price are equal, two slots apart; null when the steps are too small to arrive. */
export function refreshesTo(market, price, max = Infinity) {
  let count = 0;
  for (let {mark} = market; mark !== price && count < max; count++) {
    const next = nextMark({...market, mark}, price, market.lastOracleSlot + PACE_SLOTS);
    if (next === mark) return null;
    mark = next;
  }
  return count;
}

/** What a unit of each side gained or lost: a gain only on the part still open, rounded down, a loss rounded up. */
function movedIndices({oiLong, oiShort, rawLong, rawShort}, change) {
  const size = (change < 0n ? -change : change) * INDEX_SCALE;
  const gain = (open, raw) => (raw === 0n || open >= raw ? size : open * size / raw);
  const loss = (open, raw) => (raw === 0n ? size : quotientUp(open, size, raw));
  if (change === 0n) return [0n, 0n];
  return change > 0n ? [gain(oiLong, rawLong), -loss(oiShort, rawShort)] : [-loss(oiLong, rawLong), gain(oiShort, rawShort)];
}

/** The market with its mark at `mark` and the results of its positions moved with it. Null for a market with funding, which this release never has. */
export function atMark(market, mark) {
  if (market.fundingConfig !== 0n) return null;
  const [long, short] = movedIndices(market, mark - market.mark);
  return {...market, mark, kLong: market.kLong + long, kShort: market.kShort + short};
}

/** The market as a refresh in `slot` leaves it. Null for a market with funding. */
export function afterRefresh(market, price, slot) {
  const moved = atMark(market, nextMark(market, price, slot));
  return moved && {...moved, lastOracleSlot: slot};
}
