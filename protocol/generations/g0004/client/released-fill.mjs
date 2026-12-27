// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How the released line closes a position against its pool: which of the two fills Core and the matcher allow, the most
// the matcher fills in it, and the holding that Core leaves behind it.
import {FILL_MODE} from '../../g0003/client/instructions/market.mjs';
import {SIDE} from './core-accounts.mjs';
import {contractsOf} from './portfolio-assert.mjs';

/** Where the matcher's context keeps the most its market may hold and the most one fill takes. */
const MOST_HELD_AT = 392;
const MOST_FILLED_AT = 400;

const least = (a, b) => (a < b ? a : b);
const ceil = (a, b) => (a + b - 1n) / b;

/**
 * The fill that the pool's side asks for, and the most the matcher fills in it. A pool on the other side of the holder
 * reduces with it and takes no more than it holds; a flat pool, or one on the holder's side, takes the position over, up
 * to what its matcher lets it hold.
 */
export function releasedFill(market, theirs, {buys, context}) {
  const [held, fill] = [context.readBigUInt64LE(MOST_HELD_AT), context.readBigUInt64LE(MOST_FILLED_AT)];
  const reduces = theirs.quantity > 0n && theirs.side === (buys ? SIDE.long : SIDE.short);
  if (reduces) return {mode: FILL_MODE.closing, most: least(fill, contractsOf(market, theirs.side, theirs.quantity))};
  const room = held > theirs.quantity ? held - theirs.quantity : 0n;
  return {mode: FILL_MODE.handOver, most: least(fill, room)};
}

/**
 * What the holder's position is behind a fill of `quantity` contracts, as Core computes it: the raw units it takes off are
 * rounded up, and a fill against the other side changes the ratio of raw units to contracts of the holder's own side.
 */
export function releasedAfter(market, taker, theirs, {quantity, mode}) {
  const long = taker.side === SIDE.long;
  const [raws, contracts] = long ? [market.rawBasisLong, market.oiLong] : [market.rawBasisShort, market.oiShort];
  const most = raws > contracts ? taker.quantity * contracts / raws : least(taker.quantity, contracts);
  const proportional = raws > contracts ? ceil(quantity * raws, contracts) : quantity;
  const reduced = quantity >= most ? taker.quantity : least(taker.quantity, proportional > 0n ? proportional : 1n);
  const left = taker.quantity - reduced;
  const closing = mode === FILL_MODE.closing;
  const [rawsThen, contractsThen] = closing ? [raws - reduced, contracts - quantity] : [raws, contracts];
  const effective = rawsThen > contractsThen ? left * contractsThen / rawsThen : left;
  // A remainder worth no contract goes with the pool's position when that closes in the same fill.
  const gone = left === 0n || (closing && effective === 0n && quantity === contractsOf(market, theirs.side, theirs.quantity));
  return {marketId: market.marketId, side: gone ? SIDE.none : taker.side, quantity: gone ? 0n : left, effective: gone ? 0n : effective,
    pendingProfit: 0n, backing: 0n};
}
