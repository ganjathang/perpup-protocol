// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The precondition under which the Wrapper values a pool that holds a position (section 11, codes 1433,
// 1417 and 1418), over decoded accounts. A flat pool needs none of it to settle its locked shares.
import {SIDE, isOpen} from './core-accounts.mjs';
import {ARMED_SECONDS, EVIDENCE_MAX_AGE_SECONDS, EVIDENCE_MAX_AGE_SLOTS, EVIDENCE_MAX_FUTURE_SECONDS} from './limits.mjs';

import {marginCharge, quotientUp} from './trade-values.mjs';
const DUST_STEP = 2_000_000n;

const recent = (time, posted, now, slot) => time - now <= EVIDENCE_MAX_FUTURE_SECONDS &&
  now - time <= EVIDENCE_MAX_AGE_SECONDS && posted <= slot && slot - posted <= EVIDENCE_MAX_AGE_SLOTS;
const isArmed = (ref, now) => ref.armed === 1 && ref.armedAt <= now && now - ref.armedAt < ARMED_SECONDS;

/** Whether an accepted reference can be published before the market price is refreshed. */
export function isReferenceUsable({mintRef, now, slot}) {
  return Boolean(mintRef?.hasHistory && !isArmed(mintRef, now) && recent(mintRef.refTime, mintRef.refPostedSlot, now, slot));
}

/** Whether the price account shows the current round, recent by time and slot, with no movement limit armed. */
export function isEvidenceUsable({price, mintRef, now, slot}) {
  return price.digest.equals(mintRef.refDigest) && price.publishTime === mintRef.refTime &&
    recent(price.publishTime, price.signedSlot, now, slot) && !isArmed(mintRef, now);
}

/** Core's margin of an open leg at the mark: maintenance and initial. */
export function marginsOf({quantity}, market, openInterest, raw) {
  if (quantity === 0n) return [0n, 0n];
  const isReduced = raw !== 0n && openInterest < raw;
  const effective = raw === 0n ? 0n : isReduced ? quotientUp(quantity, openInterest, raw) : quantity;
  const cushion = isReduced && effective > 0n ? (effective - 1n) / DUST_STEP + 1n : 0n;
  return [market.mmBps, market.imBps].map(bps => {
    if (effective === 0n) return market.minMm;
    const margin = marginCharge(effective, market.mark, bps) + cushion;
    return margin > market.minMm ? margin : market.minMm;
  });
}

function isLegCurrent(leg, key, market, slot) {
  if (leg.market !== key || leg.refreshSlot !== slot || leg.bankrupt !== 0) return false;
  if (market.lastOracleSlot === slot && leg.postOracle !== 1) return false;
  if (leg.side !== SIDE.long && leg.side !== SIDE.short) return false;
  const [k, openInterest, raw] = leg.side === SIDE.long ? [market.kLong, market.oiLong, market.rawLong] : [market.kShort, market.oiShort, market.rawShort];
  const [maintenance, initial] = marginsOf(leg, market, openInterest, raw);
  return leg.entryK === k && leg.lockedMm >= leg.mm && leg.mm === maintenance && leg.im === initial;
}

/** The code that refuses to value the pool in an active market now, null for none, undefined when an evidence account is missing. */
export function valuationClosed({pool, market, portfolio, price, mintRef, now, slot}) {
  const open = portfolio.legs.filter(isOpen);
  if (market.state !== 'active' || !open.length) return null;
  if (!price || !mintRef) return undefined;
  if (!isEvidenceUsable({price, mintRef, now, slot})) return 1433;
  if (!open.every(leg => isLegCurrent(leg, pool.market, market, slot))) return 1417;
  return market.mark === price.price ? null : 1418;
}
