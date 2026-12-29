/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Decisions of the LP lifecycle that depend on market state and time. A code of 0 permits. Each rule stands in one function, so that a changed rule
  changes one function.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Wrapper.LpLayout

namespace PerpUpG0004.Wrapper

/-! ### Times are signed numbers, slots are not -/

@[inline] def isLater (time than : UInt64) : Bool :=
  (time ^^^ 0x8000000000000000) > (than ^^^ 0x8000000000000000)

/-! ### Usable evidence -/

/-- Age of a round by its time: neither too old nor too far ahead. Each difference is of the later and the
    earlier time, so it fits 64 bits. -/
@[inline] def timeUsable (publishTime now : UInt64) : Bool :=
  if isLater publishTime now then publishTime - now <= Policy.EVIDENCE_MAX_FUTURE_SECONDS
  else now - publishTime <= Policy.EVIDENCE_MAX_AGE_SECONDS

/-- Age of a round by its signed slot, which is never ahead. -/
@[inline] def slotUsable (signedSlot slot : UInt64) : Bool :=
  signedSlot <= slot && slot - signedSlot <= Policy.EVIDENCE_MAX_AGE_SLOTS

/-! ### Qualifying round -/

/-- The test of an execution. -/
@[inline] def priceQualifies (postedSlot publishTime requestSlot requestTime : UInt64) : Bool :=
  postedSlot > requestSlot && isLater publishTime requestTime

/-! ### Execution and cancellation -/

/-- Slots since a record was made. A record of a later slot is no old one. -/
@[inline] def ageOf (slot since : UInt64) : UInt64 := if slot < since then 0 else slot - since

@[inline] def quietSince (slot last : UInt64) : Bool := slot >= last && slot - last >= Policy.LP_OUTAGE_SLOTS

/-- Publication is interrupted: the price account published nothing for `LP_OUTAGE_SLOTS`. -/
@[inline] def outage (slot postedSlot : UInt64) : Bool := quietSince slot postedSlot

/-- Whether an execution prices the request. Otherwise, in a market that is not Active and from
    `LP_PRICE_WINDOW_SLOTS` on, it returns the asset unchanged. -/
@[inline] def executesPriced (active : Bool) (age : UInt64) : Bool := active && age < Policy.LP_PRICE_WINDOW_SLOTS

/-- A request with a qualifying round comes back only when nobody can execute it any more: in an
    outage or after the price window, and then to the owner alone. -/
@[inline] def cancelCode (active qualifies interrupted owner : Bool) (age : UInt64) : UInt64 :=
  if !active then (if owner then 0 else errOwnerOnly)
  else if qualifies then
    (if age >= Policy.LP_PRICE_WINDOW_SLOTS || (interrupted && age >= Policy.LP_OUTAGE_SLOTS) then (if owner then 0 else errOwnerOnly)
     else errRoundExists)
  else if age < Policy.LP_CANCEL_MIN_SLOTS then errTooEarly
  else if age < Policy.LP_RETURN_SLOTS then (if !owner then errOwnerOnly else 0)
  else 0

/-! ### Core freshness -/

@[inline] def olderThan (slot last limit : UInt64) : Bool := slot >= last && slot - last > limit

/-- Core's own condition for starting the wind-down of an Active market. -/
@[inline] def windDownOpen (slot lastOracleSlot maxStaleness : UInt64) : Bool := olderThan slot lastOracleSlot maxStaleness

end PerpUpG0004.Wrapper
