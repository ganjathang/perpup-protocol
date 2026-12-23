/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Decisions of the LP lifecycle that depend on market state and time (INTERFACE.md sections 11,
  11.2, 11.3 and 11.5). A code of 0 permits. Each rule stands in one function, so that a changed rule
  changes one function. Units are `byte XOR 128`, as in the FEED.
-/
import PerpUpG0003.Policy
import PerpUpG0003.Wrapper.LpLayout

namespace PerpUpG0003.Wrapper

/-! ### Times are signed numbers, slots are not -/

@[inline] def isLater (time than : UInt64) : Bool :=
  (time ^^^ 0x8000000000000000) > (than ^^^ 0x8000000000000000)

/-! ### Usable evidence (11) -/

/-- Age of a round by its time: neither too old nor too far ahead. Each difference is of the later and the
    earlier time, so it fits 64 bits. -/
@[inline] def timeUsable (publishTime now : UInt64) : Bool :=
  if isLater publishTime now then publishTime - now <= Policy.EVIDENCE_MAX_FUTURE_SECONDS
  else now - publishTime <= Policy.EVIDENCE_MAX_AGE_SECONDS

/-- Age of a round by its signed slot, which is never ahead. -/
@[inline] def slotUsable (signedSlot slot : UInt64) : Bool :=
  signedSlot <= slot && slot - signedSlot <= Policy.EVIDENCE_MAX_AGE_SLOTS

/-! ### Qualifying round (11.2) -/

/-- The test of an execution. -/
@[inline] def priceQualifies (postedSlot publishTime requestSlot requestTime : UInt64) : Bool :=
  postedSlot > requestSlot && isLater publishTime requestTime

@[inline] def shownLimit (d : UInt64) : UInt64 :=
  if d == 0 then 1000000000000 else if d == 1 then 100000000000 else if d == 2 then 10000000000
  else if d == 3 then 1000000000 else if d == 4 then 100000000 else if d == 5 then 10000000
  else if d == 6 then 1000000 else if d == 7 then 100000 else 10000

/-- `Publish` could show the reference in the pool's unit. A pool unit below the reference's gives a
    large difference and is refused with it. -/
@[inline] def showable (refPrice refUnit poolUnit : UInt64) : Bool :=
  poolUnit - refUnit <= 8 && refPrice <= shownLimit (poolUnit - refUnit)

/-- The second test of a cancellation: `priceQualifies` on the reference, which has history and can
    be shown. -/
@[inline] def referenceQualifies (hasHistory : UInt64) (newer shown : Bool) : Bool :=
  hasHistory == 1 && newer && shown

/-- The movement limit as readers see it (8.4). -/
@[inline] def limitArmed (armed armedAt now : UInt64) : Bool :=
  armed == 1 && !(isLater armedAt now) && now - armedAt < Policy.ARMED_SECONDS

/-! ### Execution and cancellation (11.2, 11.3) -/

/-- Slots since a record was made. A record of a later slot is no old one. -/
@[inline] def ageOf (slot since : UInt64) : UInt64 := if slot < since then 0 else slot - since

@[inline] def quietSince (slot last : UInt64) : Bool := slot >= last && slot - last >= Policy.LP_OUTAGE_SLOTS

/-- Publication is interrupted: for `LP_OUTAGE_SLOTS` the mint reference accepted or adopted no round
    and took none in as a candidate. The stored flag decides here and not `limitArmed`: between the
    lapse of one arming and the next round a reported move would otherwise look like an outage. -/
@[inline] def outage (hasHistory slot postedSlot armed candPostedSlot : UInt64) : Bool :=
  hasHistory == 1 && quietSince slot postedSlot && (armed == 0 || quietSince slot candPostedSlot)

/-- Whether an execution prices the request. Otherwise, in a market that is not Active and from
    `LP_EXPIRY_SLOTS` on, it returns the asset unchanged. -/
@[inline] def executesPriced (active : Bool) (age : UInt64) : Bool := active && age < Policy.LP_EXPIRY_SLOTS

/-- A request with a qualifying round comes back only when nobody can execute it any more: in an
    outage or after its expiry, and then to the owner alone. -/
@[inline] def cancelCode (active qualifies interrupted owner armed : Bool) (age : UInt64) : UInt64 :=
  if !active then (if owner then 0 else errOwnerOnly)
  else if qualifies then
    (if age >= Policy.LP_EXPIRY_SLOTS || (interrupted && age >= Policy.LP_OUTAGE_SLOTS) then (if owner then 0 else errOwnerOnly)
     else errRoundExists)
  else if age < Policy.LP_CANCEL_MIN_SLOTS then errTooEarly
  else if age < Policy.LP_RETURN_SLOTS then (if !owner then errOwnerOnly else if armed then errArmed else 0)
  else 0

/-! ### Core freshness (11, 11.5) -/

@[inline] def olderThan (slot last limit : UInt64) : Bool := slot >= last && slot - last > limit

/-- Core's own condition for starting the wind-down of an Active market. -/
@[inline] def windDownOpen (slot lastOracleSlot maxStaleness : UInt64) : Bool := olderThan slot lastOracleSlot maxStaleness

/-- Whether the state of the market permits `SettleLocked`; `status` as Core stores it. An Active
    market that anyone could wind down is refused like one in wind-down (1413); one whose last update
    is only older than `LP_SETTLE_MAX_AGE_SLOTS` needs a refresh (1471). The sweep of a resolved
    market (1412) is checked after the fee settlement. -/
@[inline] def settleCode (status slot lastOracleSlot maxStaleness : UInt64) : UInt64 :=
  if status == 2 then 0
  else if status != 0 || windDownOpen slot lastOracleSlot maxStaleness then errWindDown
  else if olderThan slot lastOracleSlot Policy.LP_SETTLE_MAX_AGE_SLOTS then errSettleStale
  else 0

end PerpUpG0003.Wrapper
