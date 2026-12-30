-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM
import PerpUpG0004.Price.Constants

/-!
# The arithmetic and the sampling rule

The decisions on whole words. The divisions are `mulDiv` (floor of the 128-bit product), made where these are used.
-/
set_option autoImplicit false

namespace PerpUpG0004.Price

abbrev BPS : UInt64 := 10000
/-- The range of a price that is published or followed. The lower end keeps a step of 1 basis point above zero. -/
abbrev MIN_PRICE : UInt64 := 10000
abbrev MAX_PRICE : UInt64 := 1000000000000
/-- The largest power of ten of a price: `10^19` still fits a word. -/
abbrev MAX_EXP : UInt64 := 19
abbrev RUN_MAX : UInt64 := 0xFFFFFFFF

/-- A choice between two words, not inlined: the certifier follows selects between words only. -/
@[noinline] def pick (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

/- Conditions joined without a branch: inlined, `&&`, `||`, `!` and `!=` become branches that pass a known `Bool` on,
which the certifier of a large function does not follow. -/

/-- `a or b` and `a and b` without a branch. -/
@[inline] def either (a b : Bool) : Bool := ((pick a 1 0 : UInt64) ||| pick b 1 0) > 0
@[inline] def both (a b : Bool) : Bool := ((pick a 1 0 : UInt64) &&& pick b 1 0) > 0

/-- `b` wherever `a`, without a branch. -/
@[inline] def implies (a b : Bool) : Bool := (pick a 1 0 : UInt64) <= pick b 1 0

/-- `10^k` for `k <= 19`. -/
@[noinline] def pow10 (k : UInt64) : UInt64 :=
  let p1 := pick (k &&& 1 != 0) 10 1
  let p2 := pick (k &&& 2 != 0) 100 1
  let p4 := pick (k &&& 4 != 0) 10000 1
  let p8 := pick (k &&& 8 != 0) 100000000 1
  let p16 := pick (k &&& 16 != 0) 10000000000000000 1
  p1 * p2 * p4 * p8 * p16

/-- The unit byte as `unit + 128`, so that -9 to 18 compare as unsigned words. -/
@[inline] def biased (unit : UInt8) : UInt64 := (unit ^^^ 0x80).toUInt64
abbrev UNIT_LOWEST : UInt64 := 119 -- -9
abbrev UNIT_HIGHEST : UInt64 := 146 -- 18

@[inline] def unitFits (ub : UInt64) : Bool := UNIT_LOWEST <= ub && ub <= UNIT_HIGHEST

@[inline] def priceFits (p : UInt64) : Bool := MIN_PRICE <= p && p <= MAX_PRICE

@[inline] def distance (a b : UInt64) : UInt64 := if a >= b then a - b else b - a

/-- Of the pending value and the look, the one closer to `M`; `M` if they lie on opposite sides of it. Values at the
    same distance on one side are the same value. -/
@[noinline] def closer (pending look mark : UInt64) : UInt64 :=
  if (pending > mark && look < mark) || (pending < mark && look > mark) then mark
  else if distance look mark < distance pending mark then look
  else pending

/-- The pending value after another look within the interval: the one nearer to `M`, and of two at the same distance
    the lower one. It does not depend on the order of the looks. -/
@[noinline] def nearest (pending look mark : UInt64) : UInt64 :=
  if distance look mark < distance pending mark || (distance look mark == distance pending mark && look < pending)
  then look else pending

/-- `v` held within `step` of `mark`. `step <= mark`, and `mark + step` fits a word. -/
@[noinline] def clamp (v mark step : UInt64) : UInt64 :=
  if v < mark - step then mark - step else if v > mark + step then mark + step else v

/-- What of a vault's amount is the pool's: less the three sums that it holds for others. 0 if they are the whole amount
or more. -/
@[noinline] def netOf (amount a b c : UInt64) : UInt64 :=
  if a <= amount && b <= amount - a && c <= amount - a - b then amount - a - b - c else 0

/-- The confidence: the gap between the look and `M`, at least `low` and at most `high`; `high` wins. -/
@[noinline] def confidence (gap low high : UInt64) : UInt64 :=
  let a := if gap < low then low else gap
  if a > high then high else a

/-- The word of a look: its slot, and how far it was from `M` in basis points of `M`, rounded up and at most 65,535.
    Not capped by the sampling rule. `M` is at least `MIN_PRICE` and both are at most `MAX_PRICE`. -/
@[noinline] def lookWord (spot mark slot : UInt64) : UInt64 :=
  let bps := (distance spot mark * BPS + (mark - 1)) / mark
  (slot <<< 16) ||| (if bps > 0xFFFF then 0xFFFF else bps)

/-! The decisions of a look are words, 1 or 0: a `Bool` that several writes depend on does not compile. -/

/-- The run ended: more than `gapSlots` since the pending look. -/
@[noinline] def lapsed (slot pendingSlot gapSlots : UInt64) : UInt64 := if slot - pendingSlot > gapSlots then 1 else 0

/-- The pending look has rested: `restSlots` slots and `restSeconds` seconds of the cluster's clock. -/
@[noinline] def rested (slot time pendingSlot pendingTime restSlots restSeconds : UInt64) : UInt64 :=
  if slot - pendingSlot >= restSlots && time >= pendingTime && time - pendingTime >= restSeconds then 1 else 0

/-- `run` after a sample: 0 again for a cut before the account is seeded. -/
@[noinline] def nextRun (run seeded moved v : UInt64) : UInt64 :=
  if seeded == 0 && moved != v then 0 else if run >= RUN_MAX then RUN_MAX else run + 1

/-- Seeded already, or by this sample: `nInit` in a row without a cut. -/
@[noinline] def nowSeeded (seeded sample run nInit : UInt64) : UInt64 :=
  if seeded != 0 then 1 else if sample != 0 && run >= nInit then 1 else 0

@[noinline] def publishes (sample seeded run nMin : UInt64) : UInt64 :=
  if sample != 0 && seeded != 0 && run >= nMin then 1 else 0

/-! "Settled": a flag for consumers that let positions grow. Nothing in this program depends on it. -/

/-- The record loses the flag: the run ended, too long without a sample, or the gap above `limit`. -/
@[noinline] def unsettles (stale elapsed gap limit : UInt64) : UInt64 :=
  if stale != 0 || elapsed > SETTLE_SILENCE_SLOTS || gap > limit then 1 else 0

/-- Spaced samples in a row without losing the flag. -/
@[noinline] def nextCalm (unsettle sample calm : UInt64) : UInt64 :=
  if unsettle != 0 then 0 else if sample != 0 && calm < RUN_MAX then calm + 1 else calm

/-- The flag returns with the `SETTLE_SAMPLES`-th such sample of a seeded account. -/
@[noinline] def nextSettled (unsettle sample seeded calm settled : UInt64) : UInt64 :=
  if unsettle != 0 then 0
  else if sample != 0 && seeded != 0 && calm >= SETTLE_SAMPLES then 1
  else settled

/-- The slots that the samples of the run cover: 0 again whenever the run is. -/
@[noinline] def nextSpan (run span elapsed sample : UInt64) : UInt64 :=
  if run == 0 then 0 else if sample != 0 then span + elapsed else span

end PerpUpG0004.Price
