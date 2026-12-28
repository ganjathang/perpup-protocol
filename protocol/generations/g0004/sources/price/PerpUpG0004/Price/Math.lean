-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM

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

/-- `v` held within `step` of `mark`. `step <= mark`, and `mark + step` fits a word. -/
@[noinline] def clamp (v mark step : UInt64) : UInt64 :=
  if v < mark - step then mark - step else if v > mark + step then mark + step else v

/-- The confidence: the gap between the look and `M`, at least `low` and at most `high`; `high` wins. -/
@[noinline] def confidence (gap low high : UInt64) : UInt64 :=
  let a := if gap < low then low else gap
  if a > high then high else a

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

end PerpUpG0004.Price
