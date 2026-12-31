-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.DslArithU128Core
import LeanSVM.Verify.StepHandler
import Percolator.Layout

/-!
# The pool's quoting rule

The whole rule of the matcher is here: capacity, which fills are quoted, how large and at what price. The program
(`Program.lean`) only reads the numbers and writes the answer.

Positions and quantities are contracts at `POS_SCALE`, distances from the mark are basis points, money and prices are
millionths of the quote currency. Every price is rounded against the taker.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Policy

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArithU128 Percolator

/-! ### Constants of the program -/

/-- The pool's capacity is this fraction of the money it can lose: notional = money / `INVENTORY_DEN`. -/
abbrev INVENTORY_DEN : UInt64 := 15

/-! ### Working values of the settings

The program takes these as arguments of `Init` and does not read the three numbers below. They will be calibrated.
The other settings are set by whoever sets the pool up: `maxOi` is the market's ceiling per side, and the capacity at
the time of `Init` comes from the pool's money. -/

/-- Half-spread, in basis points of the mark. -/
abbrev HALF_SPREAD_BPS : UInt64 := 30
/-- How much the distance from the mark grows from a flat pool to a pool at its capacity. -/
abbrev SKEW_BPS : UInt64 := 3
/-- How much it grows per capacity at `Init` above the capacity (per the capacity, where that is larger). -/
abbrev ABOVE_CAPACITY_SLOPE_BPS : UInt64 := 800

/-- What `Init` accepts. The slope above the capacity is at least the one below it, and not 0; neither is the capacity
at `Init`. -/
def settingsFit (halfSpread skew slope maxOi baseCapacity : UInt64) : Bool :=
  halfSpread <= BPS_DEN && skew <= slope && 1 <= slope && slope <= BPS_DEN && maxOi <= MAX_OI && 1 <= baseCapacity &&
    baseCapacity <= MAX_OI

/-! ### The rule -/

/-- A fill that adds to the pool is quoted only at a mark that the Adapter recorded at most this long ago. The same
value as the release's age limit for a price, which `PerpUpG0004/Policy.lean` holds it to. -/
abbrev MARK_MAX_AGE_SECONDS : UInt64 := 60
/-- The same for a Pyth price, whose push accounts leave up to about two minutes between two publications. -/
abbrev PYTH_MARK_MAX_AGE_SECONDS : UInt64 := 120
/-- The least half-spread of a fill that adds on a Pyth price, in basis points: the price may be two minutes old. -/
abbrev PYTH_ADDING_HALF_SPREAD_BPS : UInt64 := 50
/-- After a silence of the price source, additions wait until it has this many spaced samples in a row, unless it is
"settled" again before. The same number as the price program's `SETTLE_SAMPLES`. -/
abbrev WARM_SAMPLES : UInt64 := 8

/-- The looks are kept in buckets of this many slots, as a shift of the slot: 32. -/
abbrev WINDOW_SHIFT : UInt64 := 5

/-- A fill that adds without a check of this slot and of the mark it is offered at. -/
abbrev errMarkNotChecked : UInt64 := 1701
/-- A fill that reduces the pool without a look of this slot, where the last recorded look is recent. -/
abbrev errLookNeeded : UInt64 := 1702
/-- For how many slots after a recorded look a fill that reduces the pool waits for a look of its own slot. -/
abbrev LOOK_WAIT_SLOTS : UInt64 := 150

/-- The half-spread of a fill that adds, in basis points: the base, what a Pyth price adds to it, and `away`, the
distance in price ticks from `mark` to the worst recorded price for the taker, rounded up. It is refused where that is
wider than Core's band. -/
@[inline] def additionSpread (halfSpread gapBps mark away : UInt64) : UInt64 :=
  halfSpread + gapBps + (away * BPS_DEN + (mark - 1)) / mark

/-- The pool: its booked money and the settings written by `Init`. -/
structure Pool where
  (money depth halfSpread skew slope maxOi baseCapacity : UInt64)

/-- One row of Core's request. -/
structure Ask where
  (takerBuys oldPrice makerSide qty mark bandBps makerContracts : UInt64)
  /- 1 if `CheckMark` accepted this mark in this slot, and the distance it recorded. -/
  (checked gapBps : UInt64)
  /- The price of the last recorded look; 1 if that look is of this slot; 1 if one is recorded and at most
  `LOOK_WAIT_SLOTS` old. -/
  (lookPrice lookNow lookRecent : UInt64)
  /- The follower `M` that the check recorded, 0 for none. -/
  (follower : UInt64)
  /- The highest and lowest look of this bucket and the one before, 0 for none. -/
  (high low : UInt64)

structure Answer where
  (price qty : UInt64)

/-- Contracts whose notional at `mark` is a fifteenth of the pool's money or of the depth risk, whichever is less. At
most `MAX_OI`. -/
@[inline] def capacity (money depth mark : UInt64) : Scalar UInt64 :=
  let funds := Math.select64 (money <= depth) money depth
  let per := INVENTORY_DEN * mark
  Scalar.ite (MAX_OI / POS_SCALE <= funds / per) (Scalar.pure MAX_OI) (Scalar.mulDiv funds POS_SCALE per)

/-- How far fills that add may take the pool, and up to where the price line rises gently. Both are positions in
contracts. -/
structure Reach where
  (limit knee : UInt64)

/-- **The limit and the knee, for every fill that adds**: `maxOi` and `min(cap, maxOi)`. The limit is the market's own
ceiling, so the pool takes over every position that the market can hold. The knee follows the money: more of it moves the
steep part of the price line further out. -/
@[inline] def reach (cap maxOi : UInt64) : Reach :=
  ⟨maxOi, Math.select64 (cap <= maxOi) cap maxOi⟩

/-- The most that the mark can be moved against the taker and stay a price in `1 .. MAX_PRICE`. -/
@[inline] def priceRoom (mark takerBuys : UInt64) : UInt64 :=
  Math.select64 (takerBuys != 0) (MAX_PRICE - mark) (mark - 1)

/-- The most that a price may differ from the mark: Core's band, and no price outside `1 .. MAX_PRICE`. For a fill that
`adds` to the pool, the band alone: the line is not cut at a price limit, the fill is refused where it does not fit. -/
@[inline] def ceilingTicks (mark bandBps takerBuys : UInt64) (adds : Bool) : Scalar UInt64 := do
  let inBand ← Scalar.mulDiv mark bandBps BPS_DEN
  let room := priceRoom mark takerBuys
  return Math.select64 adds inBand (Math.select64 (inBand <= room) inBand room)

/-- `mark * bps / BPS_DEN`, rounded up. -/
@[inline] def ticksUp (mark bps : UInt64) : Scalar UInt64 := do
  let low ← Scalar.mulDiv mark bps BPS_DEN
  return low + Math.select64 (low * BPS_DEN == mark * bps) 0 1

/-- A part of the area between the ceiling and the price line: `whole + part / den`. -/
structure Area where
  (whole part den : UInt64)

/-- The area under the ceiling of one straight piece of the line, from `y0` to `y1` contracts. At 0 the line is `gap`
below the ceiling, and it rises by `slope` per `width` contracts. Where it meets the ceiling inside the piece, the area
ends there, at a fraction of a contract. `a * b / den` covers all three cases, without a branch. -/
@[inline] def area (gap slope width y0 y1 : UInt64) : Scalar Area := do
  let full := width * gap
  let none_ : Bool := full <= slope * y0
  let meets : Bool := full <= slope * y1
  let left := full - slope * y0
  let height := 2 * full - slope * (y0 + y1)
  let a := Math.select64 none_ 0 (Math.select64 meets left (y1 - y0))
  let b := Math.select64 none_ 0 (Math.select64 meets left height)
  let den := Math.select64 none_ 1 (Math.select64 meets (2 * width * slope) (2 * width))
  let whole ← Scalar.mulDiv a b den
  return ⟨whole, a * b - whole * den, den⟩

/-- 1 if `a * b >= c * d`, else 0. The products are taken in 128 bits. -/
@[inline] def atLeast (a b c d : UInt64) : UInt64 :=
  let high := mulHi64 a b
  let other := mulHi64 c d
  Math.select64 (other < high) 1 (Math.select64 (high == other) (Math.select64 (c * d <= a * b) 1 0) 0)

/-- The distance, in price ticks, of a fill that takes the pool from `held` to `held + size` contracts.

The distance at position `x` is `halfSpread + skew * x / knee` up to the knee, then `halfSpread + skew` plus `slope`
per `max knee base` contracts, and nowhere more than `ceiling`. The fill pays the average over its contracts, rounded up
to a tick once. At one mark and knee, cutting a fill therefore saves less than a tick per contract; it can also
cost more, as each piece is rounded up. -/
@[inline] def curve (mark knee base halfSpread skew slope ceiling held size : UInt64) : Scalar UInt64 := do
  let width := Math.select64 (base <= knee) knee base
  let from_ := Math.select64 (held <= knee) held knee
  let to := Math.select64 (held + size <= knee) (held + size) knee
  -- what stays under the ceiling, up to the knee and above it
  let low ← area (Math.select64 (halfSpread <= ceiling) (ceiling - halfSpread) 0) skew knee from_ to
  let high ← area (Math.select64 (halfSpread + skew <= ceiling) (ceiling - halfSpread - skew) 0) slope width
    (held - from_) (held + size - to)
  -- `mark * area / size`, rounded down: the two fractions add up to at most one more
  let lowTicks ← Scalar.mulDiv mark low.part low.den
  let highTicks ← Scalar.mulDiv mark high.part high.den
  let lowRest := mark * low.part - lowTicks * low.den
  let highRest := mark * high.part - highTicks * high.den
  let carry := atLeast lowRest high.den (high.den - highRest) low.den
  let whole := low.whole + high.whole
  let each ← Scalar.mulDiv mark whole size
  let under := each + (mark * whole - each * size + lowTicks + highTicks + carry) / size
  -- the ticks are `(mark * ceiling - mark * area / size) / BPS_DEN`, rounded up
  return (mark * ceiling - under + (BPS_DEN - 1)) / BPS_DEN

/-- A fill reduces the pool's position if the taker is on the side that the pool holds. -/
@[inline] def reduces (a : Ask) : Bool :=
  a.makerContracts != 0 &&
    ((a.makerSide == SIDE_LONG.toUInt64 && a.takerBuys != 0) ||
      (a.makerSide == SIDE_SHORT.toUInt64 && a.takerBuys == 0))

/-- How far `look` lies from `mark` on the taker's side of it: above for a buy, below for a sale, 0 on the other side
and without a price. -/
@[inline] def against (mark look takerBuys : UInt64) : UInt64 :=
  Math.select64 (takerBuys != 0) (Math.select64 (mark < look) (look - mark) 0)
    (Math.select64 (look == 0) 0 (Math.select64 (look < mark) (mark - look) 0))

/-- A recorded price counts only if it is one, at most `MAX_PRICE`; else it is 0, which `against` does not count. -/
@[inline] def recorded (price : UInt64) : UInt64 := Math.select64 (price <= MAX_PRICE) price 0

/-- The higher of two recorded prices, 0 being none. -/
@[inline] def higher (a b : UInt64) : UInt64 := Math.select64 (a <= b) b a

/-- The lower of two recorded prices, 0 being none. -/
@[inline] def lower (a b : UInt64) : UInt64 :=
  Math.select64 (a == 0) b (Math.select64 (b == 0) a (Math.select64 (a <= b) a b))

/-- The highest and lowest look of the bucket of the last recorded look and of the bucket before it. -/
structure Window where
  (high low priorHigh priorLow : UInt64)

/-- The window after a look of `price` at `slot`, where the last recorded look was at `was` (0 for none). A look of the
same bucket widens it; one of the next bucket moves it on; any other starts it again. -/
@[inline] def keep (w : Window) (was slot price : UInt64) : Window :=
  let p := recorded price
  let same : Bool := was != 0 && was >>> WINDOW_SHIFT == slot >>> WINDOW_SHIFT
  let next : Bool := was != 0 && (was >>> WINDOW_SHIFT) + 1 == slot >>> WINDOW_SHIFT
  ⟨Math.select64 same (higher w.high p) p, Math.select64 same (lower w.low p) p,
    Math.select64 same w.priorHigh (Math.select64 next w.high 0),
    Math.select64 same w.priorLow (Math.select64 next w.low 0)⟩

/-- What of the window counts in `slot`, the last recorded look being of `was`: both buckets in the bucket of that look,
its own in the next, nothing later or without a look. Returns the highest and the lowest. -/
@[inline] def counted (w : Window) (was slot : UInt64) : UInt64 × UInt64 :=
  let now : Bool := was != 0 && was >>> WINDOW_SHIFT == slot >>> WINDOW_SHIFT
  let before : Bool := was != 0 && (was >>> WINDOW_SHIFT) + 1 == slot >>> WINDOW_SHIFT
  (Math.select64 now (higher w.high w.priorHigh) (Math.select64 before w.high 0),
    Math.select64 now (lower w.low w.priorLow) (Math.select64 before w.low 0))

/-- How far the worst for the taker of the mark, the follower and the look of this slot lies from the mark. -/
@[inline] def worst (mark follower look takerBuys now : UInt64) : UInt64 :=
  let followed := against mark (recorded follower) takerBuys
  let looked := Math.select64 (now != 0) (against mark (recorded look) takerBuys) 0
  Math.select64 (looked <= followed) followed looked

/-- The distance from the mark of a fill that reduces the pool: the half-spread `flat`, and with a look of this slot also
as far as that look lies on the taker's side, at most `ticks` in all. -/
@[inline] def reducing (mark flat ticks takerBuys look now : UInt64) : Scalar UInt64 := do
  let base ← ticksUp mark flat
  let away := Math.select64 (now != 0) (against mark look takerBuys) 0
  let sum := base + Math.select64 (away <= ticks) away ticks
  return Math.select64 (sum <= ticks) sum ticks

/-- **The rule**, for whoever asks.

* A fill that reduces the pool: up to what the pool holds, the half-spread from the mark, or the last price that fits.
  With a look of this slot it is the worse for the taker of the mark and that look, the half-spread added. Without one it
  is refused while the last recorded look is at most `LOOK_WAIT_SLOTS` old.
* Any other fill: on the price line, up to the limit of `reach`, and only where the line's full distance, at least the
  half-spread, is a price in `1 .. MAX_PRICE`.
* An old price: only fills that reduce the pool, at the mark.
* A fill that adds needs a `CheckMark` of this slot at this mark. It is priced from the worst for the taker of three
  recorded prices: the mark, the follower and the look of this slot. Its half-spread is wider by the distance from the
  mark to that price and by what a Pyth price adds. A fill that reduces asks for no check: the mark of its row need not be
  checked.
* A buy that adds also counts the highest look of the window, a sale the lowest. This widens the half-spread of the line
  up to the ceiling and never past it, where the whole band is a price; it causes no refusal.

No fill takes the pool through flat. -/
@[inline] def quote (p : Pool) (a : Ask) : Scalar Answer := do
  Scalar.require (0 < a.mark && a.mark <= MAX_PRICE && a.bandBps <= BPS_DEN && 0 < a.qty) PErr.invalidParams
  let less := reduces a
  Scalar.require (less || a.oldPrice == 0) PErr.oracleStale
  Scalar.require (less || a.checked != 0) errMarkNotChecked
  Scalar.require (!less || a.oldPrice != 0 || a.lookNow != 0 || a.lookRecent == 0) errLookNeeded
  let far := worst a.mark a.follower a.lookPrice a.takerBuys a.lookNow
  let wide := additionSpread p.halfSpread a.gapBps a.mark far
  let seen := against a.mark (recorded (Math.select64 (a.takerBuys != 0) a.high a.low)) a.takerBuys
  let wider := additionSpread p.halfSpread a.gapBps a.mark (Math.select64 (seen <= far) far seen)
  let cap ← capacity p.money p.depth a.mark
  let to := reach cap p.maxOi
  let held := a.makerContracts
  let room := Math.select64 less held (Math.select64 (held <= to.limit) (to.limit - held) 0)
  Scalar.require (0 < room) PErr.oiLimitExceeded
  let size := Math.select64 (a.qty <= room) a.qty room
  let ticks ← ceilingTicks a.mark a.bandBps a.takerBuys !less
  let ceiling ← Scalar.mulDiv ticks BPS_DEN a.mark
  let flat := Math.select64 (p.halfSpread <= ceiling) p.halfSpread ceiling
  -- the window counts only where no distance up to the band can leave the prices, so that it refuses nothing
  let line := Math.select64 (ticks <= priceRoom a.mark a.takerBuys)
    (Math.select64 (wider <= ceiling) wider ceiling) wide
  let distance ← Scalar.ite (a.oldPrice != 0) (Scalar.pure 0)
    (Scalar.ite less (reducing a.mark flat ticks a.takerBuys a.lookPrice a.lookNow)
      (curve a.mark to.knee p.baseCapacity line p.skew p.slope ceiling held size))
  Scalar.require (less || (wide <= ceiling && distance <= priceRoom a.mark a.takerBuys)) PErr.execPriceClamp
  return ⟨Math.select64 (a.takerBuys != 0) (a.mark + distance) (a.mark - distance), size⟩

end PerpUpG0004.Matcher.Policy
