-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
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

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator

/-! ### Constants of the program -/

/-- The pool's capacity is this fraction of the money it can lose: notional = money / `INVENTORY_DEN`. -/
abbrev INVENTORY_DEN : UInt64 := 15

/-! ### Working values of the settings

The program takes these as arguments of `Init` and does not read the four numbers below. They will be calibrated. -/

/-- Half-spread, in basis points of the mark. -/
abbrev HALF_SPREAD_BPS : UInt64 := 20
/-- How much the distance from the mark grows from a flat pool to a pool at its capacity. -/
abbrev SKEW_BPS : UInt64 := 3
/-- The same growth per further capacity above the capacity. -/
abbrev ABOVE_CAPACITY_SLOPE_BPS : UInt64 := 200
/-- The largest position the pool is ever quoted into, in capacities at the time of `Init`. -/
abbrev MAX_OI_CAPACITIES : UInt64 := 2

/-- What `Init` accepts. The slope above the capacity is at least the one below it, and not 0. -/
def settingsFit (halfSpread skew slope maxOi : UInt64) : Bool :=
  halfSpread <= BPS_DEN && skew <= slope && 1 <= slope && slope <= BPS_DEN && maxOi <= MAX_OI

/-! ### The rule -/

/-- The pool: its booked money and the settings written by `Init`. -/
structure Pool where
  (money depth halfSpread skew slope maxOi : UInt64)

/-- One row of Core's request. -/
structure Ask where
  (takerBuys oldPrice makerSide qty mark bandBps makerContracts : UInt64)

structure Answer where
  (price qty : UInt64)

/-- Contracts whose notional at `mark` is a fifteenth of the pool's money or of the depth risk, whichever is less. At
most `MAX_OI`. -/
@[inline] def capacity (money depth mark : UInt64) : Scalar UInt64 :=
  let funds := Math.select64 (money <= depth) money depth
  let per := INVENTORY_DEN * mark
  Scalar.ite (MAX_OI / POS_SCALE <= funds / per) (Scalar.pure MAX_OI) (Scalar.mulDiv funds POS_SCALE per)

/-- The most that a price may differ from the mark: Core's band, and no price outside `1 .. MAX_PRICE`. -/
@[inline] def ceilingTicks (mark bandBps takerBuys : UInt64) : Scalar UInt64 := do
  let inBand ← Scalar.mulDiv mark bandBps BPS_DEN
  let room := Math.select64 (takerBuys != 0) (MAX_PRICE - mark) (mark - 1)
  return Math.select64 (inBand <= room) inBand room

/-- `mark * bps / BPS_DEN`, rounded up. -/
@[inline] def ticksUp (mark bps : UInt64) : Scalar UInt64 := do
  let low ← Scalar.mulDiv mark bps BPS_DEN
  return low + Math.select64 (low * BPS_DEN == mark * bps) 0 1

/-- The position at which the price line reaches `ceiling`. With capacity 0 it is 0. -/
@[inline] def reach (cap halfSpread skew slope ceiling : UInt64) : Scalar UInt64 :=
  Scalar.ite (ceiling <= halfSpread) (Scalar.pure 0)
    (Scalar.ite (ceiling <= halfSpread + skew) (Scalar.mulDiv cap (ceiling - halfSpread) skew)
      (do
        let above ← Scalar.mulDiv cap (ceiling - halfSpread - skew) slope
        return cap + above))

/-- The distance, in price ticks, of a fill that takes the pool from `held` to `held + size` contracts.

The distance at position `x` is `halfSpread + skew * x / cap` up to the capacity, grows by `slope` per further
capacity above it, and is `ceiling` from the position `reach` on. The fill pays the average over its contracts, so
what two fills pay together does not depend on where one is cut. All in `2 * cap` basis points until the last step;
`part / size` is the fraction that would be lost by dividing early. -/
@[inline] def curve (mark cap halfSpread skew slope ceiling held size : UInt64) : Scalar UInt64 := do
  let last ← reach cap halfSpread skew slope ceiling
  Scalar.ite (last <= held) (ticksUp mark ceiling)
    (do
      let stop := Math.select64 (held + size <= last) (held + size) last
      let lowFrom := Math.select64 (held <= cap) held cap
      let lowTo := Math.select64 (stop <= cap) stop cap
      let below := lowTo - lowFrom
      let above := (stop - held) - below
      -- how far each piece of the line stays under the ceiling, on average
      let gapBelow := 2 * cap * (ceiling - halfSpread) - skew * (lowFrom + lowTo)
      let gapAbove := 2 * cap * (ceiling - halfSpread - skew) - slope * ((held - lowFrom) + (stop - lowTo))
      let wholeBelow ← Scalar.mulDiv below gapBelow size
      let wholeAbove ← Scalar.mulDiv above gapAbove size
      let rest := (below * gapBelow - wholeBelow * size) + (above * gapAbove - wholeAbove * size)
      let part := rest % size
      let top := 2 * cap * ceiling - (wholeBelow + wholeAbove + rest / size)
      let den := 2 * cap * BPS_DEN
      -- the ticks are `(mark * top - mark * part / size) / den`, rounded up
      let less ← Scalar.mulDiv mark part size
      let ticks ← Scalar.mulDiv mark top den
      let left := mark * top - ticks * den
      Scalar.ite (less <= left) (Scalar.pure (ticks + Math.select64 (left == less) 0 1))
        (Scalar.pure (ticks - (less - left) / den)))

/-- A fill reduces the pool's position if the taker is on the side that the pool holds. -/
@[inline] def reduces (a : Ask) : Bool :=
  a.makerContracts != 0 &&
    ((a.makerSide == SIDE_LONG.toUInt64 && a.takerBuys != 0) ||
      (a.makerSide == SIDE_SHORT.toUInt64 && a.takerBuys == 0))

/-- **The rule.** `takerCloses` says that Core itself enforces that the fill only reduces the taker's position.

* A fill that reduces the pool: up to what the pool holds, the half-spread from the mark.
* Any other fill: up to the capacity, for a closing taker up to `maxOi`, on the price line.
* An old price: only fills that reduce the pool, at the mark.

No fill takes the pool through flat. -/
@[inline] def quote (p : Pool) (a : Ask) (takerCloses : Bool) : Scalar Answer := do
  Scalar.require (0 < a.mark && a.mark <= MAX_PRICE && a.bandBps <= BPS_DEN && 0 < a.qty) PErr.invalidParams
  let less := reduces a
  Scalar.require (less || a.oldPrice == 0) PErr.oracleStale
  let cap ← capacity p.money p.depth a.mark
  let openTo := Math.select64 (cap <= p.maxOi) cap p.maxOi
  let limit := Math.select64 takerCloses p.maxOi openTo
  let held := a.makerContracts
  let room := Math.select64 less held (Math.select64 (held <= limit) (limit - held) 0)
  Scalar.require (0 < room) PErr.oiLimitExceeded
  let size := Math.select64 (a.qty <= room) a.qty room
  let ticks ← ceilingTicks a.mark a.bandBps a.takerBuys
  let ceiling ← Scalar.mulDiv ticks BPS_DEN a.mark
  let flat := Math.select64 (p.halfSpread <= ceiling) p.halfSpread ceiling
  let distance ← Scalar.ite (a.oldPrice != 0) (Scalar.pure 0)
    (Scalar.ite less (ticksUp a.mark flat)
      (curve a.mark cap p.halfSpread p.skew p.slope ceiling held size))
  return ⟨Math.select64 (a.takerBuys != 0) (a.mark + distance) (a.mark - distance), size⟩

end PerpUpG0004.Matcher.Policy
