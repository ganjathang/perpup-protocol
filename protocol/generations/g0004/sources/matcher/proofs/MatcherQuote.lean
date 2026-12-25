-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherCurve

/-!
# The rule as a whole

`quote_cases` says what `Policy.quote` answers for every pool that `Init` accepts and every row with a mark, a band
and a quantity: one of three refusals, or a price and a quantity. No number that Core can send overflows.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy

/-! ### The numbers of a row -/

/-- What the rule needs of a row. Core sends nothing else. -/
structure Valid (a : Ask) : Prop where
  mark0 : 0 < a.mark.toNat
  mark : a.mark.toNat ≤ 1000000000000
  band : a.bandBps.toNat ≤ 10000
  qty : 0 < a.qty.toNat

/-- The fill reduces what the pool holds: it holds contracts, and the taker is on that side. -/
def Reduces (a : Ask) : Prop :=
  a.makerContracts.toNat ≠ 0 ∧
    ((a.makerSide = 1 ∧ a.takerBuys ≠ 0) ∨ (a.makerSide = 2 ∧ a.takerBuys = 0))

instance (a : Ask) : Decidable (Reduces a) := inferInstanceAs (Decidable (_ ∧ _))

def capN (p : Pool) (a : Ask) : Nat :=
  min (min p.money.toNat p.depth.toNat * 1000000 / (15 * a.mark.toNat)) 10000000000000

/-- How far a fill that does not reduce may take the pool. -/
def limitN (p : Pool) (a : Ask) (closes : Bool) : Nat :=
  if closes then min (2 * capN p a) p.maxOi.toNat else min (capN p a) p.maxOi.toNat

def roomN (p : Pool) (a : Ask) (closes : Bool) : Nat :=
  if Reduces a then a.makerContracts.toNat else limitN p a closes - a.makerContracts.toNat

def sizeN (p : Pool) (a : Ask) (closes : Bool) : Nat := min a.qty.toNat (roomN p a closes)

/-- A fill that opens: it adds to the pool, and Core does not hold the taker to reducing. -/
def Opens (a : Ask) (closes : Bool) : Prop := ¬ Reduces a ∧ closes = false

instance (a : Ask) (closes : Bool) : Decidable (Opens a closes) := inferInstanceAs (Decidable (_ ∧ _))

/-- The most that the mark can be moved against the taker and stay a price. -/
def priceRoomN (a : Ask) : Nat :=
  if a.takerBuys ≠ 0 then 1000000000000 - a.mark.toNat else a.mark.toNat - 1

/-- The most that the price may differ from the mark, in ticks: Core's band, and for a fill that does not open, no
price outside `1 .. MAX_PRICE`. -/
def ticksN (a : Ask) (closes : Bool) : Nat :=
  if Opens a closes then a.mark.toNat * a.bandBps.toNat / 10000
  else min (a.mark.toNat * a.bandBps.toNat / 10000) (priceRoomN a)

/-- The same in whole basis points of the mark. -/
def ceilingN (a : Ask) (closes : Bool) : Nat := ticksN a closes * 10000 / a.mark.toNat

/-- The distance of the fill from the mark, in ticks. -/
def distanceN (p : Pool) (a : Ask) (closes : Bool) : Nat :=
  if a.oldPrice ≠ 0 then 0
  else if Reduces a then Spec.ceil (a.mark.toNat * min p.halfSpread.toNat (ceilingN a closes)) 10000
  else Spec.delta a.mark.toNat (capN p a) p.baseCapacity.toNat p.halfSpread.toNat p.skew.toNat p.slope.toNat (ceilingN a closes)
    a.makerContracts.toNat (sizeN p a closes)

/-- A fill that the rule refuses for its price: it opens, and the half-spread or the line's distance does not fit. -/
def CutOff (p : Pool) (a : Ask) (closes : Bool) : Prop :=
  Opens a closes ∧ (ceilingN a closes < p.halfSpread.toNat ∨ priceRoomN a < distanceN p a closes)

instance (p : Pool) (a : Ask) (closes : Bool) : Decidable (CutOff p a closes) := inferInstanceAs (Decidable (_ ∧ _))

theorem ticks_le_band (a : Ask) (closes : Bool) : ticksN a closes ≤ a.mark.toNat * a.bandBps.toNat / 10000 := by
  unfold ticksN
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- A fill that does not open is never quoted outside `1 .. MAX_PRICE`. -/
theorem ticks_le_room (a : Ask) (closes : Bool) (no : ¬ Opens a closes) : ticksN a closes ≤ priceRoomN a := by
  unfold ticksN
  rw [ite_eq_right no]
  exact Nat.min_le_right _ _

theorem ceiling_le (a : Ask) (closes : Bool) (v : Valid a) :
    ceilingN a closes ≤ 10000 ∧ Spec.ceil (a.mark.toNat * ceilingN a closes) 10000 ≤ ticksN a closes := by
  have m0 := v.mark0
  have inBand : ticksN a closes ≤ a.mark.toNat := by
    refine Nat.le_trans (ticks_le_band a closes) ?_
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ v.band)
  refine ⟨?_, ?_⟩
  · unfold ceilingN
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm a.mark.toNat, Nat.mul_comm 10000]; exact Nat.mul_le_mul_right _ inBand)
  · rw [Spec.ceil_le_iff (by decide)]
    unfold ceilingN
    exact Nat.mul_div_le _ _

theorem distance_le (p : Pool) (a : Ask) (closes : Bool) (v : Valid a) (room : 0 < roomN p a closes) :
    distanceN p a closes ≤ ticksN a closes := by
  have ⟨_, ticks⟩ := ceiling_le a closes v
  unfold distanceN
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_trans (Spec.ceil_mono (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))) ticks
  · have q : 0 < sizeN p a closes := by
      unfold sizeN
      have := v.qty
      omega
    exact Nat.le_trans (Spec.delta_bounds _ _ _ _ _ _ _ _ _ q).2 ticks

/-- What is quoted is a price: the distance fits below `MAX_PRICE` and above 0. -/
theorem distance_room (p : Pool) (a : Ask) (closes : Bool) (v : Valid a) (room : 0 < roomN p a closes)
    (fits : ¬ CutOff p a closes) : distanceN p a closes ≤ priceRoomN a := by
  by_cases o : Opens a closes
  · exact Nat.le_of_not_lt fun far => fits ⟨o, .inr far⟩
  · exact Nat.le_trans (distance_le p a closes v room) (ticks_le_room a closes o)

/-! ### The steps -/

theorem require_ok {α : Type} {b : Bool} {e : UInt64} {f : Unit → Scalar α} (h : b = true) :
    (Scalar.require b e >>= f).eval = (f ()).eval := by
  subst h; rfl

theorem require_err {α : Type} {b : Bool} {e : UInt64} {f : Unit → Scalar α} (h : b = false) :
    (Scalar.require b e >>= f).eval = .error e := by
  subst h; rfl

theorem capacity_ok (p : Pool) (a : Ask) (v : Valid a) :
    ∃ cap, (capacity p.money p.depth a.mark).eval = .ok cap ∧ cap.toNat = capN p a := by
  have m := v.mark
  have m0 := v.mark0
  have fifteen : (INVENTORY_DEN : UInt64).toNat = 15 := by decide
  have maxOi : (MAX_OI / POS_SCALE : UInt64).toNat = 10000000 := by decide
  have scale : (POS_SCALE : UInt64).toNat = 1000000 := by decide
  have top : (MAX_OI : UInt64).toNat = 10000000000000 := by decide
  have per : (INVENTORY_DEN * a.mark).toNat = 15 * a.mark.toNat := by
    rw [mul_nat (by rw [fifteen]; omega), fifteen]
  generalize fundsDef : Math.select64 (p.money ≤ p.depth) p.money p.depth = funds
  have fundsVal : funds.toNat = min p.money.toNat p.depth.toNat := by
    rw [← fundsDef, Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  have quot : (funds / (INVENTORY_DEN * a.mark)).toNat = funds.toNat / (15 * a.mark.toNat) := by
    rw [UInt64.toNat_div, per]
  -- `funds * 10^6 / per` reaches `MAX_OI` exactly when `funds / per` reaches `MAX_OI / 10^6`
  have large : funds.toNat * 1000000 / (15 * a.mark.toNat) = funds.toNat / (15 * a.mark.toNat) * 1000000
      + funds.toNat % (15 * a.mark.toNat) * 1000000 / (15 * a.mark.toNat) := by
    have d0 : 0 < 15 * a.mark.toNat := by omega
    have split : funds.toNat * 1000000 = funds.toNat % (15 * a.mark.toNat) * 1000000
        + (15 * a.mark.toNat) * (funds.toNat / (15 * a.mark.toNat) * 1000000) := by
      have h := Nat.div_add_mod funds.toNat (15 * a.mark.toNat)
      generalize funds.toNat / (15 * a.mark.toNat) = q at h ⊢
      generalize funds.toNat % (15 * a.mark.toNat) = r at h ⊢
      rw [← h]
      grind
    rw [split, Nat.add_mul_div_left _ _ d0]
    exact Nat.add_comm _ _
  have low : funds.toNat % (15 * a.mark.toNat) * 1000000 / (15 * a.mark.toNat) < 1000000 := by
    have d0 : 0 < 15 * a.mark.toNat := by omega
    refine Nat.div_lt_of_lt_mul ?_
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ d0) (by decide)
  unfold capacity
  dsimp only
  rw [fundsDef, Scalar.eval_ite]
  unfold capN
  rw [← fundsVal]
  by_cases big : 10000000 ≤ funds.toNat / (15 * a.mark.toNat)
  · rw [ite_eq_left (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [maxOi, quot]; exact big)))]
    exact ⟨_, rfl, by
      have := Nat.mul_le_mul_right 1000000 big
      rw [top, large]
      exact (Nat.min_eq_right (Nat.le_trans this (Nat.le_add_right _ _))).symm⟩
  · rw [ite_eq_right (fun h => big (by
      have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
      rw [maxOi, quot] at this
      exact this))]
    have fits : funds.toNat * (POS_SCALE : UInt64).toNat / (INVENTORY_DEN * a.mark).toNat < 2 ^ 64 := by
      have : funds.toNat / (15 * a.mark.toNat) < 10000000 := by omega
      rw [scale, per, large]; omega
    obtain ⟨q, run, val⟩ := mulDiv_ok funds POS_SCALE (INVENTORY_DEN * a.mark) (by rw [per]; omega) fits
    rw [scale, per] at val
    refine ⟨q, run, ?_⟩
    rw [val, large]; omega

theorem priceRoom_val (a : Ask) (v : Valid a) : (priceRoom a.mark a.takerBuys).toNat = priceRoomN a := by
  have m := v.mark
  have m0 := v.mark0
  have price : (MAX_PRICE : UInt64).toNat = 1000000000000 := by decide
  have one : (1 : UInt64).toNat = 1 := by decide
  unfold priceRoom priceRoomN
  rw [Math.select64_eq]
  by_cases buys : a.takerBuys = 0
  · rw [ite_eq_right (by simp [buys]), ite_eq_right (by simp [buys]), sub_nat (by rw [one]; omega), one]
  · rw [ite_eq_left (by simp [buys]), ite_eq_left buys, sub_nat (by rw [price]; omega), price]

theorem ticks_ok (a : Ask) (closes opens : Bool) (v : Valid a) (which : opens = true ↔ Opens a closes) :
    ∃ t, (ceilingTicks a.mark a.bandBps a.takerBuys opens).eval = .ok t ∧ t.toNat = ticksN a closes := by
  have m := v.mark
  have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
  have prod : a.mark.toNat * a.bandBps.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul m v.band
  obtain ⟨inBand, run, val⟩ := mulDiv_ok a.mark a.bandBps BPS_DEN (by rw [bps]; decide) (by rw [bps]; omega)
  rw [bps] at val
  unfold ceilingTicks
  rw [bind_ok run]
  refine ⟨_, rfl, ?_⟩
  rw [Math.select64_eq]
  unfold ticksN
  by_cases o : Opens a closes
  · rw [ite_eq_left (which.mpr o), ite_eq_left o, val]
  · rw [ite_eq_right (mt which.mp o), ite_eq_right o, Math.select64_eq, ← priceRoom_val a v, ← val]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega

theorem reduces_iff (a : Ask) : reduces a = true ↔ Reduces a := by
  have zero : a.makerContracts.toNat ≠ 0 ↔ a.makerContracts ≠ 0 :=
    not_congr ⟨fun h => UInt64.toNat_inj.mp (by simpa using h), fun h => by rw [h]; rfl⟩
  have long : SIDE_LONG.toUInt64 = 1 := by decide
  have short : SIDE_SHORT.toUInt64 = 2 := by decide
  unfold reduces Reduces
  rw [zero, long, short]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]

/-! ### What the rule answers -/

theorem opens_iff (a : Ask) (closes : Bool) : (!reduces a && !closes) = true ↔ Opens a closes := by
  unfold Opens
  rw [← reduces_iff]
  cases reduces a <;> cases closes <;> decide

theorem quote_cases (p : Pool) (a : Ask) (closes : Bool) (f : SettingsFit p) (v : Valid a) :
    (¬ Reduces a ∧ a.oldPrice ≠ 0 ∧ (quote p a closes).eval = .error PErr.oracleStale) ∨
    ((Reduces a ∨ a.oldPrice = 0) ∧ roomN p a closes = 0 ∧ (quote p a closes).eval = .error PErr.oiLimitExceeded) ∨
    ((Reduces a ∨ a.oldPrice = 0) ∧ 0 < roomN p a closes ∧ CutOff p a closes ∧
      (quote p a closes).eval = .error PErr.execPriceClamp) ∨
    ((Reduces a ∨ a.oldPrice = 0) ∧ 0 < roomN p a closes ∧ ¬ CutOff p a closes ∧ ∃ r, (quote p a closes).eval = .ok r ∧
      r.qty.toNat = sizeN p a closes ∧
      r.price.toNat = if a.takerBuys ≠ 0 then a.mark.toNat + distanceN p a closes
        else a.mark.toNat - distanceN p a closes) := by
  have m := v.mark
  have m0 := v.mark0
  have price : (MAX_PRICE : UInt64).toNat = 1000000000000 := by decide
  have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
  have zero : (0 : UInt64).toNat = 0 := by decide
  have valid : (decide (0 < a.mark) && decide (a.mark ≤ MAX_PRICE) && decide (a.bandBps ≤ BPS_DEN)
      && decide (0 < a.qty)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, price, bps, zero]
    exact ⟨⟨⟨m0, m⟩, v.band⟩, v.qty⟩
  unfold quote
  rw [require_ok valid]
  dsimp only
  by_cases stale : ¬ Reduces a ∧ a.oldPrice ≠ 0
  · refine .inl ⟨stale.1, stale.2, require_err ?_⟩
    have : reduces a = false := Bool.eq_false_iff.mpr fun h => stale.1 ((reduces_iff a).mp h)
    simp [this, stale.2]
  have young : Reduces a ∨ a.oldPrice = 0 := by
    by_cases r : Reduces a
    · exact .inl r
    · exact .inr (Decidable.byContradiction fun old => stale ⟨r, old⟩)
  refine .inr ?_
  have allowed : (reduces a || a.oldPrice == 0) = true := by
    rcases young with r | old
    · simp [(reduces_iff a).mpr r]
    · simp [old]
  rw [require_ok allowed]
  obtain ⟨cap, runCap, valCap⟩ := capacity_ok p a v
  rw [bind_ok runCap]
  -- the numbers of the program
  have capLe : cap.toNat ≤ 10000000000000 := by rw [valCap]; unfold capN; omega
  generalize openDef : Math.select64 (cap ≤ p.maxOi) cap p.maxOi = openTo
  have openVal : openTo.toNat = min cap.toNat p.maxOi.toNat := by
    rw [← openDef, Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  generalize moreDef : Math.select64 (openTo ≤ p.maxOi - openTo) openTo (p.maxOi - openTo) = more
  have maxOiLe := f.maxOi
  have inside : openTo.toNat ≤ p.maxOi.toNat := by rw [openVal]; omega
  have left : (p.maxOi - openTo).toNat = p.maxOi.toNat - openTo.toNat := sub_nat inside
  have moreVal : more.toNat = min openTo.toNat (p.maxOi.toNat - openTo.toNat) := by
    rw [← moreDef, Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, left]
    split
    · omega
    · rw [left]; omega
  have sum : (openTo + more).toNat = openTo.toNat + more.toNat := add_nat (by omega)
  generalize limitDef : Math.select64 closes (openTo + more) openTo = limit
  have limitVal : limit.toNat = limitN p a closes := by
    rw [← limitDef, Math.select64_eq]
    unfold limitN
    cases closes
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), openVal, valCap]
    · rw [ite_eq_left rfl, ite_eq_left rfl, sum, moreVal, openVal, valCap]
      omega
  have limitLe : limit.toNat ≤ 10000000000000 := by
    have := f.maxOi
    rw [limitVal]; unfold limitN; split <;> omega
  generalize roomDef : Math.select64 (reduces a) a.makerContracts
    (Math.select64 (a.makerContracts ≤ limit) (limit - a.makerContracts) 0) = room
  have roomVal : room.toNat = roomN p a closes := by
    rw [← roomDef]
    unfold roomN
    rw [← limitVal]
    by_cases r : Reduces a
    · rw [Math.select64_eq, ite_eq_left ((reduces_iff a).mpr r), ite_eq_left r]
    · rw [Math.select64_eq, ite_eq_right (mt (reduces_iff a).mp r), ite_eq_right r, Math.select64_eq]
      simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
      split
      · rw [sub_nat (by omega)]
      · rw [zero]; omega
  by_cases empty : roomN p a closes = 0
  · refine .inl ⟨young, empty, require_err ?_⟩
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, zero, roomVal]
    omega
  have some : 0 < roomN p a closes := Nat.pos_of_ne_zero empty
  refine .inr ?_
  have roomPos : decide (0 < room) = true := by
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, zero, roomVal]
    exact some
  rw [require_ok roomPos]
  generalize sizeDef : Math.select64 (a.qty ≤ room) a.qty room = size
  have sizeVal : size.toNat = sizeN p a closes := by
    rw [← sizeDef, Math.select64_eq]
    unfold sizeN
    rw [← roomVal]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  obtain ⟨ticks, runTicks, valTicks⟩ := ticks_ok a closes (!reduces a && !closes) v (opens_iff a closes)
  have ⟨ceilingLe, _⟩ := ceiling_le a closes v
  have ticksLe : ticks.toNat ≤ a.mark.toNat := by
    rw [valTicks]
    refine Nat.le_trans (ticks_le_band a closes) ?_
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ v.band)
  have cfits : ticks.toNat * (BPS_DEN : UInt64).toNat / a.mark.toNat < 2 ^ 64 := by
    have : ticks.toNat * 10000 / a.mark.toNat ≤ 10000 :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm a.mark.toNat, Nat.mul_comm 10000]; exact Nat.mul_le_mul_right _ ticksLe)
    rw [bps]; omega
  obtain ⟨ceiling, runC, valC⟩ := mulDiv_ok ticks BPS_DEN a.mark m0 cfits
  have valCeiling : ceiling.toNat = ceilingN a closes := by rw [valC, bps, valTicks]; rfl
  rw [bind_ok runTicks, bind_ok runC]
  generalize flatDef : Math.select64 (p.halfSpread ≤ ceiling) p.halfSpread ceiling = flat
  have flatVal : flat.toNat = min p.halfSpread.toNat (ceilingN a closes) := by
    rw [← flatDef, Math.select64_eq, ← valCeiling]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> omega
  -- the distance from the mark
  have far : ∃ d, (Scalar.ite (a.oldPrice != 0) (Scalar.pure 0)
      (Scalar.ite (reduces a) (ticksUp a.mark flat)
        (curve a.mark cap p.baseCapacity p.halfSpread p.skew p.slope ceiling a.makerContracts size))).eval = .ok d ∧
        d.toNat = distanceN p a closes := by
    unfold distanceN
    rw [Scalar.eval_ite]
    by_cases old : a.oldPrice = 0
    · rw [ite_eq_right (by simp [old]), ite_eq_right (by simp [old]), Scalar.eval_ite]
      by_cases r : Reduces a
      · rw [ite_eq_left ((reduces_iff a).mpr r), ite_eq_left r]
        obtain ⟨t, run, val⟩ := ticksUp_ok a.mark flat m (by rw [flatVal]; omega)
        exact ⟨t, run, by rw [val, flatVal]⟩
      · rw [ite_eq_right (mt (reduces_iff a).mp r), ite_eq_right r]
        have q0 : 0 < size.toNat := by
          rw [sizeVal]; unfold sizeN; have := v.qty; omega
        have inside : a.makerContracts.toNat + size.toNat ≤ 10000000000000 := by
          have le : size.toNat ≤ roomN p a closes := by rw [sizeVal]; exact Nat.min_le_right _ _
          have e : roomN p a closes = limit.toNat - a.makerContracts.toNat := by
            unfold roomN; rw [ite_eq_right r, limitVal]
          omega
        have skewLe : p.skew.toNat ≤ 10000 := Nat.le_trans f.skew f.slope
        obtain ⟨d, run, val⟩ := curve_ok a.mark cap p.baseCapacity p.halfSpread p.skew p.slope ceiling a.makerContracts
          size m capLe f.base f.half skewLe f.slope (by rw [valCeiling]; exact ceilingLe) q0 inside
        exact ⟨d, run, by rw [val, valCap, valCeiling, sizeVal]⟩
    · rw [ite_eq_left (by simpa using old), ite_eq_left (show a.oldPrice ≠ 0 from old)]
      exact ⟨0, rfl, zero⟩
  obtain ⟨d, runD, valD⟩ := far
  rw [bind_ok runD]
  have gate : (!(!reduces a && !closes) || (decide (p.halfSpread ≤ ceiling)
      && decide (d ≤ priceRoom a.mark a.takerBuys))) = true ↔ ¬ CutOff p a closes := by
    have opens : (!reduces a && !closes) = false ↔ ¬ Opens a closes :=
      Bool.eq_false_iff.trans (not_congr (opens_iff a closes))
    rw [Bool.or_eq_true, Bool.not_eq_true', opens, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, valCeiling, valD, priceRoom_val a v]
    unfold CutOff
    by_cases o : Opens a closes
    · simp [o]
    · simp [o]
  by_cases cut : CutOff p a closes
  · exact .inl ⟨young, some, cut, require_err (Bool.eq_false_iff.mpr fun h => gate.mp h cut)⟩
  refine .inr ⟨young, some, cut, ?_⟩
  rw [require_ok (gate.mpr cut)]
  refine ⟨_, rfl, sizeVal, ?_⟩
  have roomSide : d.toNat ≤ if a.takerBuys ≠ 0 then 1000000000000 - a.mark.toNat else a.mark.toNat - 1 := by
    rw [valD]; exact distance_room p a closes v some cut
  show (Math.select64 (a.takerBuys != 0) (a.mark + d) (a.mark - d)).toNat = _
  rw [Math.select64_eq, ← valD]
  by_cases buys : a.takerBuys = 0
  · rw [ite_eq_right (by simp [buys]), ite_eq_right (by simp [buys])]
    rw [ite_eq_right (by simp [buys])] at roomSide
    rw [sub_nat (by omega)]
  · rw [ite_eq_left (by simp [buys]), ite_eq_left buys]
    rw [ite_eq_left buys] at roomSide
    rw [add_nat (by omega)]

end PerpUpG0004.Matcher.Proofs
