-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceSamples

/-!
# The confidence and the gap

Two distances from `M`, with two formulas: the published confidence compares this look with the new `M` and is held
between two shares of `M`; the gap compares the sample's value with the new `M` and is held by nothing.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

namespace PerpUpG0004.PriceGap
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceCap PerpUpG0004.PriceHistory
open PerpUpG0004.PriceLooks PerpUpG0004.PriceSamples

theorem distance_is (a b : UInt64) :
    (distance a b).toNat = (a.toNat - b.toNat) + (b.toNat - a.toNat) := by
  unfold distance
  split
  · next h =>
    have := UInt64.le_iff_toNat_le.mp h
    rw [UInt64.toNat_sub_of_le _ _ h]
    omega
  · next h =>
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

theorem confidence_nat (gap low high : UInt64) :
    (confidence gap low high).toNat = min (max gap.toNat low.toNat) high.toNat := by
  unfold confidence
  by_cases k : gap < low
  · rw [ite_eq_left k]
    rw [UInt64.lt_iff_toNat_lt] at k
    dsimp only
    split
    · next h =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h
      omega
    · next h =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h
      omega
  · rw [ite_eq_right k]
    rw [UInt64.lt_iff_toNat_lt] at k
    dsimp only
    split
    · next h =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h
      omega
    · next h =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h
      omega

variable {op : UInt8} {n : Nat} {d : Attempt entry op (n + 1)} {x : Looked} {r : Price.Step} {most low high : UInt64}

/-- **The confidence of a publication**, the one that `publication` names: the distance between this look and the new `M`,
raised to `confFloorBps` and then lowered to `confCapBps` ten-thousandths of the new `M`, both rounded down. -/
theorem confidence_is (h : LookCall d x r most low high) :
    let m := (after d).mark.toNat
    (confidence (distance x.spot (after d).mark) low high).toNat =
      min (max ((x.spot.toNat - m) + (m - x.spot.toNat)) (m * (third16 (before d).counts).toNat / 10000))
        (m * (top16 (before d).counts).toNat / 10000) := by
  have looks := h.looks
  dsimp only
  rw [confidence_nat, distance_is]
  rw [h.state_after]
  rw [share looks.low_is, share looks.high_is]

/-- **The gap**, in units of the price and not capped. After a silence: the distance between this look and `M`. With a
sample: the distance between the sample's value and the new `M`, which is zero unless the cap cut the movement. With any
other look it stays. -/
theorem gap_is (h : LookCall d x r most low high) :
    (Silence (before d) d.c.slot → (after d).gap.toNat =
      (x.spot.toNat - (before d).mark.toNat) + ((before d).mark.toNat - x.spot.toNat)) ∧
    (Rested (before d) d.c.slot d.c.unixTimestamp → (after d).gap.toNat =
      ((valueOf (before d) x.spot).toNat - (after d).mark.toNat) +
        ((after d).mark.toNat - (valueOf (before d) x.spot).toNat)) ∧
    (¬ Silence (before d) d.c.slot → ¬ Rested (before d) d.c.slot d.c.unixTimestamp →
      (after d).gap = (before d).gap) := by
  have looks := h.looks
  have stale := stale_iff h.sound.past
  have sample := sample_iff (time := d.c.unixTimestamp) h.sound.past
  rw [h.state_after]
  refine ⟨fun silence => ?_, fun rest => ?_, fun talk busy => ?_⟩
  · rw [← distance_is]
    refine congrArg UInt64.toNat (looks.gap.trans ?_)
    rw [show (staleAt (before d) d.c.slot != 0) = true from bne_iff_ne.mpr (stale.mpr silence)]
    rfl
  · rw [← distance_is]
    refine congrArg UInt64.toNat (looks.gap.trans ?_)
    have goes : staleAt (before d) d.c.slot = 0 := Decidable.byContradiction fun yes => by
      have ended := stale.mp yes
      unfold Silence at ended
      have := rest.1
      omega
    rw [goes, show (sampleAt (before d) d.c.slot d.c.unixTimestamp != 0) = true from bne_iff_ne.mpr (sample.mpr rest)]
    rfl
  · have goes : staleAt (before d) d.c.slot = 0 := Decidable.byContradiction fun yes => talk (stale.mp yes)
    have none : sampleAt (before d) d.c.slot d.c.unixTimestamp = 0 :=
      Decidable.byContradiction fun yes => busy (sample.mp yes)
    exact looks.gap.trans (by rw [goes, none]; rfl)

/-- The gap is zero after a sample that the cap did not cut. -/
theorem gap_zero (h : LookCall d x r most low high) (rest : Rested (before d) d.c.slot d.c.unixTimestamp)
    (whole : (after d).mark = valueOf (before d) x.spot) : (after d).gap = 0 := by
  have is := (gap_is h).2.1 rest
  rw [whole] at is
  apply UInt64.toNat_inj.mp
  rw [is, UInt64.toNat_zero]
  omega

end PerpUpG0004.PriceGap
