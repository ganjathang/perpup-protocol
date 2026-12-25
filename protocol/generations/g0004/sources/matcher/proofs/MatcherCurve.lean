-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherSpec
import PerpUpG0004.Matcher.Policy

/-!
# The program's 64-bit steps compute the price line exactly

`Policy.curve` never overflows for any numbers that reach it, and its result is `Spec.delta`.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy

/-! ### 64-bit numbers as natural numbers -/

theorem add_nat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem sub_nat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem mul_nat {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

/-- A difference of two products that wrap is exact where the true difference fits. -/
theorem wrap_sub {a b c d : UInt64} (le : c.toNat * d.toNat ≤ a.toNat * b.toNat)
    (small : a.toNat * b.toNat - c.toNat * d.toNat < 2 ^ 64) :
    (a * b - c * d).toNat = a.toNat * b.toNat - c.toNat * d.toNat := by
  rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_mul]
  generalize a.toNat * b.toNat = x at le small ⊢
  generalize c.toNat * d.toNat = y at le small ⊢
  omega

/-! ### Scalar steps -/

theorem bind_ok {α β : Type} {v : Scalar α} {f : α → Scalar β} {a : α} (h : v.eval = .ok a) :
    (v >>= f).eval = (f a).eval := by
  rw [Scalar.eval_bind, h]; rfl

theorem mulDiv_ok (a b d : UInt64) (d0 : 0 < d.toNat) (fits : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ q, (Scalar.mulDiv a b d).eval = .ok q ∧ q.toNat = a.toNat * b.toNat / d.toNat := by
  have nz : d ≠ 0 := fun h => by subst h; simp at d0
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_, ?_⟩
  · show (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then _ else _) = _
    rw [ite_eq_left ⟨nz, fits⟩]
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]

theorem ceil_eq {N D n : Nat} (D0 : 0 < D) (le : N ≤ n * D) (near : n * D < N + D) : Spec.ceil N D = n := by
  refine Nat.le_antisymm ((Spec.ceil_le_iff D0).mpr le) ?_
  have := Spec.le_ceil_mul (a := N) D0
  refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := D) ?_)
  rw [Nat.succ_mul]
  omega

/-! ### The settings that `Init` accepts, as numbers -/

structure SettingsFit (p : Pool) : Prop where
  half : p.halfSpread.toNat ≤ 10000
  skew : p.skew.toNat ≤ p.slope.toNat
  slope0 : 1 ≤ p.slope.toNat
  slope : p.slope.toNat ≤ 10000
  maxOi : p.maxOi.toNat ≤ 10000000000000

theorem fits_of {p : Pool} (h : settingsFit p.halfSpread p.skew p.slope p.maxOi = true) : SettingsFit p := by
  simp only [settingsFit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  exact ⟨UInt64.le_iff_toNat_le.mp a, UInt64.le_iff_toNat_le.mp b, UInt64.le_iff_toNat_le.mp c,
    UInt64.le_iff_toNat_le.mp d, UInt64.le_iff_toNat_le.mp e⟩

/-! ### Its parts -/

theorem ceil_of_floor {x low : Nat} (h : low = x / 10000) :
    (low * 10000 = x → Spec.ceil x 10000 = low) ∧ (low * 10000 ≠ x → Spec.ceil x 10000 = low + 1) := by
  unfold Spec.ceil
  omega

theorem ticksUp_ok (mark bps : UInt64) (m : mark.toNat ≤ 1000000000000) (b : bps.toNat ≤ 10000) :
    ∃ t, (ticksUp mark bps).eval = .ok t ∧ t.toNat = Spec.ceil (mark.toNat * bps.toNat) 10000 := by
  have big : mark.toNat * bps.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul m b
  have den : (BPS_DEN : UInt64).toNat = 10000 := rfl
  have d0 : 0 < (BPS_DEN : UInt64).toNat := by rw [den]; decide
  have fits : mark.toNat * bps.toNat / (BPS_DEN : UInt64).toNat < 2 ^ 64 := by rw [den]; omega
  obtain ⟨low, run, val⟩ := mulDiv_ok mark bps BPS_DEN d0 fits
  rw [den] at val
  have lm : (low * BPS_DEN).toNat = low.toNat * 10000 := by
    rw [mul_nat (by rw [den]; omega), den]
  have pm : (mark * bps).toNat = mark.toNat * bps.toNat := mul_nat (by omega)
  unfold ticksUp
  rw [bind_ok run]
  refine ⟨_, rfl, ?_⟩
  rw [Math.select64_eq]
  have eq : (low * BPS_DEN == mark * bps) = true ↔ low.toNat * 10000 = mark.toNat * bps.toNat := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, lm, pm]
  have lowSmall : low.toNat ≤ 1000000000000 := by omega
  have nat := ceil_of_floor val
  cases same : (low * BPS_DEN == mark * bps)
  · have ne := mt eq.mpr (by rw [same]; decide : ¬(low * BPS_DEN == mark * bps) = true)
    have one : (1 : UInt64).toNat = 1 := by decide
    have v : (low + 1).toNat = low.toNat + 1 := by rw [add_nat (by rw [one]; omega), one]
    exact v.trans (nat.2 ne).symm
  · have zero : (0 : UInt64).toNat = 0 := by decide
    have v : (low + 0).toNat = low.toNat := by rw [add_nat (by rw [zero]; omega), zero, Nat.add_zero]
    exact v.trans (nat.1 (eq.mp same)).symm

theorem reach_ok (cap h k s β : UInt64) (C : cap.toNat ≤ 10000000000000) (H : h.toNat ≤ 10000)
    (K : k.toNat ≤ s.toNat) (S0 : 1 ≤ s.toNat) (S : s.toNat ≤ 10000) (B : β.toNat ≤ 10000) :
    ∃ r, (reach cap h k s β).eval = .ok r ∧ r.toNat = Spec.reach cap.toNat h.toNat k.toNat s.toNat β.toNat ∧
      r.toNat ≤ cap.toNat + cap.toNat * 10000 := by
  have hk : (h + k).toNat = h.toNat + k.toNat := add_nat (by omega)
  unfold reach Spec.reach
  rw [Scalar.eval_ite]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
  by_cases under : β.toNat ≤ h.toNat
  · rw [ite_eq_left under, ite_eq_left under]
    exact ⟨0, rfl, rfl, by simp⟩
  rw [ite_eq_right under, ite_eq_right under, Scalar.eval_ite]
  simp only [decide_eq_true_eq, hk]
  have d1 : (β - h).toNat = β.toNat - h.toNat := sub_nat (by omega)
  by_cases low : β.toNat ≤ h.toNat + k.toNat
  · rw [ite_eq_left low, ite_eq_left low]
    have k0 : 0 < k.toNat := by omega
    have le : cap.toNat * (β.toNat - h.toNat) / k.toNat ≤ cap.toNat :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm k.toNat]; exact Nat.mul_le_mul_left _ (by omega))
    obtain ⟨q, run, val⟩ := mulDiv_ok cap (β - h) k k0 (by rw [d1]; omega)
    rw [d1] at val
    exact ⟨q, run, val, by omega⟩
  · rw [ite_eq_right low, ite_eq_right low]
    have d2 : (β - h - k).toNat = β.toNat - h.toNat - k.toNat := by rw [sub_nat (by rw [d1]; omega), d1]
    have le : cap.toNat * (β.toNat - h.toNat - k.toNat) / s.toNat ≤ cap.toNat * 10000 :=
      Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (by omega))
    have cm : cap.toNat * 10000 ≤ 10000000000000 * 10000 := Nat.mul_le_mul_right _ C
    obtain ⟨q, run, val⟩ := mulDiv_ok cap (β - h - k) s (by omega) (by rw [d2]; omega)
    rw [d2] at val
    have sum : (cap + q).toNat = cap.toNat + q.toNat := add_nat (by omega)
    rw [bind_ok run]
    exact ⟨_, rfl, by rw [sum, val], by rw [sum]; omega⟩

/-- The last step: `(mark * top - mark * part / size) / den`, rounded up. -/
theorem round_up (mark top part size den : Nat) (part_lt : part < size) (den0 : 0 < den)
    (part_le : part ≤ top * size) :
    let less := mark * part / size
    let ticks := mark * top / den
    let left := mark * top - ticks * den
    Spec.ceil (mark * (top * size - part)) (size * den) =
      if less ≤ left then ticks + (if left = less then 0 else 1) else ticks - (less - left) / den := by
  intro less ticks left
  have size0 : 0 < size := by omega
  have D0 : 0 < size * den := Nat.mul_pos size0 den0
  have split : mark * top = ticks * den + left := by
    have := Nat.div_add_mod (mark * top) den
    have : ticks * den ≤ mark * top := Nat.div_mul_le_self _ _
    omega
  have left_lt : left < den := by
    have h1 := Nat.div_add_mod (mark * top) den
    have h2 := Nat.mod_lt (mark * top) den0
    have h3 : den * (mark * top / den) = ticks * den := Nat.mul_comm _ _
    omega
  obtain ⟨f, f_lt, part_eq⟩ : ∃ f, f < size ∧ mark * part = less * size + f := by
    refine ⟨mark * part % size, Nat.mod_lt _ size0, ?_⟩
    have := Nat.div_add_mod (mark * part) size
    rw [Nat.mul_comm] at this
    exact this.symm
  have N : mark * (top * size - part) = ticks * (size * den) + left * size - (less * size + f) := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, split, part_eq]
    congr 1
    grind
  have below : mark * part ≤ mark * top * size := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ part_le
  have room : less * size + f ≤ ticks * (size * den) + left * size := by
    rw [part_eq, split] at below
    have : (ticks * den + left) * size = ticks * (size * den) + left * size := by grind
    omega
  split
  · rename_i le
    split
    · rename_i eq
      rw [eq] at N
      rw [Nat.add_zero]
      exact ceil_eq D0 (by omega) (by
        have : size ≤ size * den := Nat.le_mul_of_pos_right _ den0
        omega)
    · rename_i ne
      have more : less * size + size ≤ left * size := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have most : left * size ≤ size * den := by
        rw [Nat.mul_comm size]
        exact Nat.mul_le_mul_right _ (by omega)
      exact ceil_eq D0 (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
  · rename_i gt
    have whole := Nat.div_add_mod (less - left) den
    have r_lt := Nat.mod_lt (less - left) den0
    generalize hj : (less - left) / den = j at whole ⊢
    generalize (less - left) % den = r at whole r_lt
    have gap : less * size = left * size + j * (size * den) + r * size := by
      have : less = left + den * j + r := by omega
      rw [this]
      grind
    have within : j * (size * den) ≤ ticks * (size * den) := by omega
    have rest : r * size + size ≤ size * den := by
      rw [← Nat.succ_mul, Nat.mul_comm size]
      exact Nat.mul_le_mul_right _ (by omega)
    exact ceil_eq D0 (by rw [Nat.sub_mul]; omega) (by rw [Nat.sub_mul]; omega)

/-! ### The whole fill -/

theorem curve_ok (mark cap h k s β held size : UInt64) (M : mark.toNat ≤ 1000000000000)
    (C : cap.toNat ≤ 10000000000000) (H : h.toNat ≤ 10000) (K : k.toNat ≤ s.toNat) (S0 : 1 ≤ s.toNat)
    (S : s.toNat ≤ 10000) (B : β.toNat ≤ 10000) (Q0 : 0 < size.toNat)
    (Q : held.toNat + size.toNat ≤ 10000000000000) :
    ∃ d, (curve mark cap h k s β held size).eval = .ok d ∧
      d.toNat = Spec.delta mark.toNat cap.toNat h.toNat k.toNat s.toNat β.toNat held.toNat size.toNat := by
  obtain ⟨last, runLast, valLast, _⟩ := reach_ok cap h k s β C H K S0 S B
  unfold curve
  rw [bind_ok runLast, Scalar.eval_ite]
  by_cases past : last.toNat ≤ held.toNat
  · rw [ite_eq_left (decide_eq_true (UInt64.le_iff_toNat_le.mpr past))]
    obtain ⟨t, run, val⟩ := ticksUp_ok mark β M B
    exact ⟨t, run, by rw [val, Spec.delta_past _ _ _ _ _ _ _ _ Q0 (by omega)]⟩
  rw [ite_eq_right (show ¬ decide (last ≤ held) = true from
    fun h => past (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)))]
  have before : held.toNat < Spec.reach cap.toNat h.toNat k.toNat s.toNat β.toNat := by omega
  have over : h.toNat < β.toNat := by
    refine Nat.lt_of_not_le fun under => ?_
    have : Spec.reach cap.toNat h.toNat k.toNat s.toNat β.toNat = 0 := by
      unfold Spec.reach; rw [ite_eq_left under]
    omega
  have c0 : 0 < cap.toNat := by
    refine Nat.pos_of_ne_zero fun none => ?_
    have : Spec.reach cap.toNat h.toNat k.toNat s.toNat β.toNat = 0 := by
      rw [none]; unfold Spec.reach; simp
    omega
  -- the numbers of the program, named as in `Spec.area_gaps`
  dsimp only
  have sum : (held + size).toNat = held.toNat + size.toNat := add_nat (by omega)
  generalize stopDef : Math.select64 (held + size ≤ last) (held + size) last = stop
  have stopVal : stop.toNat = min (held.toNat + size.toNat) (Spec.reach cap.toNat h.toNat k.toNat s.toNat β.toNat) := by
    rw [← stopDef, Math.select64_eq, ← valLast]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, sum]
    split <;> rw [Nat.min_def] <;> split <;> omega
  generalize fromDef : Math.select64 (held ≤ cap) held cap = lowFrom
  have fromVal : lowFrom.toNat = min held.toNat cap.toNat := by
    rw [← fromDef, Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> rw [Nat.min_def] <;> split <;> omega
  generalize toDef : Math.select64 (stop ≤ cap) stop cap = lowTo
  have toVal : lowTo.toNat = min stop.toNat cap.toNat := by
    rw [← toDef, Math.select64_eq]
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
    split <;> rw [Nat.min_def] <;> split <;> omega
  have order : held.toNat ≤ stop.toNat ∧ stop.toNat ≤ held.toNat + size.toNat ∧ lowFrom.toNat ≤ lowTo.toNat ∧
      lowFrom.toNat ≤ held.toNat ∧ lowTo.toNat ≤ stop.toNat ∧ held.toNat - lowFrom.toNat ≤ stop.toNat - lowTo.toNat ∧
      lowFrom.toNat ≤ cap.toNat ∧ lowTo.toNat ≤ cap.toNat := by
    rw [fromVal, toVal, stopVal]
    simp only [Nat.min_def]
    split <;> split <;> split <;> omega
  have gaps := Spec.area_gaps cap.toNat h.toNat k.toNat s.toNat β.toNat held.toNat size.toNat stop.toNat lowFrom.toNat
    lowTo.toNat before stopVal fromVal toVal
  generalize belowDef : lowTo - lowFrom = below
  have belowVal : below.toNat = lowTo.toNat - lowFrom.toNat := by rw [← belowDef, sub_nat (by omega)]
  generalize aboveDef : stop - held - below = above
  have aboveVal : above.toNat = stop.toNat - held.toNat - (lowTo.toNat - lowFrom.toNat) := by
    have e : (stop - held).toNat = stop.toNat - held.toNat := sub_nat (by omega)
    rw [← aboveDef, sub_nat (by rw [e]; omega), e, belowVal]
  have two : (2 : UInt64).toNat = 2 := by decide
  have c2 : (2 * cap).toNat = 2 * cap.toNat := by rw [mul_nat (by rw [two]; omega), two]
  have cm : cap.toNat * β.toNat ≤ 10000000000000 * 10000 := Nat.mul_le_mul C B
  have topProduct : ∀ x : UInt64, x.toNat ≤ β.toNat → (2 * cap * x).toNat = 2 * cap.toNat * x.toNat := by
    intro x le
    have : cap.toNat * x.toNat ≤ cap.toNat * β.toNat := Nat.mul_le_mul_left _ le
    rw [mul_nat (by rw [c2, Nat.mul_assoc]; omega), c2]
  have full : (2 * cap * β).toNat = 2 * cap.toNat * β.toNat := topProduct β (Nat.le_refl _)
  have gapH : (β - h).toNat = β.toNat - h.toNat := sub_nat (by omega)
  generalize gapBelowDef : 2 * cap * (β - h) - k * (lowFrom + lowTo) = gapBelow
  generalize gapAboveDef : 2 * cap * (β - h - k) - s * (held - lowFrom + (stop - lowTo)) = gapAbove
  -- the true products, whatever the gap of an empty piece wraps to
  have W1 : below.toNat * gapBelow.toNat = (lowTo.toNat - lowFrom.toNat) *
      (2 * cap.toNat * (β.toNat - h.toNat) - k.toNat * (lowFrom.toNat + lowTo.toNat)) := by
    by_cases zero : lowTo.toNat - lowFrom.toNat = 0
    · simp [belowVal, zero]
    rw [belowVal]
    congr 1
    have kc : k.toNat * lowTo.toNat ≤ cap.toNat * (β.toNat - h.toNat) := by
      obtain ⟨short, _⟩ := Spec.pieces cap.toNat h.toNat k.toNat s.toNat β.toNat (held.toNat + size.toNat) over
      rw [← stopVal, ← toVal] at short
      exact short
    have kf : k.toNat * lowFrom.toNat ≤ k.toNat * lowTo.toNat := Nat.mul_le_mul_left _ (by omega)
    have pair : (lowFrom + lowTo).toNat = lowFrom.toNat + lowTo.toNat := add_nat (by omega)
    have prod : k.toNat * (lowFrom.toNat + lowTo.toNat) ≤ 2 * cap.toNat * (β.toNat - h.toNat) := by
      rw [Nat.mul_add, Nat.two_mul cap.toNat, Nat.add_mul]
      omega
    have top : (2 * cap * (β - h)).toNat = 2 * cap.toNat * (β.toNat - h.toNat) := by
      rw [topProduct _ (by omega), gapH]
    have gm : cap.toNat * (β.toNat - h.toNat) ≤ cap.toNat * β.toNat := Nat.mul_le_mul_left _ (by omega)
    have km : (k * (lowFrom + lowTo)).toNat = k.toNat * (lowFrom.toNat + lowTo.toNat) := by
      rw [mul_nat (by rw [pair]; rw [Nat.mul_assoc] at prod; omega), pair]
    rw [← gapBelowDef, sub_nat (by rw [top, km]; exact prod), top, km]
  have W2 : above.toNat * gapAbove.toNat = (stop.toNat - held.toNat - (lowTo.toNat - lowFrom.toNat)) *
      (2 * cap.toNat * (β.toNat - h.toNat - k.toNat)
        - s.toNat * (held.toNat - lowFrom.toNat + (stop.toNat - lowTo.toNat))) := by
    by_cases zero : stop.toNat - held.toNat - (lowTo.toNat - lowFrom.toNat) = 0
    · simp [aboveVal, zero]
    rw [aboveVal]
    congr 1
    have some : stop.toNat - lowTo.toNat ≠ 0 := by omega
    obtain ⟨_, long⟩ := Spec.pieces cap.toNat h.toNat k.toNat s.toNat β.toNat (held.toNat + size.toNat) over
    rw [← stopVal, ← toVal] at long
    obtain ⟨over', _, fits2⟩ := long some
    have fits1 : s.toNat * (held.toNat - lowFrom.toNat) ≤ cap.toNat * (β.toNat - h.toNat - k.toNat) := by
      obtain ⟨_, long⟩ := Spec.pieces cap.toNat h.toNat k.toNat s.toNat β.toNat held.toNat over
      have la : min held.toNat (Spec.reach cap.toNat h.toNat k.toNat s.toNat β.toNat) = held.toNat := by omega
      rw [la, ← fromVal] at long
      by_cases z : held.toNat - lowFrom.toNat = 0
      · simp [z]
      · exact (long z).2.2
    have prod : s.toNat * (held.toNat - lowFrom.toNat + (stop.toNat - lowTo.toNat))
        ≤ 2 * cap.toNat * (β.toNat - h.toNat - k.toNat) := by
      rw [Nat.mul_add, Nat.two_mul cap.toNat, Nat.add_mul]
      exact Nat.add_le_add fits1 fits2
    have gapK : (β - h - k).toNat = β.toNat - h.toNat - k.toNat := by rw [sub_nat (by rw [gapH]; omega), gapH]
    have top : (2 * cap * (β - h - k)).toNat = 2 * cap.toNat * (β.toNat - h.toNat - k.toNat) := by
      rw [topProduct _ (by omega), gapK]
    have r1 : (held - lowFrom).toNat = held.toNat - lowFrom.toNat := sub_nat (by omega)
    have r2 : (stop - lowTo).toNat = stop.toNat - lowTo.toNat := sub_nat (by omega)
    have pair : (held - lowFrom + (stop - lowTo)).toNat
        = held.toNat - lowFrom.toNat + (stop.toNat - lowTo.toNat) := by
      rw [add_nat (by rw [r1, r2]; omega), r1, r2]
    have gm : cap.toNat * (β.toNat - h.toNat - k.toNat) ≤ cap.toNat * β.toNat := Nat.mul_le_mul_left _ (by omega)
    have sm : (s * (held - lowFrom + (stop - lowTo))).toNat
        = s.toNat * (held.toNat - lowFrom.toNat + (stop.toNat - lowTo.toNat)) := by
      rw [mul_nat (by rw [pair]; rw [Nat.mul_assoc] at prod; omega), pair]
    rw [← gapAboveDef, sub_nat (by rw [top, sm]; exact prod), top, sm]
  rw [← W1, ← W2] at gaps
  have mono := Spec.area_mono cap.toNat h.toNat k.toNat s.toNat β.toNat held.toNat size.toNat
  have belowLe : below.toNat ≤ size.toNat := by omega
  have aboveLe : above.toNat ≤ size.toNat := by omega
  have quot : ∀ (len g : UInt64), len.toNat ≤ size.toNat → len.toNat * g.toNat / size.toNat < 2 ^ 64 := by
    intro len g le
    refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) g.toNat_lt
    exact Nat.mul_le_mul_right _ le
  obtain ⟨w1, run1, val1⟩ := mulDiv_ok below gapBelow size Q0 (quot _ _ belowLe)
  obtain ⟨w2, run2, val2⟩ := mulDiv_ok above gapAbove size Q0 (quot _ _ aboveLe)
  rw [bind_ok run1, bind_ok run2]
  have rem : ∀ (len g w : UInt64), w.toNat = len.toNat * g.toNat / size.toNat →
      (len * g - w * size).toNat = len.toNat * g.toNat % size.toNat := by
    intro len g w val
    have split := Nat.div_add_mod (len.toNat * g.toNat) size.toNat
    rw [Nat.mul_comm, ← val] at split
    have lt := Nat.mod_lt (len.toNat * g.toNat) Q0
    rw [wrap_sub (by omega) (by omega)]
    omega
  have rem1 := rem below gapBelow w1 val1
  have rem2 := rem above gapAbove w2 val2
  generalize restDef : below * gapBelow - w1 * size + (above * gapAbove - w2 * size) = rest
  generalize n1Def : below.toNat * gapBelow.toNat = n1 at gaps val1 rem1
  generalize n2Def : above.toNat * gapAbove.toNat = n2 at gaps val2 rem2
  have lt1 := Nat.mod_lt n1 Q0
  have lt2 := Nat.mod_lt n2 Q0
  have restVal : rest.toNat = n1 % size.toNat + n2 % size.toNat := by
    rw [← restDef, add_nat (by rw [rem1, rem2]; omega), rem1, rem2]
  have whole_eq : (n1 + n2) / size.toNat = n1 / size.toNat + n2 / size.toNat + rest.toNat / size.toNat ∧
      (n1 + n2) % size.toNat = rest.toNat % size.toNat := by
    have d1 := Nat.div_add_mod n1 size.toNat
    have d2 := Nat.div_add_mod n2 size.toNat
    have split : n1 + n2 = rest.toNat + size.toNat * (n1 / size.toNat + n2 / size.toNat) := by
      rw [Nat.mul_add, restVal]; omega
    refine ⟨?_, ?_⟩
    · rw [split, Nat.add_mul_div_left _ _ Q0]; omega
    · rw [split, Nat.add_mul_mod_self_left]
  have most : n1 + n2 ≤ 2 * cap.toNat * β.toNat * size.toNat := by omega
  have wholeLe : (n1 + n2) / size.toNat ≤ 2 * cap.toNat * β.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm size.toNat]; exact most)
  have fullSmall : 2 * cap.toNat * β.toNat < 2 ^ 64 := by rw [Nat.mul_assoc]; omega
  have restQ : (rest / size).toNat = rest.toNat / size.toNat := UInt64.toNat_div _ _
  have partVal : (rest % size).toNat = (n1 + n2) % size.toNat := by rw [UInt64.toNat_mod, whole_eq.2]
  generalize topDef : 2 * cap * β - (w1 + w2 + rest / size) = top
  have topVal : top.toNat = 2 * cap.toNat * β.toNat - (n1 + n2) / size.toNat := by
    have s1 : (w1 + w2).toNat = w1.toNat + w2.toNat := add_nat (by rw [val1, val2]; omega)
    have s2 : (w1 + w2 + rest / size).toNat = (n1 + n2) / size.toNat := by
      rw [add_nat (by rw [s1, restQ, val1, val2]; omega), s1, restQ, val1, val2, whole_eq.1]
    rw [← topDef, sub_nat (by rw [s2, full]; exact wholeLe), s2, full]
  generalize partDef : rest % size = part at partVal
  have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
  generalize denDef : 2 * cap * BPS_DEN = den
  have denVal : den.toNat = 2 * cap.toNat * 10000 := by
    rw [← denDef, mul_nat (by rw [c2, bps]; omega), c2, bps]
  have den0 : 0 < den.toNat := by rw [denVal]; omega
  have partLt : part.toNat < size.toNat := by rw [partVal]; exact Nat.mod_lt _ Q0
  have whole := Nat.div_add_mod (n1 + n2) size.toNat
  have diff : top.toNat * size.toNat - part.toNat = 2 * cap.toNat * β.toNat * size.toNat - (n1 + n2) := by
    have : size.toNat * ((n1 + n2) / size.toNat) = (n1 + n2) / size.toNat * size.toNat := Nat.mul_comm _ _
    rw [topVal, partVal, Nat.sub_mul]
    omega
  have partLe : part.toNat ≤ top.toNat * size.toNat := by
    have : size.toNat * ((n1 + n2) / size.toNat) = (n1 + n2) / size.toNat * size.toNat := Nat.mul_comm _ _
    have : (n1 + n2) / size.toNat * size.toNat ≤ 2 * cap.toNat * β.toNat * size.toNat :=
      Nat.mul_le_mul_right _ wholeLe
    rw [topVal, partVal, Nat.sub_mul]
    omega
  have lessFits : mark.toNat * part.toNat / size.toNat ≤ mark.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm size.toNat]; exact Nat.mul_le_mul_left _ (by omega))
  have topLe : top.toNat ≤ den.toNat := by
    rw [topVal, denVal]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ B)
  have ticksFits : mark.toNat * top.toNat / den.toNat ≤ mark.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm den.toNat]; exact Nat.mul_le_mul_left _ topLe)
  have mSmall : mark.toNat < 2 ^ 64 := mark.toNat_lt
  obtain ⟨less, runLess, lessVal⟩ := mulDiv_ok mark part size Q0 (by omega)
  obtain ⟨ticks, runTicks, ticksVal⟩ := mulDiv_ok mark top den den0 (by omega)
  rw [bind_ok runLess, bind_ok runTicks, Scalar.eval_ite]
  have leftNat : mark.toNat * top.toNat - ticks.toNat * den.toNat = mark.toNat * top.toNat % den.toNat := by
    have split := Nat.div_add_mod (mark.toNat * top.toNat) den.toNat
    rw [Nat.mul_comm, ← ticksVal] at split
    omega
  have leftLt := Nat.mod_lt (mark.toNat * top.toNat) den0
  generalize leftDef : mark * top - ticks * den = left
  have leftVal : left.toNat = mark.toNat * top.toNat - ticks.toNat * den.toNat := by
    have le : ticks.toNat * den.toNat ≤ mark.toNat * top.toNat := by rw [ticksVal]; exact Nat.div_mul_le_self _ _
    have dSmall : den.toNat < 2 ^ 64 := den.toNat_lt
    rw [← leftDef, wrap_sub le (by omega)]
  have formula := round_up mark.toNat top.toNat part.toNat size.toNat den.toNat partLt den0 partLe
  dsimp only at formula
  rw [← lessVal, ← ticksVal, ← leftVal, diff] at formula
  have area : Spec.area cap.toNat h.toNat k.toNat s.toNat β.toNat (held.toNat + size.toNat)
      - Spec.area cap.toNat h.toNat k.toNat s.toNat β.toNat held.toNat
      = 2 * cap.toNat * β.toNat * size.toNat - (n1 + n2) := by omega
  have uc : Spec.unit cap.toNat = cap.toNat := by unfold Spec.unit; rw [ite_eq_right (by omega)]
  unfold Spec.delta
  rw [area, uc, ← denVal, formula]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
  have one : (1 : UInt64).toNat = 1 := by decide
  have zero : (0 : UInt64).toNat = 0 := by decide
  have tSmall : ticks.toNat ≤ mark.toNat := by rw [ticksVal]; exact ticksFits
  by_cases le : less.toNat ≤ left.toNat
  · rw [ite_eq_left le, ite_eq_left le]
    refine ⟨_, rfl, ?_⟩
    rw [Math.select64_eq]
    by_cases eq : left = less
    · have eqn : left.toNat = less.toNat := by rw [eq]
      rw [ite_eq_left (beq_iff_eq.mpr eq), ite_eq_left eqn, add_nat (by rw [zero]; omega), zero]
    · have ne : left.toNat ≠ less.toNat := fun e => eq (UInt64.toNat_inj.mp e)
      rw [ite_eq_right (by simpa using eq), ite_eq_right ne, add_nat (by rw [one]; omega), one]
  · rw [ite_eq_right le, ite_eq_right le]
    refine ⟨_, rfl, ?_⟩
    have gap : (less - left).toNat = less.toNat - left.toNat := sub_nat (by omega)
    have q : ((less - left) / den).toNat = (less.toNat - left.toNat) / den.toNat := by rw [UInt64.toNat_div, gap]
    have leSplit := Nat.div_add_mod (mark.toNat * part.toNat) size.toNat
    have within : (less.toNat - left.toNat) / den.toNat ≤ ticks.toNat := by
      have mt : mark.toNat * part.toNat ≤ mark.toNat * (top.toNat * size.toNat) := Nat.mul_le_mul_left _ partLe
      have lq : less.toNat * size.toNat ≤ mark.toNat * part.toNat := by rw [lessVal]; exact Nat.div_mul_le_self _ _
      have lm : less.toNat ≤ mark.toNat * top.toNat := by
        refine Nat.le_of_mul_le_mul_right (c := size.toNat) ?_ Q0
        rw [Nat.mul_assoc]; omega
      have split := Nat.div_add_mod (mark.toNat * top.toNat) den.toNat
      rw [Nat.mul_comm, ← ticksVal] at split
      refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
      rw [Nat.mul_succ, Nat.mul_comm den.toNat]
      omega
    rw [sub_nat (by rw [q]; exact within), q]

end PerpUpG0004.Matcher.Proofs
