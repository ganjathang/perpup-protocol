-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherSpec
import PerpUpG0004.Matcher.Policy
import LeanSVM.Verify.DslArithU128Core

/-!
# The program's 64-bit steps compute the price line exactly

`Policy.curve` never overflows for any numbers that reach it, and its result is `Spec.delta`.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArithU128 Percolator PerpUpG0004.Matcher
  PerpUpG0004.Matcher.Policy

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

/-! ### The settings that `Init` accepts, as numbers -/

structure SettingsFit (p : Pool) : Prop where
  half : p.halfSpread.toNat ≤ 10000
  skew : p.skew.toNat ≤ p.slope.toNat
  slope0 : 1 ≤ p.slope.toNat
  slope : p.slope.toNat ≤ 10000
  maxOi : p.maxOi.toNat ≤ 10000000000000
  base0 : 1 ≤ p.baseCapacity.toNat
  base : p.baseCapacity.toNat ≤ 10000000000000

theorem fits_of {p : Pool}
    (h : settingsFit p.halfSpread p.skew p.slope p.maxOi p.baseCapacity = true) : SettingsFit p := by
  simp only [settingsFit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨UInt64.le_iff_toNat_le.mp a, UInt64.le_iff_toNat_le.mp b, UInt64.le_iff_toNat_le.mp c,
    UInt64.le_iff_toNat_le.mp d, UInt64.le_iff_toNat_le.mp e, UInt64.le_iff_toNat_le.mp f,
    UInt64.le_iff_toNat_le.mp g⟩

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

theorem select_nat (c : Bool) (a b : UInt64) (p : Prop) [Decidable p] (same : c = true ↔ p) :
    (Math.select64 c a b).toNat = if p then a.toNat else b.toNat := by
  rw [Math.select64_eq]
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (same.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt same.mp h)]

theorem le_same (a b : UInt64) {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    decide (a ≤ b) = true ↔ x ≤ y := by
  rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, ha, hb]

/-- The area under one piece of the line: the whole part and the rest of `Spec.piece`. -/
theorem area_ok (g m w y0 y1 : UInt64) (G : g.toNat ≤ 10000) (M : m.toNat ≤ 10000)
    (W : w.toNat ≤ 10000000000000) (order : y0.toNat ≤ y1.toNat) (Y : y1.toNat ≤ 10000000000000) :
    ∃ r, (area g m w y0 y1).eval = .ok r ∧
      let p := Spec.piece g.toNat m.toNat w.toNat y0.toNat y1.toNat
      r.den.toNat = p.2 ∧ r.whole.toNat = p.1 / p.2 ∧ r.part.toNat = p.1 % p.2 := by
  have two : (2 : UInt64).toNat = 2 := by decide
  have fullMost : w.toNat * g.toNat ≤ 10000000000000 * 10000 := Nat.mul_le_mul W G
  have low0 : m.toNat * y0.toNat ≤ 10000 * 10000000000000 := Nat.mul_le_mul M (by omega)
  have low1 : m.toNat * y1.toNat ≤ 10000 * 10000000000000 := Nat.mul_le_mul M Y
  have fv : (w * g).toNat = w.toNat * g.toNat := mul_nat (by omega)
  have m0v : (m * y0).toNat = m.toNat * y0.toNat := mul_nat (by omega)
  have m1v : (m * y1).toNat = m.toNat * y1.toNat := mul_nat (by omega)
  unfold area
  dsimp only
  generalize noneDef : decide (w * g ≤ m * y0) = none_
  have noneIff : none_ = true ↔ w.toNat * g.toNat ≤ m.toNat * y0.toNat := by
    rw [← noneDef]; exact le_same _ _ fv m0v
  generalize meetsDef : decide (w * g ≤ m * y1) = meets
  have meetsIff : meets = true ↔ w.toNat * g.toNat ≤ m.toNat * y1.toNat := by
    rw [← meetsDef]; exact le_same _ _ fv m1v
  generalize aDef : Math.select64 none_ 0 (Math.select64 meets (w * g - m * y0) (y1 - y0)) = a
  generalize bDef : Math.select64 none_ 0
    (Math.select64 meets (w * g - m * y0) (2 * (w * g) - m * (y0 + y1))) = b
  generalize denDef : Math.select64 none_ 1 (Math.select64 meets (2 * w * m) (2 * w)) = den
  -- the three cases, as numbers
  have numbers : a.toNat * b.toNat = (Spec.piece g.toNat m.toNat w.toNat y0.toNat y1.toNat).1 ∧
      den.toNat = (Spec.piece g.toNat m.toNat w.toNat y0.toNat y1.toNat).2 := by
    unfold Spec.piece
    rw [← aDef, ← bDef, ← denDef]
    by_cases z : w.toNat * g.toNat ≤ m.toNat * y0.toNat
    · rw [ite_eq_left z]
      simp only [Math.select64_eq, ite_eq_left (noneIff.mpr z)]
      exact ⟨rfl, rfl⟩
    have z' : ¬none_ = true := mt noneIff.mp z
    have c2 : (2 * w).toNat = 2 * w.toNat := by rw [mul_nat (by rw [two]; omega), two]
    rw [ite_eq_right z]
    simp only [Math.select64_eq, ite_eq_right z']
    by_cases meet : w.toNat * g.toNat ≤ m.toNat * y1.toNat
    · rw [ite_eq_left meet]
      simp only [ite_eq_left (meetsIff.mpr meet)]
      have left : (w * g - m * y0).toNat = w.toNat * g.toNat - m.toNat * y0.toNat := by
        rw [sub_nat (by rw [fv, m0v]; omega), fv, m0v]
      have wm : w.toNat * m.toNat ≤ 10000000000000 * 10000 := Nat.mul_le_mul W M
      refine ⟨by rw [left], ?_⟩
      rw [mul_nat (by rw [c2, Nat.mul_assoc]; omega), c2]
    · rw [ite_eq_right meet]
      simp only [ite_eq_right (mt meetsIff.mp meet)]
      have len : (y1 - y0).toNat = y1.toNat - y0.toNat := sub_nat order
      have pair : (y0 + y1).toNat = y0.toNat + y1.toNat := add_nat (by omega)
      have sum : m.toNat * (y0.toNat + y1.toNat) = m.toNat * y0.toNat + m.toNat * y1.toNat := Nat.mul_add _ _ _
      have mp : (m * (y0 + y1)).toNat = m.toNat * (y0.toNat + y1.toNat) := by
        rw [mul_nat (by rw [pair]; omega), pair]
      have twice : (2 * (w * g)).toNat = 2 * (w.toNat * g.toNat) := by
        rw [mul_nat (by rw [two, fv]; omega), two, fv]
      have height : (2 * (w * g) - m * (y0 + y1)).toNat
          = 2 * (w.toNat * g.toNat) - m.toNat * (y0.toNat + y1.toNat) := by
        rw [sub_nat (by rw [twice, mp]; omega), twice, mp]
      exact ⟨by rw [len, height], c2⟩
  obtain ⟨den0, _, most⟩ := Spec.piece_ok g.toNat m.toNat w.toNat y0.toNat y1.toNat order
  obtain ⟨prod, denVal⟩ := numbers
  rw [← prod, ← denVal] at most
  rw [← denVal] at den0
  rw [← prod, ← denVal]
  have small : a.toNat * b.toNat / den.toNat ≤ 10000 * 10000000000000 := by
    refine Nat.div_le_of_le_mul (Nat.le_trans most ?_)
    rw [Nat.mul_comm den.toNat]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul G (by omega))
  obtain ⟨q, run, val⟩ := mulDiv_ok a b den den0 (by omega)
  rw [bind_ok run]
  refine ⟨_, rfl, rfl, val, ?_⟩
  show (a * b - q * den).toNat = _
  have split := Nat.div_add_mod (a.toNat * b.toNat) den.toNat
  rw [Nat.mul_comm, ← val] at split
  have lt := Nat.mod_lt (a.toNat * b.toNat) den0
  have dSmall : den.toNat < 2 ^ 64 := den.toNat_lt
  rw [wrap_sub (by omega) (by omega)]
  omega

/-! ### The two fractions together -/

theorem product_parts (a b : UInt64) :
    (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 ∧ (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := by
  have h := mulHi64_mul_exact a b
  have l := (a * b).toNat_lt
  omega

theorem atLeast_ok (a b c d : UInt64) :
    (atLeast a b c d).toNat = if c.toNat * d.toNat ≤ a.toNat * b.toNat then 1 else 0 := by
  obtain ⟨h1, l1⟩ := product_parts a b
  obtain ⟨h2, l2⟩ := product_parts c d
  have one : (1 : UInt64).toNat = 1 := by decide
  have zero : (0 : UInt64).toNat = 0 := by decide
  unfold atLeast
  dsimp only
  simp only [Math.select64_eq, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    ← UInt64.toNat_inj, h1, h2, l1, l2]
  generalize a.toNat * b.toNat = x
  generalize c.toNat * d.toNat = y
  split
  · rw [one, ite_eq_left (by omega)]
  split
  · split
    · rw [one, ite_eq_left (by omega)]
    · rw [zero, ite_eq_right (by omega)]
  · rw [zero, ite_eq_right (by omega)]

/-- `mark * (n1 / d1 + n2 / d2) / q`, rounded down, from the whole parts and the rests. -/
theorem floor_sum (mark q n1 d1 n2 d2 w1 p1 w2 p2 t1 f1 t2 f2 c : Nat) (D1 : 0 < d1) (D2 : 0 < d2)
    (h1 : n1 = d1 * w1 + p1) (h2 : n2 = d2 * w2 + p2) (m1 : mark * p1 = d1 * t1 + f1) (m2 : mark * p2 = d2 * t2 + f2)
    (F1 : f1 < d1) (F2 : f2 < d2) (carry : c = if (d2 - f2) * d1 ≤ f1 * d2 then 1 else 0) :
    mark * (n1 * d2 + n2 * d1) / (q * (d1 * d2)) = (mark * (w1 + w2) + (t1 + t2 + c)) / q := by
  have D : 0 < d1 * d2 := Nat.mul_pos D1 D2
  have x : mark * (n1 * d2 + n2 * d1) = (d1 * d2) * (mark * (w1 + w2) + (t1 + t2)) + (f1 * d2 + f2 * d1) := by
    have e : mark * (n1 * d2 + n2 * d1) = (d1 * d2) * (mark * (w1 + w2)) + (mark * p1) * d2 + (mark * p2) * d1 := by
      rw [h1, h2]; grind
    rw [e, m1, m2]
    grind
  have flip : (d2 - f2) * d1 = d1 * d2 - f2 * d1 := by rw [Nat.sub_mul, Nat.mul_comm d2]
  have a : f1 * d2 < d1 * d2 := Nat.mul_lt_mul_of_pos_right F1 D2
  have b : f2 * d1 < d1 * d2 := by rw [Nat.mul_comm d1]; exact Nat.mul_lt_mul_of_pos_right F2 D1
  have one : (f1 * d2 + f2 * d1) / (d1 * d2) = c := by
    rw [carry, flip]
    split
    · rename_i le
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [Nat.mul_comm q, ← Nat.div_div_eq_div_mul, x, Nat.mul_add_div D, one, Nat.add_assoc]

/-! ### The whole fill -/

theorem curve_ok (mark cap base h k s β held size : UInt64) (M : mark.toNat ≤ 1000000000000)
    (C : cap.toNat ≤ 10000000000000) (C0 : base.toNat ≤ 10000000000000) (H : h.toNat + k.toNat < 2 ^ 64)
    (K : k.toNat ≤ 10000) (S : s.toNat ≤ 10000) (B : β.toNat ≤ 10000) (Q0 : 0 < size.toNat)
    (Q : held.toNat + size.toNat ≤ 10000000000000) :
    ∃ d, (curve mark cap base h k s β held size).eval = .ok d ∧
      d.toNat = Spec.delta mark.toNat cap.toNat base.toNat h.toNat k.toNat s.toNat β.toNat held.toNat
        size.toNat := by
  have sum : (held + size).toNat = held.toNat + size.toNat := add_nat (by omega)
  unfold curve
  generalize widthDef : Math.select64 (base ≤ cap) cap base = width
  have widthVal : width.toNat = max cap.toNat base.toNat := by
    rw [← widthDef, select_nat _ _ _ (base.toNat ≤ cap.toNat) (le_same _ _ rfl rfl)]
    split <;> omega
  generalize fromDef : Math.select64 (held ≤ cap) held cap = from_
  have fromVal : from_.toNat = min held.toNat cap.toNat := by
    rw [← fromDef, select_nat _ _ _ (held.toNat ≤ cap.toNat) (le_same _ _ rfl rfl)]
    split <;> omega
  generalize toDef : Math.select64 (held + size ≤ cap) (held + size) cap = to
  have toVal : to.toNat = min (held.toNat + size.toNat) cap.toNat := by
    rw [← toDef, select_nat _ _ _ (held.toNat + size.toNat ≤ cap.toNat) (le_same _ _ sum rfl), sum]
    split <;> omega
  generalize g1Def : Math.select64 (h ≤ β) (β - h) 0 = g1
  have g1Val : g1.toNat = β.toNat - h.toNat := by
    rw [← g1Def, select_nat _ _ _ (h.toNat ≤ β.toNat) (le_same _ _ rfl rfl)]
    split
    · exact sub_nat (by omega)
    · rw [show (0 : UInt64).toNat = 0 by decide]; omega
  have hk : (h + k).toNat = h.toNat + k.toNat := add_nat (by omega)
  generalize g2Def : Math.select64 (h + k ≤ β) (β - h - k) 0 = g2
  have g2Val : g2.toNat = β.toNat - h.toNat - k.toNat := by
    rw [← g2Def, select_nat _ _ _ (h.toNat + k.toNat ≤ β.toNat) (le_same _ _ hk rfl)]
    split
    · have e : (β - h).toNat = β.toNat - h.toNat := sub_nat (by omega)
      rw [sub_nat (by rw [e]; omega), e]
    · rw [show (0 : UInt64).toNat = 0 by decide]; omega
  have a1 : (held - from_).toNat = held.toNat - cap.toNat := by
    rw [sub_nat (by omega), fromVal]; omega
  have a2 : (held + size - to).toNat = held.toNat + size.toNat - cap.toNat := by
    rw [sub_nat (by rw [sum]; omega), sum, toVal]; omega
  have o1 : from_.toNat ≤ to.toNat := by omega
  have o2 : (held - from_).toNat ≤ (held + size - to).toNat := by omega
  obtain ⟨low, runLow, lowDen, lowWhole, lowPart⟩ :=
    area_ok g1 k cap from_ to (by omega) K C o1 (by omega)
  obtain ⟨high, runHigh, highDen, highWhole, highPart⟩ :=
    area_ok g2 s width (held - from_) (held + size - to) (by omega) S (by omega) o2 (by omega)
  rw [bind_ok runLow, bind_ok runHigh]
  -- the two fractions, as numbers
  have P1 := Spec.piece_ok g1.toNat k.toNat cap.toNat from_.toNat to.toNat o1
  have P2 := Spec.piece_ok g2.toNat s.toNat width.toNat (held - from_).toNat (held + size - to).toNat o2
  generalize n1Def : Spec.piece g1.toNat k.toNat cap.toNat from_.toNat to.toNat = p1 at P1 lowDen lowWhole lowPart
  generalize n2Def : Spec.piece g2.toNat s.toNat width.toNat (held - from_).toNat (held + size - to).toNat = p2
    at P2 highDen highWhole highPart
  obtain ⟨n1, d1⟩ := p1
  obtain ⟨n2, d2⟩ := p2
  obtain ⟨D1, same1, most1⟩ := P1
  obtain ⟨D2, same2, most2⟩ := P2
  dsimp only at D1 D2 same1 same2 most1 most2 lowDen lowWhole lowPart highDen highWhole highPart
  have D : 0 < d1 * d2 := Nat.mul_pos D1 D2
  have F1 : low.part.toNat < d1 := by rw [lowPart]; exact Nat.mod_lt _ D1
  have F2 : high.part.toNat < d2 := by rw [highPart]; exact Nat.mod_lt _ D2
  have mSmall : mark.toNat < 2 ^ 64 := mark.toNat_lt
  have ticks : ∀ (part den : UInt64), part.toNat < den.toNat →
      ∃ t, (Scalar.mulDiv mark part den).eval = .ok t ∧ t.toNat = mark.toNat * part.toNat / den.toNat ∧
        t.toNat ≤ mark.toNat ∧ (mark * part - t * den).toNat = mark.toNat * part.toNat % den.toNat := by
    intro part den lt
    have den0 : 0 < den.toNat := by omega
    have le : mark.toNat * part.toNat / den.toNat ≤ mark.toNat :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm den.toNat]; exact Nat.mul_le_mul_left _ (by omega))
    obtain ⟨t, run, val⟩ := mulDiv_ok mark part den den0 (by omega)
    refine ⟨t, run, val, by omega, ?_⟩
    have split := Nat.div_add_mod (mark.toNat * part.toNat) den.toNat
    rw [Nat.mul_comm, ← val] at split
    have r := Nat.mod_lt (mark.toNat * part.toNat) den0
    have dSmall : den.toNat < 2 ^ 64 := den.toNat_lt
    rw [wrap_sub (by omega) (by omega)]
    omega
  obtain ⟨t1, run1, t1Val, t1Le, f1Val⟩ := ticks low.part low.den (by omega)
  obtain ⟨t2, run2, t2Val, t2Le, f2Val⟩ := ticks high.part high.den (by omega)
  rw [bind_ok run1, bind_ok run2]
  generalize f1Def : mark * low.part - t1 * low.den = f1 at f1Val
  generalize f2Def : mark * high.part - t2 * high.den = f2 at f2Val
  rw [lowDen] at f1Val t1Val
  rw [highDen] at f2Val t2Val
  have f1Lt : f1.toNat < d1 := by rw [f1Val]; exact Nat.mod_lt _ D1
  have f2Lt : f2.toNat < d2 := by rw [f2Val]; exact Nat.mod_lt _ D2
  generalize carryDef : atLeast f1 high.den (high.den - f2) low.den = carry
  have carryVal : carry.toNat = if (d2 - f2.toNat) * d1 ≤ f1.toNat * d2 then 1 else 0 := by
    have e : (high.den - f2).toNat = d2 - f2.toNat := by rw [sub_nat (by omega), highDen]
    rw [← carryDef, atLeast_ok, e, lowDen, highDen]
  have carryLe : carry.toNat ≤ 1 := by rw [carryVal]; split <;> omega
  -- the whole parts are at most the ceiling on each contract
  have len : (to.toNat - from_.toNat) + ((held + size - to).toNat - (held - from_).toNat) = size.toNat := by omega
  have w1Le : low.whole.toNat ≤ β.toNat * (to.toNat - from_.toNat) := by
    rw [lowWhole]
    refine Nat.div_le_of_le_mul (Nat.le_trans most1 ?_)
    rw [Nat.mul_comm d1]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have w2Le : high.whole.toNat ≤ β.toNat * ((held + size - to).toNat - (held - from_).toNat) := by
    rw [highWhole]
    refine Nat.div_le_of_le_mul (Nat.le_trans most2 ?_)
    rw [Nat.mul_comm d2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have wLe : low.whole.toNat + high.whole.toNat ≤ β.toNat * size.toNat := by
    have := Nat.mul_add β.toNat (to.toNat - from_.toNat) ((held + size - to).toNat - (held - from_).toNat)
    rw [len] at this
    omega
  have bq : β.toNat * size.toNat ≤ 10000 * 10000000000000 := Nat.mul_le_mul B (by omega)
  generalize wholeDef : low.whole + high.whole = whole
  have wholeVal : whole.toNat = low.whole.toNat + high.whole.toNat := by
    rw [← wholeDef, add_nat (by omega)]
  have eachLe : mark.toNat * whole.toNat / size.toNat ≤ mark.toNat * β.toNat := by
    refine Nat.div_le_of_le_mul ?_
    have := Nat.mul_le_mul_left mark.toNat (show whole.toNat ≤ β.toNat * size.toNat by omega)
    have e : mark.toNat * (β.toNat * size.toNat) = size.toNat * (mark.toNat * β.toNat) := by grind
    omega
  have mb : mark.toNat * β.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul M B
  obtain ⟨each, runEach, eachVal⟩ := mulDiv_ok mark whole size Q0 (by omega)
  rw [bind_ok runEach]
  have split := Nat.div_add_mod (mark.toNat * whole.toNat) size.toNat
  rw [Nat.mul_comm, ← eachVal] at split
  have restLt := Nat.mod_lt (mark.toNat * whole.toNat) Q0
  have sSmall : size.toNat < 2 ^ 64 := size.toNat_lt
  generalize restDef : mark * whole - each * size = rest
  have restVal : rest.toNat = mark.toNat * whole.toNat % size.toNat := by
    rw [← restDef, wrap_sub (by omega) (by omega)]; omega
  -- what the program takes off, against the one division
  have numerator : mark.toNat * (n1 * d2 + n2 * d1) / (size.toNat * (d1 * d2))
      = (mark.toNat * whole.toNat + (t1.toNat + t2.toNat + carry.toNat)) / size.toNat := by
    rw [wholeVal, lowWhole, highWhole]
    refine floor_sum mark.toNat size.toNat n1 d1 n2 d2 _ (n1 % d1) _ (n2 % d2) _ f1.toNat _ f2.toNat _ D1 D2
      (Nat.div_add_mod _ _).symm (Nat.div_add_mod _ _).symm ?_ ?_ f1Lt f2Lt carryVal
    · rw [t1Val, f1Val, lowPart]; exact (Nat.div_add_mod _ _).symm
    · rw [t2Val, f2Val, highPart]; exact (Nat.div_add_mod _ _).symm
  have bound : mark.toNat * (n1 * d2 + n2 * d1) ≤ mark.toNat * β.toNat * (size.toNat * (d1 * d2)) := by
    have a := Nat.mul_le_mul_right d2 most1
    have b := Nat.mul_le_mul_right d1 most2
    have l1 : g1.toNat * (to.toNat - from_.toNat) ≤ β.toNat * (to.toNat - from_.toNat) :=
      Nat.mul_le_mul_right _ (by omega)
    have l2 : g2.toNat * ((held + size - to).toNat - (held - from_).toNat)
        ≤ β.toNat * ((held + size - to).toNat - (held - from_).toNat) := Nat.mul_le_mul_right _ (by omega)
    have c1 := Nat.mul_le_mul_right (d1 * d2) l1
    have c2 := Nat.mul_le_mul_right (d1 * d2) l2
    have e1 : g1.toNat * (to.toNat - from_.toNat) * d1 * d2
        = g1.toNat * (to.toNat - from_.toNat) * (d1 * d2) := Nat.mul_assoc _ _ _
    have e2 : g2.toNat * ((held + size - to).toNat - (held - from_).toNat) * d2 * d1
        = g2.toNat * ((held + size - to).toNat - (held - from_).toNat) * (d1 * d2) := by grind
    have both : β.toNat * (to.toNat - from_.toNat) * (d1 * d2)
        + β.toNat * ((held + size - to).toNat - (held - from_).toNat) * (d1 * d2)
        = β.toNat * (size.toNat * (d1 * d2)) := by
      rw [← Nat.add_mul, ← Nat.mul_add, len, Nat.mul_assoc]
    have := Nat.mul_le_mul_left mark.toNat
      (show n1 * d2 + n2 * d1 ≤ β.toNat * (size.toNat * (d1 * d2)) by omega)
    rwa [← Nat.mul_assoc] at this
  have underLe : (mark.toNat * whole.toNat + (t1.toNat + t2.toNat + carry.toNat)) / size.toNat
      ≤ mark.toNat * β.toNat := by
    rw [← numerator]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm _ (mark.toNat * β.toNat)]; exact bound)
  have under : (mark.toNat * whole.toNat + (t1.toNat + t2.toNat + carry.toNat)) / size.toNat
      = each.toNat + (rest.toNat + t1.toNat + t2.toNat + carry.toNat) / size.toNat := by
    have e : mark.toNat * whole.toNat + (t1.toNat + t2.toNat + carry.toNat)
        = size.toNat * each.toNat + (rest.toNat + t1.toNat + t2.toNat + carry.toNat) := by
      rw [Nat.mul_comm size.toNat]; omega
    rw [e, Nat.mul_add_div Q0]
  have s1 : (rest + t1).toNat = rest.toNat + t1.toNat := add_nat (by omega)
  have s2 : (rest + t1 + t2).toNat = rest.toNat + t1.toNat + t2.toNat := by rw [add_nat (by omega), s1]
  have s3 : (rest + t1 + t2 + carry).toNat = rest.toNat + t1.toNat + t2.toNat + carry.toNat := by
    rw [add_nat (by omega), s2]
  have q3 : ((rest + t1 + t2 + carry) / size).toNat
      = (rest.toNat + t1.toNat + t2.toNat + carry.toNat) / size.toNat := by rw [UInt64.toNat_div, s3]
  generalize underDef : each + (rest + t1 + t2 + carry) / size = underU
  have underVal : underU.toNat
      = (mark.toNat * whole.toNat + (t1.toNat + t2.toNat + carry.toNat)) / size.toNat := by
    rw [← underDef, add_nat (by rw [q3]; omega), q3, under]
  have prod : (mark * β).toNat = mark.toNat * β.toNat := mul_nat (by omega)
  have bps : (BPS_DEN : UInt64).toNat = 10000 := by decide
  have nines : (BPS_DEN - 1 : UInt64).toNat = 9999 := by decide
  have diff : (mark * β - underU).toNat = mark.toNat * β.toNat - underU.toNat := by
    rw [sub_nat (by rw [prod]; omega), prod]
  refine ⟨_, rfl, ?_⟩
  rw [carryDef, underDef, UInt64.toNat_div, add_nat (by rw [diff, nines]; omega), diff, nines, bps, underVal, ← numerator]
  -- and the pieces are those of the line
  have pieces := Spec.delta_pieces mark.toNat cap.toNat base.toNat h.toNat k.toNat s.toNat β.toNat held.toNat
    size.toNat n1 d1 n2 d2 Q0 D1 D2
    (by rw [g1Val, toVal, fromVal] at same1; exact same1)
    (by rw [g2Val, a1, a2, widthVal] at same2; exact same2)
  rw [pieces]
  unfold Spec.ceil
  congr 1

end PerpUpG0004.Matcher.Proofs
