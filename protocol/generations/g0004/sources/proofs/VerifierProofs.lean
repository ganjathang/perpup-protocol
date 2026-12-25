/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Verifier derives the matcher's depth risk, base capacity and ceiling again, and accepts a matcher
  account only with exactly these. Both programs are proved against the same specification.
-/
import PerpUpG0004.Steps
import PerpUpG0004.GraduationSpec
import PerpUpG0004.Verifier.Components

set_option autoImplicit false

namespace PerpUpG0004.VerifierProofs

open LeanSVM LeanSVM.Math LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier

theorem mul_ok {a b d q : UInt64} {s t : SvmState} (h : mulDiv64 a b d s = .ok q t) :
    q.toNat = a.toNat * b.toNat / d.toNat ∧ t = s := ((mulDiv64_ok_iff a b d q s t).mp h).2

theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  show (if a ≤ b then a else b).toNat = _
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-- The four words that `deriveQuantities` leaves at `q`. -/
structure Quantities (w : SvmState) (q : UInt64) (price depth cash : Nat) : Prop where
  risk : (w.readU64 (q + Qty.risk)).toNat = GraduationSpec.risk depth
  ceiling : (w.readU64 (q + Qty.ceiling)).toNat = GraduationSpec.ceiling price depth
  base : (w.readU64 (q + Qty.base)).toNat = GraduationSpec.base price depth cash
  maxOi : (w.readU64 (q + Qty.maxOi)).toNat = GraduationSpec.maxOi price depth cash

/-- What `deriveQuantities` computes, for a price within the policy's bounds. -/
theorem quantities {price depth cash q : UInt64} {u : Unit} {s t : SvmState} (h : deriveQuantities price depth cash q s = .ok u t)
    (bounded : price.toNat ≤ 999999999) (room : q.toNat + 32 < 2 ^ 64) :
    Quantities t q price.toNat depth.toNat cash.toNat := by
  unfold deriveQuantities at h
  obtain ⟨r, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨er, rfl⟩ := mul_ok h1
  obtain ⟨n, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨en, rfl⟩ := mul_ok h2
  obtain ⟨c, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨ec, rfl⟩ := mul_ok h3
  obtain ⟨b, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨eb, rfl⟩ := mul_ok h4
  obtain ⟨_, s5, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨_, rfl⟩ := require_ok.mp h5
  obtain ⟨_, s6, h6, h_6⟩ := bind_ok.mp h_5
  have e6 := store64_ok.mp h6
  obtain ⟨_, s7, h7, h_7⟩ := bind_ok.mp h_6
  have e7 := store64_ok.mp h7
  obtain ⟨_, s8, h8, h_8⟩ := bind_ok.mp h_7
  have e8 := store64_ok.mp h8
  have e9 := store64_ok.mp h_8
  subst s6 s7 s8 t
  have rv : r.toNat = GraduationSpec.risk depth.toNat := by rw [er]; rfl
  have cv : (min Policy.OI_QUANTITY_MAX c).toNat = GraduationSpec.ceiling price.toNat depth.toNat := by
    rw [min_toNat, ec, min_toNat, en, rv]; rfl
  have denom : (Matcher.Policy.INVENTORY_DEN * price).toNat = 15 * price.toNat := by
    rw [UInt64.toNat_mul]; show 15 * price.toNat % 2 ^ 64 = _; omega
  have bv : (min Policy.OI_QUANTITY_MAX b).toNat = GraduationSpec.base price.toNat depth.toNat cash.toNat := by
    rw [min_toNat, eb, min_toNat, denom, rv]; rfl
  have small : (min Policy.OI_QUANTITY_MAX b).toNat ≤ 10000000000000 := by rw [bv]; exact Nat.min_le_left _ _
  have twice : (min Policy.OI_QUANTITY_MAX b * Matcher.Policy.MAX_OI_CAPACITIES).toNat =
      (min Policy.OI_QUANTITY_MAX b).toNat * 2 := by
    rw [UInt64.toNat_mul]; show (min Policy.OI_QUANTITY_MAX b).toNat * 2 % 2 ^ 64 = _; omega
  have mv : (min Policy.OI_QUANTITY_MAX (min Policy.OI_QUANTITY_MAX b * Matcher.Policy.MAX_OI_CAPACITIES)).toNat =
      GraduationSpec.maxOi price.toNat depth.toNat cash.toNat := by
    rw [min_toNat, twice, bv]; rfl
  have a0 : (q + Qty.risk).toNat = q.toNat := by rw [show q + Qty.risk = q from UInt64.add_zero q]
  have a8 : (q + Qty.ceiling).toNat = q.toNat + 8 := plus (by show q.toNat + 8 < _; omega)
  have a16 : (q + Qty.base).toNat = q.toNat + 16 := plus (by show q.toNat + 16 < _; omega)
  have a24 : (q + Qty.maxOi).toNat = q.toNat + 24 := plus (by show q.toNat + 24 < _; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same, rv]
  · rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      SvmState.readU64_writeU64_same, cv]
  · rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same, bv]
  · rw [SvmState.readU64_writeU64_same, mv]

theorem word_ok {p at_ value e : UInt64} {u : Unit} {s t : SvmState} (h : requireWord p at_ value e s = .ok u t) :
    s.readU64 (p + at_) = value ∧ t = s := by
  unfold requireWord at h
  obtain ⟨v, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨ev, rfl⟩ := load64_ok.mp h1
  obtain ⟨q, rfl⟩ := require_ok.mp h_1
  rw [UInt64.add_zero] at ev
  exact ⟨by rw [← ev]; exact eq_of_beq q, rfl⟩

/-- `checkMatcherQuantities` accepts only a matcher account whose depth risk, base capacity and ceiling are the
    three words at `q`, and it changes nothing. -/
theorem matcher_requires {c q : UInt64} {u : Unit} {s t : SvmState} (h : checkMatcherQuantities c q s = .ok u t) :
    s.readU64 (c + Mtx.depth) = s.readU64 (q + Qty.risk) ∧ s.readU64 (c + Mtx.baseCapacity) = s.readU64 (q + Qty.base) ∧
      s.readU64 (c + Mtx.maxOi) = s.readU64 (q + Qty.maxOi) ∧ t = s := by
  unfold checkMatcherQuantities at h
  obtain ⟨r, s1, h1, h_1⟩ := bind_ok.mp h
  obtain ⟨er, rfl⟩ := load64_ok.mp h1
  obtain ⟨_, s2, h2, h_2⟩ := bind_ok.mp h_1
  obtain ⟨depth, rfl⟩ := word_ok h2
  obtain ⟨b, s3, h3, h_3⟩ := bind_ok.mp h_2
  obtain ⟨eb, rfl⟩ := load64_ok.mp h3
  obtain ⟨_, s4, h4, h_4⟩ := bind_ok.mp h_3
  obtain ⟨base, rfl⟩ := word_ok h4
  obtain ⟨m, s5, h5, h_5⟩ := bind_ok.mp h_4
  obtain ⟨em, rfl⟩ := load64_ok.mp h5
  obtain ⟨most, rfl⟩ := word_ok h_5
  exact ⟨depth.trans er, base.trans eb, most.trans em, rfl⟩

end PerpUpG0004.VerifierProofs
