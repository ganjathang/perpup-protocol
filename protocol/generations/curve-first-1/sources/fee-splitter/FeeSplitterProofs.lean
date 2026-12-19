/-
  SPDX-License-Identifier: Apache-2.0
  Arithmetic and model proofs for the curve-first-1 trading-fee splitter (FeeSplitter.lean). Checked by Lean in
  build.sh; a failing proof fails the build. Levels, as in proofs/README.md:

  1. Source definition. `treasuryShare` is the Lean definition in FeeSplitter.lean that `payOut` calls (the call
     site and the surrounding instruction are the subject of FeeSplitterSource.lean). The lean-svm compiler
     translates this definition to sBPF; the compiler is not verified, so nothing here is a statement about the
     compiled ELF. Theorems 1 to 3 and 5b hold for every `UInt64` fee.
  2. Nat model. `treasuryNat` and `lpNat` are hand-written natural-number definitions; theorems 4 and 5 are
     about them alone and reach the program only through theorems 1 and 3.
  3. Crank model. `CrankModel` and `crank` below are a hand-written five-number model of one crank. Theorems 6
     to 9 hold by construction of `crank`; no theorem here or elsewhere relates this model to the program or to
     Core. They document intended arithmetic, nothing more.
-/
import PerpUpCurveFirst.FeeSplitter

namespace PerpUpCurveFirst.FeeSplitterProofs

open PerpUpCurveFirst.FeeSplitter

/-! ### 1. The source definition `treasuryShare` -/

theorem constants : TREASURY_BPS.toNat = 2000 ∧ BPS_DEN.toNat = 10000 := by decide

/-- Nat model of the intended split: the treasury receives `floor(fee * 2000 / 10000)`, LP capital the rest. -/
def treasuryNat (fee : Nat) : Nat := fee * 2000 / 10000
def lpNat (fee : Nat) : Nat := fee - treasuryNat fee

private theorem split_floor (fee : Nat) :
    fee / 10000 * 2000 + fee % 10000 * 2000 / 10000 = fee * 2000 / 10000 := by
  omega

/-- **Theorem 1 (source definition).** `treasuryShare`, evaluated in `UInt64` as written, equals
    `floor(fee * 2000 / 10000)` for every fee; no intermediate wraps. -/
theorem treasuryShare_toNat (fee : UInt64) : (treasuryShare fee).toNat = treasuryNat fee.toNat := by
  unfold treasuryShare treasuryNat TREASURY_BPS BPS_DEN
  have hlt := fee.toNat_lt_size
  have hsize : UInt64.size = 18446744073709551616 := rfl
  have h1 : (fee / 10000 * 2000).toNat = fee.toNat / 10000 * 2000 := by
    rw [UInt64.toNat_mul, UInt64.toNat_div]
    simp only [UInt64.reduceToNat]
    apply Nat.mod_eq_of_lt
    omega
  have h2 : (fee % 10000 * 2000 / 10000).toNat = fee.toNat % 10000 * 2000 / 10000 := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, UInt64.toNat_mod]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt fee.toNat (by decide : 0 < 10000); omega)]
  rw [UInt64.toNat_add, h1, h2, split_floor]
  apply Nat.mod_eq_of_lt
  have : fee.toNat * 2000 / 10000 ≤ fee.toNat := by omega
  omega

/-- **Theorem 2 (source definition).** `treasuryShare fee ≤ fee`, so `fee - treasuryShare fee` in `payOut` does
    not wrap. -/
theorem treasuryShare_le (fee : UInt64) : treasuryShare fee ≤ fee := by
  rw [UInt64.le_iff_toNat_le, treasuryShare_toNat]
  unfold treasuryNat
  omega

/-- **Theorem 3 (source definition).** The LP amount `fee - treasuryShare fee` that `payOut` computes equals the
    Nat model, and the two `UInt64` amounts add up to the fee, in `UInt64` and in `Nat`. -/
theorem lpShare_toNat (fee : UInt64) : (fee - treasuryShare fee).toNat = lpNat fee.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (treasuryShare_le fee), treasuryShare_toNat]
  rfl

theorem split_sums_nat (fee : Nat) : treasuryNat fee + lpNat fee = fee := by
  unfold lpNat treasuryNat
  omega

theorem split_sums (fee : UInt64) : treasuryShare fee + (fee - treasuryShare fee) = fee := by
  apply UInt64.toNat_inj.mp
  have hlt := fee.toNat_lt_size
  rw [UInt64.toNat_add, lpShare_toNat, treasuryShare_toNat, split_sums_nat]
  exact Nat.mod_eq_of_lt hlt

/-- **Theorem 4 (Nat model, rounding rule).** The treasury part is the floor of 20 % of the fee: at most 20 %
    and less than one atom below it; LP capital receives at least 80 % and less than one atom above it. -/
theorem treasury_floor (fee : Nat) :
    treasuryNat fee * 10000 ≤ fee * 2000 ∧ fee * 2000 < (treasuryNat fee + 1) * 10000 := by
  unfold treasuryNat
  omega

theorem lp_at_least_80_percent (fee : Nat) :
    fee * 8000 ≤ lpNat fee * 10000 ∧ lpNat fee * 10000 < fee * 8000 + 10000 := by
  unfold lpNat treasuryNat
  omega

/-- **Theorem 5 (Nat model).** A positive fee gives a positive LP part. -/
theorem lp_pos (fee : Nat) (h : 0 < fee) : 0 < lpNat fee := by
  unfold lpNat treasuryNat
  omega

/-- **Theorem 5b (source definition, boundary values).** Below 5 atoms the treasury gets nothing; `2^64 - 1`
    gives `3,689,348,814,741,910,323` to the treasury and the rest to LP capital. -/
theorem treasuryShare_boundaries :
    treasuryShare 0 = 0 ∧ treasuryShare 1 = 0 ∧ treasuryShare 4 = 0 ∧ treasuryShare 5 = 1 ∧
    treasuryShare 9 = 1 ∧ treasuryShare 10 = 2 ∧
    treasuryShare 18446744073709551615 = 3689348814741910323 ∧
    18446744073709551615 - treasuryShare 18446744073709551615 = 14757395258967641292 ∧
    treasuryShare 18446744073709551614 = 3689348814741910322 := by
  decide

/-! ### 2. Crank model (hand-written, not related to the program by any theorem) -/

/-- Five numbers: `dexVault` (dex vault token amount), `rewards` (market `rewardAccrued`), `capital` (vault
    portfolio free capital), `escrow` and `treasury` (the two token accounts). Nothing else exists in the model:
    no other account, caller, instruction, failure or concurrent change. -/
structure CrankModel where
  dexVault : Nat
  rewards : Nat
  capital : Nat
  escrow : Nat
  treasury : Nat
  deriving DecidableEq, Repr

/-- The intended effect of one crank, written by hand from the program text and Core's handlers. -/
def crank (s : CrankModel) : CrankModel :=
  if s.rewards = 0 then s
  else
    { dexVault := s.dexVault - s.rewards + (lpNat s.rewards + s.escrow)
      rewards := 0
      capital := s.capital + (lpNat s.rewards + s.escrow)
      escrow := 0
      treasury := s.treasury + treasuryNat s.rewards }

/-- Model premise: the accrued fee is held in the dex vault (Core's `C + I + R + F + B = V`). -/
def Backed (s : CrankModel) : Prop := s.rewards ≤ s.dexVault

/-- **Theorem 6 (crank model).** The model's `crank` keeps the sum dex vault + escrow + treasury. -/
theorem model_conserves (s : CrankModel) (h : Backed s) :
    (crank s).dexVault + (crank s).escrow + (crank s).treasury = s.dexVault + s.escrow + s.treasury := by
  unfold crank Backed at *
  split
  · rfl
  · have := split_sums_nat s.rewards
    simp only
    omega

/-- **Theorem 7 (crank model).** In the model, the treasury field gains `floor(20 %)` of the fee, `capital` gains
    the rest plus the earlier escrow, escrow and rewards end at zero. -/
theorem model_pays (s : CrankModel) (h : s.rewards ≠ 0) :
    (crank s).treasury = s.treasury + s.rewards * 2000 / 10000 ∧
    (crank s).capital = s.capital + (s.rewards - s.rewards * 2000 / 10000) + s.escrow ∧
    (crank s).escrow = 0 ∧ (crank s).rewards = 0 := by
  unfold crank lpNat treasuryNat
  split
  · contradiction
  · refine ⟨rfl, ?_, rfl, rfl⟩
    show s.capital + (s.rewards - s.rewards * 2000 / 10000 + s.escrow) = _
    omega

/-- **Theorem 8 (crank model).** Applying the model's `crank` twice equals applying it once. -/
theorem model_idempotent (s : CrankModel) : crank (crank s) = crank s := by
  unfold crank
  split <;> simp

/-- **Theorem 9 (crank model).** The model's `capital` field does not decrease, and rises when `rewards ≠ 0`.
    True by construction (`capital + x`); it says nothing about LP redemption values. -/
theorem model_capital_nondecreasing (s : CrankModel) : s.capital ≤ (crank s).capital := by
  unfold crank
  split
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

theorem model_capital_rises (s : CrankModel) (h : s.rewards ≠ 0) : s.capital < (crank s).capital := by
  have := lp_pos s.rewards (Nat.pos_of_ne_zero h)
  unfold crank
  split
  · contradiction
  · show s.capital < s.capital + (lpNat s.rewards + s.escrow)
    omega

/-! Axiom audit: the checker fails if any of these depends on an axiom other than `propext`, `Classical.choice`
    and `Quot.sound` (build.sh, FeeSplitterAudit.lean). -/
#print axioms constants
#print axioms treasuryShare_toNat
#print axioms treasuryShare_le
#print axioms lpShare_toNat
#print axioms split_sums_nat
#print axioms split_sums
#print axioms treasury_floor
#print axioms lp_at_least_80_percent
#print axioms lp_pos
#print axioms treasuryShare_boundaries
#print axioms model_conserves
#print axioms model_pays
#print axioms model_idempotent
#print axioms model_capital_nondecreasing
#print axioms model_capital_rises

end PerpUpCurveFirst.FeeSplitterProofs
