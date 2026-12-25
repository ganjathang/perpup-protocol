/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Arithmetic and transition model of the pool accounting of the Wrapper, ported from the released line
  with its theorem names. Section numbers and TH-20 to TH-23 are the ones the released proofs use.

  Two kinds of statements:
  * About the definitions of `LpMath.lean` and `LpRules.lean`, on 64-bit words. The program computes
    with these definitions; that it calls them with the right account fields is not shown.
  * About the transition model below, on natural numbers. It uses the same formulas, but how
    accounts are read, checked and written is stated here a second time. Nothing here shows that a
    compiled program implements the model. The market action stands for trading and for Core: the
    model takes its pool values as given.
-/
import LeanSVM.Verify.Specs
import PerpUpG0003.Feed.Math
import PerpUpG0004.Wrapper.LpMath
import PerpUpG0004.Wrapper.LpRules
import PerpUpG0004.Wrapper.LpTable

namespace PerpUpG0004.LpModel
open LeanSVM LeanSVM.Verify PerpUpG0004.Wrapper

/-! ### Words and numbers -/

theorem low_half (a : UInt64) : (a &&& 0xffffffff).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

theorem high_half (a : UInt64) : (a >>> 32).toNat = a.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem zero_iff (a : UInt64) : a = 0 ↔ a.toNat = 0 := by
  rw [← UInt64.toNat_inj]
  rfl

theorem half_product {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- `productHigh` and the wrapping product are the two words of the exact product. -/
theorem product_exact (a b : UInt64) :
    (productHigh a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h0 := half_product (Nat.mod_lt a.toNat (by decide : 0 < 2 ^ 32)) (Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 32))
  have h1 := half_product (Nat.mod_lt a.toNat (by decide : 0 < 2 ^ 32)) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  have h2 := half_product (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 32))
  have h3 := half_product (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  have full : a.toNat * b.toNat = a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) * 2 ^ 64
      + (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) + a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32)) * 2 ^ 32
      + a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) := by
    conv => lhs; rw [← Nat.div_add_mod a.toNat (2 ^ 32), ← Nat.div_add_mod b.toNat (2 ^ 32)]
    simp only [Nat.add_mul, Nat.mul_add]
    have e : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [e]
    ac_rfl
  simp only [productHigh, UInt64.toNat_add, UInt64.toNat_mul, high_half, low_half]
  rw [full]
  generalize a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) = p0 at *
  generalize a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) = p1 at *
  generalize a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) = p2 at *
  generalize a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) = p3 at *
  omega

theorem quotient_exact (a b d : UInt64) (hd : 0 < d.toNat) (fits : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    (quotient a b d).toNat = a.toNat * b.toNat / d.toNat := by
  have ex := product_exact a b
  unfold quotient
  by_cases hz : productHigh a b = 0
  · simp only [hz, beq_self_eq_true, ite_true, UInt64.toNat_div]
    rw [hz] at ex
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at ex
    rw [ex]
  · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ite_false]
    have lt : (productHigh a b).toNat < d.toNat := by
      apply Nat.lt_of_not_le
      intro ge
      have : 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by
        rw [Nat.le_div_iff_mul_le hd, ← ex, Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_right _ ge) (Nat.le_add_right _ _)
      omega
    rw [Math.div128_exact _ _ _ lt, ex]

theorem quotient_up_exact (a b d : UInt64) (hd : 0 < d.toNat) (fits : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * d.toNat) :
    (quotientUp a b d).toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  have le : a.toNat * b.toNat / d.toNat ≤ 2 ^ 64 - 1 := Nat.div_le_of_le_mul (by rw [Nat.mul_comm d.toNat]; exact fits)
  have q := quotient_exact a b d hd (by omega)
  have dm := Nat.div_add_mod (a.toNat * b.toNat) d.toNat
  have rl := Nat.mod_lt (a.toNat * b.toNat) hd
  have dl := d.toNat_lt
  have wrapped : (quotient a b d * d == a * b) = decide (a.toNat * b.toNat % d.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_mul, q,
      Nat.mul_comm _ d.toNat]
    generalize d.toNat * (a.toNat * b.toNat / d.toNat) = m at *
    omega
  unfold quotientUp
  simp only [wrapped, decide_eq_true_eq]
  split
  · rename_i r0
    rw [q]
    symm
    rw [Nat.div_eq_iff hd]
    rw [r0, Nat.add_zero, Nat.mul_comm] at dm
    omega
  · rename_i r0
    have room : a.toNat * b.toNat / d.toNat < 2 ^ 64 - 1 := by
      apply Nat.lt_of_le_of_ne le
      intro e
      rw [e, Nat.mul_comm] at dm
      omega
    rw [UInt64.toNat_add, q, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    symm
    rw [Nat.div_eq_iff hd, Nat.add_mul, Nat.mul_comm _ d.toNat]
    omega

/-! ### Formulas over natural numbers -/

/-- Shares paid at once out of `x`. -/
def payable (x A T E Q : Nat) : Nat := if E = 0 then x else min x (x * Q * T / (A * E))

/-- Shares minted, or 0 for a return. -/
def minted (amount minOut T base R : Nat) : Nat :=
  if T = 0 ∨ base = 0 ∨ base < 20 * R ∨ 2 ^ 64 ≤ T + amount * T / base ∨ amount * T / base < minOut then 0
  else amount * T / base

/-- The same from equity, pending profit and the market's buffer. A sum that does not fit 64 bits sends
    everything back. -/
def mintedAt (amount minOut T E R B : Nat) : Nat := if 2 ^ 64 ≤ E + R + B then 0 else minted amount minOut T (E + R + B) R

def costOf (m base T : Nat) : Nat := (m * base + T - 1) / T

def available (F E I : Nat) : Nat := if I > E / 5 then 0 else min F (E - 5 * I)

def lpPart (W c : Nat) : Nat := (W * 8000 + c) / 10000
def carryOf (W c : Nat) : Nat := (W * 8000 + c) % 10000

def lotDue (start lock total quote : Nat) : Nat := quote * (start + lock) / total - quote * start / total

/-! ### TH-20: the multiword quotient -/

theorem fits_exact (terms trial : UInt64) (s : SvmState) :
    productFits terms trial s = .ok (decide (
      ((s.readU64 (terms + 8)).toNat * 2 ^ 64 + (s.readU64 (terms + 0)).toNat) * trial.toNat
        ≤ (s.readU64 (terms + 32)).toNat * 2 ^ 128 + (s.readU64 (terms + 24)).toNat * 2 ^ 64
          + (s.readU64 (terms + 16)).toNat)) s := by
  show SvmStep.ok _ s = _
  congr 1
  generalize s.readU64 (terms + 8) = dH
  generalize s.readU64 (terms + 0) = dL
  generalize s.readU64 (terms + 32) = nH
  generalize s.readU64 (terms + 24) = nM
  generalize s.readU64 (terms + 16) = nL
  have e1 := product_exact dL trial
  have e2 := product_exact dH trial
  have b1 := (productHigh dL trial).toNat_lt
  have b2 := (dH * trial).toNat_lt
  have b3 := (dL * trial).toNat_lt
  have b4 := nM.toNat_lt
  have b5 := nL.toNat_lt
  have top : (productHigh dH trial).toNat ≤ 2 ^ 64 - 2 := by
    have t := dH.toNat_lt
    have u := trial.toNat_lt
    have : dH.toNat * trial.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have split : (dH.toNat * 2 ^ 64 + dL.toNat) * trial.toNat = dH.toNat * trial.toNat * 2 ^ 64 + dL.toNat * trial.toNat := by
    rw [Nat.add_mul]; congr 1; ac_rfl
  rw [split, ← e1, ← e2, Bool.eq_iff_iff]
  simp only [wideLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_add]
  generalize (productHigh dL trial).toNat = p1 at *
  generalize (productHigh dH trial).toNat = p2 at *
  generalize (dH * trial).toNat = q2 at *
  generalize (dL * trial).toNat = q1 at *
  generalize nH.toNat = n2 at *
  generalize nM.toNat = n1 at *
  generalize nL.toNat = n0 at *
  by_cases c : (q2 + p1) % 2 ^ 64 < p1
  · simp only [c, ite_true, UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega : p2 + 1 < 2 ^ 64)]
    omega
  · simp only [c, ite_false, UInt64.toNat_zero, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega : p2 < 2 ^ 64)]
    omega

/-- The search returns the largest value of its range that fits, and leaves the state alone. -/
theorem search_exact (terms : UInt64) (s : SvmState) (D N : Nat)
    (hD : D = (s.readU64 (terms + 8)).toNat * 2 ^ 64 + (s.readU64 (terms + 0)).toNat)
    (hN : N = (s.readU64 (terms + 32)).toNat * 2 ^ 128 + (s.readU64 (terms + 24)).toNat * 2 ^ 64
      + (s.readU64 (terms + 16)).toNat) :
    ∀ (n : Nat) (low high : UInt64), high.toNat - low.toNat = n → low.toNat ≤ high.toNat → D * low.toNat ≤ N →
      ∃ q : UInt64, searchQuotient terms low high s = .ok q s ∧ q.toNat ≤ high.toNat ∧ D * q.toNat ≤ N
        ∧ (q.toNat = high.toNat ∨ N < D * (q.toNat + 1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro low high hn hle fit
    by_cases h : low < high
    · have up := search_up h
      have down := search_down h
      have hl : low.toNat < high.toNat := h
      have hg : (high - low).toNat = high.toNat - low.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)
      have hd : ((high - low) / 2).toNat = (high.toNat - low.toNat) / 2 := by rw [UInt64.toNat_div, hg]; rfl
      have ht : (high - (high - low) / 2).toNat = high.toNat - (high.toNat - low.toNat) / 2 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hd]
      have unfolded : searchQuotient terms low high s =
          (match productFits terms (high - (high - low) / 2) s with
            | .ok b t => (if b = true then searchQuotient terms (high - (high - low) / 2) high
                else searchQuotient terms low (high - (high - low) / 2 - 1)) t
            | .err e t => .err e t) := by
        rw [searchQuotient]
        simp only [h, dite_true]
        rfl
      rw [unfolded, fits_exact, ← hD, ← hN]
      simp only [decide_eq_true_eq]
      generalize hT : high - (high - low) / 2 = trial at *
      by_cases f : D * trial.toNat ≤ N
      · simp only [f, ite_true]
        exact ih _ (by omega) trial high rfl (by omega) f
      · simp only [f, ite_false]
        have hm : (trial - 1).toNat = trial.toNat - 1 :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _; omega))
        obtain ⟨q, r, b, c, e⟩ := ih _ (by omega) low (trial - 1) rfl (by omega) fit
        refine ⟨q, r, by omega, c, Or.inr ?_⟩
        rcases e with e | e
        · rw [e, hm, Nat.sub_add_cancel (by omega)]
          omega
        · exact e
    · have eq : low.toNat = high.toNat := Nat.le_antisymm hle (Nat.le_of_not_lt h)
      refine ⟨low, ?_, hle, fit, Or.inl eq⟩
      rw [searchQuotient]
      simp only [h, dite_false]
      rfl

theorem quotient_of_search {D N q x : Nat} (hD : 0 < D) (le : q ≤ x) (fit : D * q ≤ N) (last : q = x ∨ N < D * (q + 1)) :
    q = min x (N / D) := by
  have a : q ≤ N / D := by rw [Nat.le_div_iff_mul_le hD, Nat.mul_comm]; exact fit
  rcases last with e | l
  · omega
  · have b : N / D < q + 1 := by rw [Nat.div_lt_iff_lt_mul hD, Nat.mul_comm]; exact l
    omega

theorem word_apart (t : SvmState) (p i j v : UInt64) (room : p.toNat + 40 < 2 ^ 64)
    (hi : i.toNat ≤ 32) (hj : j.toNat ≤ 32) (apart : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (t.writeU64 (p + i) v).readU64 (p + j) = t.readU64 (p + j) := by
  have at_ (k : UInt64) (hk : k.toNat ≤ 32) : (p + k).toNat = p.toNat + k.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have end_ (k : UInt64) (hk : k.toNat ≤ 32) : (p + k + 8).toNat = p.toNat + k.toNat + 8 := by
    rw [UInt64.toNat_add, at_ k hk]
    exact Nat.mod_eq_of_lt (by change p.toNat + k.toNat + 8 < _; omega)
  apply SvmState.readU64_writeU64_disjoint
  · simp only [UInt64.le_iff_toNat_le, at_ i hi, at_ j hj]
    rw [end_ i hi, end_ j hj]
    omega
  · rw [UInt64.le_iff_toNat_le, at_ i hi]; change _ ≤ 2 ^ 64 - 9; omega
  · rw [UInt64.le_iff_toNat_le, at_ j hj]; change _ ≤ 2 ^ 64 - 9; omega

theorem wide_le_exact (aH aL bH bL : UInt64) :
    wideLe aH aL bH bL = decide (aH.toNat * 2 ^ 64 + aL.toNat ≤ bH.toNat * 2 ^ 64 + bL.toNat) := by
  have h1 := aL.toNat_lt
  have h2 := bL.toNat_lt
  rw [Bool.eq_iff_iff]
  simp only [wideLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  omega

/-- The numerator as the program stores it: three words of `x x (Q x T)`. -/
theorem numerator_exact (x rH rL middle : UInt64) (hm : middle = x * rH + productHigh x rL) :
    (productHigh x rH + (if middle < productHigh x rL then 1 else 0)).toNat * 2 ^ 128 + middle.toNat * 2 ^ 64 + (x * rL).toNat
      = x.toNat * (rH.toNat * 2 ^ 64 + rL.toNat) := by
  have e1 := product_exact x rL
  have e2 := product_exact x rH
  have b1 := (productHigh x rL).toNat_lt
  have b2 := (x * rH).toNat_lt
  have top : (productHigh x rH).toNat ≤ 2 ^ 64 - 2 := by
    have t := x.toNat_lt
    have u := rH.toNat_lt
    have : x.toNat * rH.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [Nat.mul_add, ← Nat.mul_assoc, ← e1, ← e2]
  have hn : middle.toNat = ((x * rH).toNat + (productHigh x rL).toNat) % 2 ^ 64 := by rw [hm]; exact UInt64.toNat_add _ _
  clear e1 e2 hm
  have c : (middle < productHigh x rL) = (middle.toNat < (productHigh x rL).toNat) := rfl
  have h : (productHigh x rH + (if middle < productHigh x rL then 1 else 0)).toNat
      = (productHigh x rH).toNat + (if middle.toNat < (productHigh x rL).toNat then 1 else 0) := by
    simp only [c]
    split
    · rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change _ + 1 < _; omega)
    · simp
  rw [h]
  generalize (productHigh x rL).toNat = p1 at *
  generalize (productHigh x rH).toNat = p2 at *
  generalize (x * rH).toNat = q2 at *
  generalize (x * rL).toNat = q1 at *
  generalize middle.toNat = m at *
  split <;> omega

/-- **TH-20.** `payableShares` succeeds and returns `min(x, floor(x x Q x T / (A x E)))`, and `x` for
    a pool without equity. Assumed: some ordinary shares exist, and 40 bytes of stack are left. -/
theorem payable_exact (x A T E Q : UInt64) (s : SvmState) (hA : 0 < A.toNat) (room : 40 ≤ s.stackSp.toNat) :
    ∃ r t, payableShares x A T E Q s = .ok r t ∧ r.toNat = payable x.toNat A.toNat T.toNat E.toNat Q.toNat := by
  have al : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hp : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr room)
  have sl := s.stackSp.toNat_lt
  have hroom : (s.stackSp - 40).toNat + 40 < 2 ^ 64 := by omega
  have den := product_exact A E
  have ratio := product_exact Q T
  let p := s.stackSp - 40
  let c := productHigh x (Q * T)
  let m := x * productHigh Q T + c
  let u := (((({ s with stackSp := p }.writeU64 (p + 0) (A * E)).writeU64 (p + 8) (productHigh A E)).writeU64 (p + 16)
    (x * (Q * T))).writeU64 (p + 24) m).writeU64 (p + 32) (productHigh x (productHigh Q T) + (if m < c then 1 else 0))
  have body : payableShares x A T E Q s =
      if (E == 0) = true then .ok x { s with stackSp := p }
      else if wideLe (productHigh A E) (A * E) (productHigh Q T) (Q * T) = true then .ok x { s with stackSp := p }
      else if (productHigh A E == 0) = true then .ok (quotient x (Q * T) (A * E)) { s with stackSp := p }
      else searchQuotient p 0 x u := by
    unfold payableShares
    simp only [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc, al]
    split
    · rfl
    split
    · rfl
    split <;> rfl
  by_cases hE : E = 0
  · refine ⟨x, { s with stackSp := p }, ?_, ?_⟩
    · rw [body]; simp [hE]
    · subst hE; simp [payable]
  have hE' : E.toNat ≠ 0 := fun h => hE ((zero_iff E).mpr h)
  have hD : 0 < A.toNat * E.toNat := Nat.mul_pos hA (Nat.pos_of_ne_zero hE')
  have hEb : (E == 0) = false := beq_eq_false_iff_ne.mpr hE
  by_cases hw : wideLe (productHigh A E) (A * E) (productHigh Q T) (Q * T) = true
  · refine ⟨x, { s with stackSp := p }, ?_, ?_⟩
    · rw [body]; simp only [hEb, Bool.false_eq_true, ite_false, hw, ite_true]
    · rw [wide_le_exact, decide_eq_true_eq, den, ratio] at hw
      have : x.toNat ≤ x.toNat * Q.toNat * T.toNat / (A.toNat * E.toNat) := by
        rw [Nat.le_div_iff_mul_le hD, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hw
      simp only [payable, hE', ite_false]
      omega
  have hlt : Q.toNat * T.toNat < A.toNat * E.toNat := by
    rw [wide_le_exact, decide_eq_true_eq, den, ratio] at hw
    omega
  by_cases hz : productHigh A E = 0
  · have dl : (A * E).toNat = A.toNat * E.toNat := by rw [← den, hz]; simp
    have rl : (Q * T).toNat = Q.toNat * T.toNat := by
      have := (Q * T).toNat_lt
      have := (A * E).toNat_lt
      omega
    have small : x.toNat * (Q.toNat * T.toNat) / (A.toNat * E.toNat) ≤ x.toNat := by
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    refine ⟨quotient x (Q * T) (A * E), { s with stackSp := p }, ?_, ?_⟩
    · rw [body]
      have hzb : (productHigh A E == 0) = true := beq_iff_eq.mpr hz
      simp only [hEb, Bool.false_eq_true, ite_false, hw, hzb, ite_true]
    · have xl := x.toNat_lt
      rw [quotient_exact _ _ _ (by omega) (by rw [dl, rl]; omega), dl, rl]
      simp only [payable, hE', ite_false]
      rw [Nat.mul_assoc]
      omega
  · have hzb : (productHigh A E == 0) = false := beq_eq_false_iff_ne.mpr hz
    have run : payableShares x A T E Q s = searchQuotient p 0 x u := by
      rw [body]; simp only [hEb, Bool.false_eq_true, ite_false, hw, hzb]
    have r0 : u.readU64 (p + 0) = A * E := by
      simp only [u]
      rw [word_apart _ p 32 0 _ hroom (by decide) (by decide) (by decide), word_apart _ p 24 0 _ hroom (by decide) (by decide) (by decide),
        word_apart _ p 16 0 _ hroom (by decide) (by decide) (by decide), word_apart _ p 8 0 _ hroom (by decide) (by decide) (by decide),
        SvmState.readU64_writeU64_same]
    have r1 : u.readU64 (p + 8) = productHigh A E := by
      simp only [u]
      rw [word_apart _ p 32 8 _ hroom (by decide) (by decide) (by decide), word_apart _ p 24 8 _ hroom (by decide) (by decide) (by decide),
        word_apart _ p 16 8 _ hroom (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    have r2 : u.readU64 (p + 16) = x * (Q * T) := by
      simp only [u]
      rw [word_apart _ p 32 16 _ hroom (by decide) (by decide) (by decide), word_apart _ p 24 16 _ hroom (by decide) (by decide) (by decide),
        SvmState.readU64_writeU64_same]
    have r3 : u.readU64 (p + 24) = m := by
      simp only [u]
      rw [word_apart _ p 32 24 _ hroom (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    have r4 : u.readU64 (p + 32) = productHigh x (productHigh Q T) + (if m < c then 1 else 0) := by
      simp only [u]
      rw [SvmState.readU64_writeU64_same]
    have num := numerator_exact x (productHigh Q T) (Q * T) m rfl
    rw [ratio] at num
    obtain ⟨q, ok, le, fit, last⟩ := search_exact p u (A.toNat * E.toNat) (x.toNat * (Q.toNat * T.toNat))
      (by rw [r1, r0]; exact den.symm) (by rw [r4, r3, r2]; exact num.symm) x.toNat 0 x (by simp) (by simp) (by simp)
    refine ⟨q, u, by rw [run]; exact ok, ?_⟩
    rw [quotient_of_search hD le fit last]
    simp only [payable, hE', ite_false, Nat.mul_assoc]

/-! ### Policy values as numbers -/

theorem reserve_mult : Policy.LP_RESERVE_MULT = 5 := rfl
theorem profit_share_den : PROFIT_SHARE_DEN = 20 := by decide
theorem fee_share : LP_FEE_DEN = 5 ∧ LP_FEE_NUM = 4 ∧ Policy.LP_FEE_SHARE_BPS = 8000 := by decide
theorem request_slots : Policy.LP_CANCEL_MIN_SLOTS = 286 ∧ Policy.LP_RETURN_SLOTS = 3429 ∧ Policy.LP_OUTAGE_SLOTS = 3429
    ∧ Policy.LP_EXPIRY_SLOTS = 411429 ∧ Policy.LP_SETTLE_MAX_AGE_SLOTS = 286 := by decide

/-! ### Deposit -/

theorem available_exact (F E I : UInt64) : (availableQuote F E I).toNat = available F.toNat E.toNat I.toNat := by
  have e5 : (E / 5).toNat = E.toNat / 5 := UInt64.toNat_div _ _
  by_cases h : I > E / 5
  · have h' : I.toNat > E.toNat / 5 := by rw [← e5]; exact h
    simp [availableQuote, available, reserve_mult, h, h']
  · have h' : ¬ I.toNat > E.toNat / 5 := by rw [← e5]; exact h
    have el := E.toNat_lt
    have m5 : (5 * I).toNat = 5 * I.toNat := by
      rw [UInt64.toNat_mul]; change 5 * I.toNat % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    have sub : (E - 5 * I).toNat = E.toNat - 5 * I.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), m5]
    simp only [availableQuote, available, reserve_mult, h, h', ite_false]
    by_cases l : F ≤ E - 5 * I
    · have l' := UInt64.le_iff_toNat_le.mp l
      simp only [UInt64.min_def, l, ite_true]; omega
    · have l' : ¬ F.toNat ≤ (E - 5 * I).toNat := fun z => l (UInt64.le_iff_toNat_le.mpr z)
      simp only [UInt64.min_def, l, ite_false]; omega

/-- **TH-23, deposit.** `mintedShares` is the rule of 11.2 in natural numbers. Zero means that the
    whole amount goes back; that includes every result that does not fit 64 bits. -/
theorem minted_exact (amount minOut T base R : UInt64) :
    (mintedShares amount minOut T base R).toNat = minted amount.toNat minOut.toNat T.toNat base.toNat R.toNat := by
  have bl := base.toNat_lt
  have tl := T.toNat_lt
  by_cases hT : T = 0
  · subst hT; simp [mintedShares, minted]
  by_cases hb : base = 0
  · subst hb; simp [mintedShares, minted]
  have hT' : T.toNat ≠ 0 := fun h => hT ((zero_iff T).mpr h)
  have hb' : base.toNat ≠ 0 := fun h => hb ((zero_iff base).mpr h)
  have h0 : (T == 0 || base == 0) = false := by simp [hT, hb]
  have e20 : (base / 20).toNat = base.toNat / 20 := UInt64.toNat_div _ _
  unfold mintedShares minted
  simp only [profit_share_den, h0, Bool.false_eq_true, ite_false, hT', hb', false_or]
  by_cases hR : R > base / 20
  · have : base.toNat < 20 * R.toNat := by have : R.toNat > base.toNat / 20 := by rw [← e20]; exact hR
                                           omega
    simp [hR, this]
  have hR' : ¬ base.toNat < 20 * R.toNat := by
    have : ¬ R.toNat > base.toNat / 20 := by rw [← e20]; exact hR
    omega
  have ex := product_exact amount T
  have hpos := Nat.pos_of_ne_zero hb'
  simp only [hR, ite_false, hR', false_or]
  by_cases hh : productHigh amount T ≥ base
  · have ge : base.toNat ≤ (productHigh amount T).toNat := UInt64.le_iff_toNat_le.mp hh
    have big : 2 ^ 64 ≤ amount.toNat * T.toNat / base.toNat := by
      rw [Nat.le_div_iff_mul_le hpos, ← ex, Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right _ ge) (Nat.le_add_right _ _)
    have : 2 ^ 64 ≤ T.toNat + amount.toNat * T.toNat / base.toNat := by omega
    simp [hh, this]
  have lt : (productHigh amount T).toNat < base.toNat := Nat.lt_of_not_le fun h => hh (UInt64.le_iff_toNat_le.mpr h)
  have small : amount.toNat * T.toNat / base.toNat < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← ex]
    have := (amount * T).toNat_lt
    have := Nat.mul_le_mul_right (2 ^ 64) lt
    omega
  have q := quotient_exact amount T base hpos small
  have room : (0xffffffffffffffff - T).toNat = 2 ^ 64 - 1 - T.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change _ ≤ 2 ^ 64 - 1; omega))
  simp only [hh, ite_false, Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, GT.gt, room, q]
  generalize amount.toNat * T.toNat / base.toNat = m at *
  by_cases c : m < minOut.toNat ∨ 2 ^ 64 - 1 - T.toNat < m
  · have c' : 2 ^ 64 ≤ T.toNat + m ∨ m < minOut.toNat := by omega
    simp [c, c']
  · have c' : ¬ (2 ^ 64 ≤ T.toNat + m ∨ m < minOut.toNat) := by omega
    simp [c, c', q]

/-- **TH-23, deposit.** The same with the guards of the program for `E + R + B`. -/
theorem deposit_exact (amount minOut T E R B : UInt64) :
    (depositShares amount minOut T E R B).toNat
      = mintedAt amount.toNat minOut.toNat T.toNat E.toNat R.toNat B.toNat := by
  have el := E.toNat_lt
  have rl := R.toNat_lt
  have bl := B.toNat_lt
  have sum : (E + R).toNat = (E.toNat + R.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  unfold depositShares mintedAt
  by_cases c : 2 ^ 64 ≤ E.toNat + R.toNat
  · have w : E + R < E := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
    have c' : 2 ^ 64 ≤ E.toNat + R.toNat + B.toNat := by omega
    simp [w, c']
  have w : ¬ E + R < E := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
  have ps : (E + R).toNat = E.toNat + R.toNat := by rw [sum, Nat.mod_eq_of_lt (by omega)]
  have sum2 : (E + R + B).toNat = (E.toNat + R.toNat + B.toNat) % 2 ^ 64 := by rw [UInt64.toNat_add, ps]
  simp only [w, ite_false]
  by_cases d : 2 ^ 64 ≤ E.toNat + R.toNat + B.toNat
  · have v : E + R + B < E + R := by rw [UInt64.lt_iff_toNat_lt, sum2, ps]; omega
    simp [v, d]
  · have v : ¬ E + R + B < E + R := by rw [UInt64.lt_iff_toNat_lt, sum2, ps]; omega
    simp only [v, d, ite_false]
    rw [minted_exact, sum2, Nat.mod_eq_of_lt (by omega)]

theorem mintedAt_some {amount minOut T E R B : Nat} (h : mintedAt amount minOut T E R B ≠ 0) :
    E + R + B < 2 ^ 64 ∧ mintedAt amount minOut T E R B = minted amount minOut T (E + R + B) R := by
  unfold mintedAt at *
  split at h
  · exact absurd rfl h
  · rename_i c; exact ⟨by omega, by simp [c]⟩

theorem minted_bounds {amount minOut T base R : Nat} (h : minted amount minOut T base R ≠ 0) :
    0 < T ∧ 0 < base ∧ 20 * R ≤ base ∧ T + minted amount minOut T base R < 2 ^ 64
      ∧ minOut ≤ minted amount minOut T base R ∧ minted amount minOut T base R * base ≤ amount * T := by
  unfold minted at *
  split at h
  · exact absurd rfl h
  · rename_i n
    have d := Nat.div_mul_le_self (amount * T) base
    simp only [n, ite_false]
    omega

/-- A deposit never costs more than its amount, never nothing, and never dilutes: the pool's value
    per share does not fall. -/
theorem cost_bounds {amount minOut T base R : Nat} (h : minted amount minOut T base R ≠ 0) :
    costOf (minted amount minOut T base R) base T ≤ amount ∧ 0 < costOf (minted amount minOut T base R) base T
      ∧ minted amount minOut T base R * base ≤ costOf (minted amount minOut T base R) base T * T := by
  obtain ⟨hT, hb, _, _, _, le⟩ := minted_bounds h
  have pos : 0 < minted amount minOut T base R * base := Nat.mul_pos (Nat.pos_of_ne_zero h) hb
  unfold costOf
  generalize minted amount minOut T base R * base = v at *
  have dm := Nat.div_add_mod (v + T - 1) T
  have ml := Nat.mod_lt (v + T - 1) hT
  rw [Nat.mul_comm] at dm
  refine ⟨?_, Nat.div_pos (by omega) hT, by omega⟩
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hT, Nat.succ_mul]
  omega

theorem cost_exact (amount minOut T base R : UInt64) (h : mintedShares amount minOut T base R ≠ 0) :
    (depositCost (mintedShares amount minOut T base R) base T).toNat
      = costOf (mintedShares amount minOut T base R).toNat base.toNat T.toNat := by
  have h' : minted amount.toNat minOut.toNat T.toNat base.toNat R.toNat ≠ 0 := by
    rw [← minted_exact]; exact fun z => h ((zero_iff _).mpr z)
  obtain ⟨hT, _, _, _, _, le⟩ := minted_bounds h'
  have al := amount.toNat_lt
  unfold depositCost costOf
  apply quotient_up_exact _ _ _ hT
  rw [minted_exact]
  exact Nat.le_trans le (Nat.mul_le_mul_right _ (by omega))

/-! ### Redemption -/

theorem payable_le (x A T E Q : Nat) : payable x A T E Q ≤ x := by
  unfold payable
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

theorem floor_share_le {x T : Nat} (v : Nat) (h : x ≤ T) : x * v / T ≤ v := by
  rcases Nat.eq_zero_or_pos T with z | p
  · subst z; simp
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

/-- `shareOf` is exact for every part of a whole. -/
theorem share_exact (x v T : UInt64) (hT : 0 < T.toNat) (h : x.toNat ≤ T.toNat) :
    (shareOf x v T).toNat = x.toNat * v.toNat / T.toNat := by
  have := floor_share_le v.toNat h
  have := v.toNat_lt
  exact quotient_exact _ _ _ hT (by omega)

/-- **TH-21, first sentence.** The payment of a redemption is at most the available quote. -/
theorem payment_le_available (x A T E Q : Nat) (hx : x ≤ A) : payable x A T E Q * E / T ≤ Q := by
  rcases Nat.eq_zero_or_pos T with z | hT
  · subst z; simp
  rcases Nat.eq_zero_or_pos E with z | hE
  · subst z; simp
  rcases Nat.eq_zero_or_pos A with z | hA
  · have := payable_le x A T E Q
    have : payable x A T E Q = 0 := by omega
    simp [this]
  have p : payable x A T E Q ≤ x * Q * T / (A * E) := by
    unfold payable
    simp only [Nat.pos_iff_ne_zero.mp hE, ite_false]
    exact Nat.min_le_right _ _
  have a := Nat.le_trans (Nat.mul_le_mul_right (A * E) p) (Nat.div_mul_le_self _ _)
  have b : A * (payable x A T E Q * E) ≤ A * (T * Q) := by
    calc A * (payable x A T E Q * E) = payable x A T E Q * (A * E) := by ac_rfl
      _ ≤ x * Q * T := a
      _ ≤ A * Q * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)
      _ = A * (T * Q) := by ac_rfl
  exact Nat.div_le_of_le_mul (Nat.le_of_mul_le_mul_left b hA)

theorem no_quote_no_payment (x A T E : Nat) (hx : x ≤ A) : payable x A T E 0 * E / T = 0 :=
  Nat.le_zero.mp (payment_le_available x A T E 0 hx)

/-- A redemption that is not returned gives up at most `maxForfeit`, pays at least `minOut`, and
    locks nothing against flag bit 2. -/
theorem executed_redemption (pay lock forfeit minOut maxForfeit flags : UInt64)
    (h : redemptionReturns pay lock forfeit minOut maxForfeit flags = false) :
    forfeit ≤ maxForfeit ∧ minOut ≤ pay ∧ (pay = 0 → flags &&& 1 ≠ 0) ∧ (lock ≠ 0 → flags &&& 4 = 0) := by
  simp only [redemptionReturns, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.not_lt, GT.gt,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  exact ⟨c, a, fun z => b.resolve_left (fun n => n z), fun z => d.resolve_left z⟩

/-- The unpaid gain a redemption gives up is the difference of the two shares the program computes. -/
theorem forfeit_exact (paid E R T : UInt64) (hT : 0 < T.toNat) (h : paid.toNat ≤ T.toNat) (fits : E.toNat + R.toNat < 2 ^ 64) :
    (forfeitOf paid E R T).toNat
      = paid.toNat * (E.toNat + R.toNat) / T.toNat - paid.toNat * E.toNat / T.toNat := by
  have sum : (E + R).toNat = E.toNat + R.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have w : ¬ E + R < E := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
  have mono : paid.toNat * E.toNat / T.toNat ≤ paid.toNat * (E.toNat + R.toNat) / T.toNat :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have a := share_exact paid (E + R) T hT h
  have b := share_exact paid E T hT h
  rw [sum] at a
  unfold forfeitOf
  simp only [w, ite_false]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [a, b]; exact mono)), a, b]

/-! ### Lots -/

theorem lot_exact (start lock total quote : UInt64) (inside : lotInside start lock total = true) (hT : 0 < total.toNat) :
    (lotPayment start lock total quote).toNat = lotDue start.toNat lock.toNat total.toNat quote.toNat := by
  simp only [lotInside, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at inside
  obtain ⟨a, b⟩ := inside
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a)] at b
  have tl := total.toNat_lt
  have sum : (start + lock).toNat = start.toNat + lock.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have ql := quote.toNat_lt
  have f (k : Nat) (hk : k ≤ total.toNat) : quote.toNat * k / total.toNat ≤ quote.toNat := by
    rw [Nat.mul_comm]; exact floor_share_le _ hk
  have h1 := f (start.toNat + lock.toNat) (by omega)
  have h2 := f start.toNat (by omega)
  have q1 := quotient_exact quote (start + lock) total hT (by rw [sum]; omega)
  have q2 := quotient_exact quote start total hT (by omega)
  have mono : quote.toNat * start.toNat / total.toNat ≤ quote.toNat * (start.toNat + lock.toNat) / total.toNat :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rw [sum] at q1
  unfold lotPayment lotDue
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [q1, q2]; exact mono)), q1, q2]

/-! ### TH-22: the fee split -/

theorem split_formula (W c : Nat) :
    W / 5 * 4 + (W % 5 * 8000 + c) / 10000 = lpPart W c ∧ (W % 5 * 8000 + c) % 10000 = carryOf W c := by
  have e : W * 8000 + c = W % 5 * 8000 + c + 10000 * (W / 5 * 4) := by omega
  unfold lpPart carryOf
  rw [e, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
  exact ⟨by omega, rfl⟩

theorem lp_le_income (W c : Nat) (hc : c < 10000) : lpPart W c ≤ W := by unfold lpPart; omega

/-- **TH-22.** The words of the program are the formula of 11.6, at every income. -/
theorem fee_split_exact (W c : UInt64) (hc : c.toNat < 10000) :
    (lpFee W c).toNat = lpPart W.toNat c.toNat ∧ (nextCarry W c).toNat = carryOf W.toNat c.toNat
      ∧ (nextCarry W c).toNat < 10000 ∧ (treasuryFee W c).toNat = W.toNat - lpPart W.toNat c.toNat := by
  have wl := W.toNat_lt
  have m : (W % 5).toNat = W.toNat % 5 := UInt64.toNat_mod _ _
  have t : (feeTail W c).toNat = W.toNat % 5 * 8000 + c.toNat := by
    unfold feeTail
    rw [fee_share.1, fee_share.2.2]
    rw [UInt64.toNat_add, UInt64.toNat_mul, m]
    change (W.toNat % 5 * 8000 % 2 ^ 64 + c.toNat) % 2 ^ 64 = _
    omega
  have f := split_formula W.toNat c.toNat
  have le := lp_le_income W.toNat c.toNat hc
  have l : (lpFee W c).toNat = lpPart W.toNat c.toNat := by
    unfold lpFee
    rw [fee_share.1, fee_share.2.1]
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_div, t]
    change (W.toNat / 5 * 4 % 2 ^ 64 + (W.toNat % 5 * 8000 + c.toNat) / 10000) % 2 ^ 64 = _
    omega
  have n : (nextCarry W c).toNat = carryOf W.toNat c.toNat := by
    unfold nextCarry
    rw [UInt64.toNat_mod, t]
    exact f.2
  refine ⟨l, n, by rw [n]; exact Nat.mod_lt _ (by decide), ?_⟩
  unfold treasuryFee
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [l]; exact le)), l]

/-- LP part and carry after a sequence of settlements. -/
def settleAll : List Nat → Nat → Nat × Nat
  | [], c => (0, c)
  | W :: rest, c => (lpPart W c + (settleAll rest (carryOf W c)).1, (settleAll rest (carryOf W c)).2)

/-- Every partition of the same fee income gives the same LP part and the same carry. -/
theorem partition_invariant (l : List Nat) (c : Nat) (hc : c < 10000) :
    settleAll l c = (lpPart l.sum c, carryOf l.sum c) := by
  induction l generalizing c with
  | nil => simp only [settleAll, lpPart, carryOf, List.sum_nil, Prod.mk.injEq]; omega
  | cons W rest ih =>
    simp only [settleAll, ih _ (Nat.mod_lt _ (by decide) : carryOf W c < 10000), List.sum_cons, lpPart, carryOf, Prod.mk.injEq]
    omega

/-- **TH-22.** `raise` asks `heldFits` before it adds: the sum fits exactly when it is below 2^64. -/
theorem held_exact (held x : UInt64) : heldFits held x = decide (held.toNat + x.toNat < 2 ^ 64) := by
  have h := held.toNat_lt
  rw [Bool.eq_iff_iff]
  simp only [heldFits, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change _ ≤ 2 ^ 64 - 1; omega))]
  change _ ≤ 2 ^ 64 - 1 - _ ↔ _
  omega

/-! ### Rules (11.2, 11.3, 11.5) -/

theorem age_exact {slot last : UInt64} (h : last.toNat ≤ slot.toNat) : (slot - last).toNat = slot.toNat - last.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem quiet_exact (slot last : UInt64) : quietSince slot last = true ↔ last.toNat + 3429 ≤ slot.toNat := by
  have n : (3429 : UInt64).toNat = 3429 := rfl
  simp only [quietSince, request_slots.2.2.1, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, n]
  by_cases h : last.toNat ≤ slot.toNat
  · rw [age_exact h]; omega
  · omega

/-- An outage is exactly 3,429 slots without an accepted or adopted round and without a candidate. -/
theorem outage_exact (hasHistory slot posted armed cand : UInt64) :
    outage hasHistory slot posted armed cand = true ↔
      hasHistory = 1 ∧ posted.toNat + 3429 ≤ slot.toNat ∧ (armed = 0 ∨ cand.toNat + 3429 ≤ slot.toNat) := by
  simp only [outage, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, quiet_exact, and_assoc]

/-- The table of 11.3. -/
theorem cancel_permitted (active qualifies interrupted owner armed : Bool) (age : UInt64) :
    cancelCode active qualifies interrupted owner armed age = 0 ↔
      (active = false ∧ owner = true) ∨ (active = true ∧ qualifies = false ∧
        (3429 ≤ age.toNat ∨ (286 ≤ age.toNat ∧ owner = true ∧ armed = false))) ∨
      (active = true ∧ qualifies = true ∧ owner = true ∧ (411429 ≤ age.toNat ∨ (interrupted = true ∧ 3429 ≤ age.toNat))) := by
  have a : age < 286 ↔ age.toNat < 286 := UInt64.lt_iff_toNat_lt
  have b : age < 3429 ↔ age.toNat < 3429 := UInt64.lt_iff_toNat_lt
  have c : age ≥ 3429 ↔ 3429 ≤ age.toNat := UInt64.le_iff_toNat_le
  have d : age ≥ 411429 ↔ 411429 ≤ age.toNat := UInt64.le_iff_toNat_le
  unfold cancelCode
  simp only [request_slots, a, b, c, d]
  cases active <;> cases qualifies <;> cases interrupted <;> cases owner <;> cases armed <;>
    by_cases h : age.toNat < 286 <;> by_cases k : age.toNat < 3429 <;> by_cases x : 411429 ≤ age.toNat <;>
    by_cases l : 3429 ≤ age.toNat <;> by_cases m : 286 ≤ age.toNat <;>
    first
      | (exfalso; omega)
      | simp [h, k, x, l, m, errOwnerOnly, errTooEarly, errArmed, errRoundExists]

/-- **TH-23.** The built check of a cancellation is rows C1 to C7 of the decision table of 11.3. Its
    outage is conditions 2 to 4 together, of which `cancelCode` judges the age itself. -/
theorem cancel_is_table (active qCancel quiet owner armed : Bool) (age : UInt64) :
    (cancelCode active qCancel quiet owner armed age).toNat =
      LpTable.cancel active qCancel (quiet && decide (3429 ≤ age.toNat)) owner armed age.toNat := by
  have a : age < 286 ↔ age.toNat < 286 := UInt64.lt_iff_toNat_lt
  have b : age < 3429 ↔ age.toNat < 3429 := UInt64.lt_iff_toNat_lt
  have c : age ≥ 3429 ↔ 3429 ≤ age.toNat := UInt64.le_iff_toNat_le
  have d : age ≥ 411429 ↔ 411429 ≤ age.toNat := UInt64.le_iff_toNat_le
  unfold cancelCode LpTable.cancel
  simp only [request_slots, a, b, c, d]
  cases active <;> cases qCancel <;> cases quiet <;> cases owner <;> cases armed <;>
    by_cases h : age.toNat < 286 <;> by_cases k : age.toNat < 3429 <;> by_cases l : 3429 ≤ age.toNat <;>
    by_cases x : 411429 ≤ age.toNat <;>
    simp [h, k, l, x, errOwnerOnly, errTooEarly, errArmed, errRoundExists] <;> omega

/-- **TH-23.** No state permits a cancellation and an execution at a price. A round in the price
    account qualifies for a cancellation too, and an outage leaves no usable evidence
    (`outage_has_no_evidence`). -/
theorem never_both (active qExecute qCancel outage usable owner armed : Bool) (age : Nat)
    (implies : qExecute = true → qCancel = true) (dead : outage = true → usable = false)
    (priced : LpTable.execute active qExecute usable age = .priced) :
    LpTable.cancel active qCancel outage owner armed age = 1435 := by
  unfold LpTable.execute at priced
  unfold LpTable.cancel
  cases active <;> cases qExecute <;> cases qCancel <;> cases outage <;> cases usable <;>
    by_cases x : 411429 ≤ age <;> simp_all <;> intro late <;> omega

/-- **TH-23.** As long as an execution prices the request and rounds arrive, a request with a
    qualifying round cannot be cancelled by anybody. -/
theorem qualified_is_final (owner armed : Bool) (age : UInt64) (priced : executesPriced true age = true) :
    cancelCode true true false owner armed age = 1435 := by
  have n : ¬ age ≥ 411429 := by
    simp only [executesPriced, request_slots, Bool.true_and, decide_eq_true_eq] at priced
    exact UInt64.not_le.mpr priced
  simp [cancelCode, request_slots, n, errRoundExists]

/-- **TH-23.** In an outage no evidence is usable: every round the price account can show was signed no
    later than the reference's slot, and usable evidence is at most 286 slots old. Execution and the
    owner's cancellation are never available together. -/
theorem outage_has_no_evidence (hasHistory slot posted armed cand signed : UInt64)
    (h : outage hasHistory slot posted armed cand = true) (s : signed.toNat ≤ posted.toNat) : 286 < slot.toNat - signed.toNat := by
  have := (outage_exact _ _ _ _ _).mp h
  omega

/-- The second test of a cancellation asks exactly what `Publish` of the FEED asks. -/
theorem showable_as_published (refPrice refUnit poolUnit : UInt64) :
    showable refPrice refUnit poolUnit = PerpUpG0003.Feed.publishable refPrice (poolUnit - refUnit) := by
  unfold showable PerpUpG0003.Feed.publishable
  by_cases h : poolUnit - refUnit ≤ 8
  · generalize poolUnit - refUnit = d at *
    have cases_ : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by
      have h' := UInt64.le_iff_toNat_le.mp h
      change d.toNat ≤ 8 at h'
      simp only [← UInt64.toNat_inj]
      change d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 ∨ d.toNat = 3 ∨ d.toNat = 4 ∨ d.toNat = 5 ∨ d.toNat = 6 ∨ d.toNat = 7
        ∨ d.toNat = 8
      omega
    rcases cases_ with e | e | e | e | e | e | e | e | e <;> subst e <;> rfl
  · simp [h]

theorem older_exact (slot last limit : UInt64) : olderThan slot last limit = true ↔ last.toNat + limit.toNat < slot.toNat := by
  simp only [olderThan, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, GT.gt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  by_cases h : last.toNat ≤ slot.toNat
  · rw [age_exact h]; omega
  · omega

/-- `SettleLocked` in an Active market: refused while anyone could start the wind-down (1413), then
    while the last update is more than 286 slots old (1471). -/
theorem settle_active (slot last maxStaleness : UInt64) :
    settleCode 0 slot last maxStaleness = if last.toNat + maxStaleness.toNat < slot.toNat then errWindDown
      else if last.toNat + 286 < slot.toNat then errSettleStale else 0 := by
  have a := older_exact slot last maxStaleness
  have b := older_exact slot last 286
  have c : (286 : UInt64).toNat = 286 := rfl
  rw [c] at b
  simp only [settleCode, windDownOpen, request_slots, ← a, ← b]
  simp

theorem settle_permitted (status slot last maxStaleness : UInt64) :
    settleCode status slot last maxStaleness = 0 ↔
      status = 2 ∨ (status = 0 ∧ slot.toNat ≤ last.toNat + maxStaleness.toNat ∧ slot.toNat ≤ last.toNat + 286) := by
  by_cases h2 : status = 2
  · simp [settleCode, h2]
  by_cases h0 : status = 0
  · subst h0
    rw [settle_active]
    by_cases x : last.toNat + maxStaleness.toNat < slot.toNat <;> by_cases y : last.toNat + 286 < slot.toNat <;>
      simp [x, y, errWindDown, errSettleStale] <;> omega
  · simp [settleCode, h2, h0, errWindDown]

/-! ### Transition model of one pool -/

inductive Phase
  | active | windDown | resolved
  deriving DecidableEq

/-- `deposit` amounts are quote, redemption amounts shares. A receipt has `pending = false`. -/
structure Request where
  id : Nat
  owner : Nat
  deposit : Bool
  amount : Nat
  minOut : Nat
  noLock : Bool
  acceptZero : Bool
  maxForfeit : Nat
  pending : Bool
  owedQuote : Nat
  owedShares : Nat

structure Lot where
  holder : Nat
  start : Nat
  lock : Nat

structure Claim where
  holder : Nat
  due : Nat

/-- One pool with its four escrows. `income` is the fee income in Core's reward pot. `buffer` is the
    market's buffer pot while the market is not resolved, `returned` the same money from the resolution on,
    until a fee settlement takes it into the pool's capital, and `taken` what settlements took. `taken` is
    a record of the model alone. -/
structure State where
  phase : Phase
  swept : Bool
  supply : Nat
  locked : Nat
  free : Nat
  margin : Nat
  initial : Nat
  profit : Nat
  /-- The buffer of the market, which is the pool's only after resolution. A joiner pays for it. -/
  buffer : Nat
  income : Nat
  returned : Nat
  taken : Nat
  carry : Nat
  depositEscrow : Nat
  shareEscrow : Nat
  releaseEscrow : Nat
  feeEscrow : Nat
  pendingDeposit : Nat
  pendingRedeem : Nat
  owedQuote : Nat
  owedShares : Nat
  unpaid : Nat
  held : Nat
  epoch : Nat
  requests : List Request
  reserved : List Nat
  cohort : List Lot
  claims : List Claim

def State.equity (s : State) : Nat := s.free + s.margin
def State.total (s : State) : Nat := s.supply + s.locked
def State.quote (s : State) : Nat := available s.free s.equity s.initial

/-- Fee settlement: the LP part and the whole released buffer become pool capital. -/
def settleFees (s : State) : State :=
  { s with
    free := s.free + lpPart s.income s.carry + s.returned
    carry := carryOf s.income s.carry
    feeEscrow := s.feeEscrow + (s.income - lpPart s.income s.carry)
    held := s.held + (s.income - lpPart s.income s.carry)
    income := 0
    returned := 0
    taken := s.taken + s.returned }

def usesLot (r : Request) : Bool := !r.deposit && !r.noLock

/-- Ends a pending request whose result, `q` quote and `m` shares, lies in the escrows: each part is
    delivered, or stays and is recorded as owed. -/
def finish (s : State) (r : Request) (q m : Nat) (quoteOk sharesOk : Bool) : State :=
  let oq := if quoteOk then 0 else q
  let om := if sharesOk then 0 else m
  let rest := s.requests.filter (fun x => x.id != r.id)
  { s with
    depositEscrow := s.depositEscrow - (q - oq)
    shareEscrow := s.shareEscrow - (m - om)
    pendingDeposit := s.pendingDeposit - (if r.deposit then r.amount else 0)
    pendingRedeem := s.pendingRedeem - (if r.deposit then 0 else r.amount)
    owedQuote := s.owedQuote + oq
    owedShares := s.owedShares + om
    requests := if oq = 0 ∧ om = 0 then rest else { r with pending := false, owedQuote := oq, owedShares := om } :: rest
    reserved := s.reserved.filter (fun i => i != r.id) }

/-- The asset goes back unchanged. -/
def giveBack (s : State) (r : Request) (ok : Bool) : State :=
  if r.deposit then finish s r r.amount 0 ok ok else finish s r 0 r.amount ok ok

def State.counted (s : State) : Nat := if s.phase = .active then s.buffer else 0
def mintedFor (s : State) (r : Request) : Nat := mintedAt r.amount r.minOut s.total s.equity s.profit s.counted

def executeDeposit (s : State) (r : Request) (quoteOk sharesOk : Bool) : State :=
  let m := mintedFor s r
  if m = 0 then giveBack s r quoteOk
  else
    let cost := costOf m (s.equity + s.profit + s.counted) s.total
    finish { s with
      free := s.free + cost
      depositEscrow := s.depositEscrow - cost
      supply := s.supply + m
      shareEscrow := s.shareEscrow + m } r (r.amount - cost) m quoteOk sharesOk

def paidFor (s : State) (r : Request) : Nat := payable r.amount s.supply s.total s.equity s.quote
def paymentFor (s : State) (r : Request) : Nat := paidFor s r * s.equity / s.total
def forfeitFor (s : State) (r : Request) : Nat :=
  paidFor s r * (s.equity + s.profit) / s.total - paidFor s r * s.equity / s.total

def redeemReturns (s : State) (r : Request) : Bool :=
  paymentFor s r < r.minOut || (paymentFor s r == 0 && !r.acceptZero) || forfeitFor s r > r.maxForfeit
    || (r.amount - paidFor s r != 0 && r.noLock)

def executeRedemption (s : State) (r : Request) (quoteOk sharesOk : Bool) : State :=
  if redeemReturns s r then giveBack s r sharesOk
  else
    let lock := r.amount - paidFor s r
    finish { s with
      supply := s.supply - r.amount
      shareEscrow := s.shareEscrow - r.amount
      free := s.free - paymentFor s r
      depositEscrow := s.depositEscrow + paymentFor s r
      locked := s.locked + lock
      cohort := if lock = 0 then s.cohort else ⟨r.owner, s.locked, lock⟩ :: s.cohort } r (paymentFor s r) 0 quoteOk sharesOk

/-- **The lock epoch decides nothing about a redemption.** For the same pool values and request, an execution in another
    epoch ends the same, but for the epoch itself. A settlement between a request and its execution therefore sends no
    shares back by itself. -/
theorem redemption_ignores_epoch (s : State) (r : Request) (epoch : Nat) (quoteOk sharesOk : Bool) :
    executeRedemption { s with epoch := epoch } r quoteOk sharesOk =
      { executeRedemption s r quoteOk sharesOk with epoch := epoch } := by
  have same : redeemReturns { s with epoch := epoch } r = redeemReturns s r := rfl
  unfold executeRedemption
  rw [same]
  split
  · unfold giveBack finish
    split <;> rfl
  · rfl

def cohortPayment (s : State) : Nat := s.locked * s.equity / s.total

/-- One step. The last two are not steps of this program: anybody can take them with the Token program or
    with Core. A refusal is `none`. Evidence, valuation and Core's freshness are given as flags. -/
inductive Action
  /-- Trading and Core operations before the resolution; fee income only grows. -/
  | market (free margin initial profit fees buffer : Nat)
  | windDown
  | resolve
  /-- The last resolved claim: the pool is paid `claimed` of its gain and its margin is free again. What
      it holds stays: the claim adds to it. -/
  | sweep (claimed fees : Nat)
  /-- Unsolicited tokens sent to the four escrows. -/
  | donate (deposit shares release fee : Nat)
  | request (r : Request)
  | execute (id : Nat) (evidence : Bool) (age : UInt64) (quoteOk sharesOk : Bool)
  | cancel (id : Nat) (qualifies interrupted owner armed : Bool) (age : UInt64) (ok : Bool)
  | collectRequest (id caller : Nat)
  /-- `open_`: `settleCode` refuses an Active market because of the age of its last update. -/
  | settleLocked (open_ : Bool)
  | collectLocked (holder index : Nat)
  | settleFees
  | claimFees
  | redeemResolved (shares : Nat)
  | recoverOrphan
  /-- A holder burns ordinary shares with the Token program. -/
  | outsideBurn (shares : Nat)
  /-- Somebody pays quote into the portfolio of the pool, for nothing. -/
  | outsideDeposit (amount : Nat)

/-- Steps that change the supply of shares or the equity from outside the program. -/
def isOutside : Action → Bool
  | .outsideBurn _ => true
  | .outsideDeposit _ => true
  | _ => false

def find (s : State) (id : Nat) : Option Request := s.requests.find? (fun r => r.id == id)

def settleCohort (s : State) : Option State :=
  if 0 < s.locked ∧ s.locked * s.profit / s.total = 0 ∧ cohortPayment s ≤ s.quote then
    some { s with
      free := s.free - cohortPayment s
      releaseEscrow := s.releaseEscrow + cohortPayment s
      unpaid := s.unpaid + cohortPayment s
      claims := s.cohort.map (fun l => ⟨l.holder, lotDue l.start l.lock s.locked (cohortPayment s)⟩) ++ s.claims
      locked := 0
      cohort := []
      epoch := s.epoch + 1 }
  else none

def step (s : State) : Action → Option State
  | .market free margin initial profit fees buffer =>
    if s.swept = true ∨ s.phase = .resolved then none else some { s with free, margin, initial, profit, buffer, income := s.income + fees }
  | .windDown => if s.phase = .active then some { s with phase := .windDown } else none
  | .resolve =>
    if s.phase = .windDown then some { s with phase := .resolved, returned := s.returned + s.buffer, buffer := 0 } else none
  | .sweep claimed fees =>
    if s.phase = .resolved ∧ s.swept = false then
      some { s with swept := true, free := s.free + s.margin + claimed, margin := 0, initial := 0, profit := 0, income := s.income + fees }
    else none
  | .donate d m l f =>
    if s.shareEscrow + m ≤ s.supply then
      some { s with
        depositEscrow := s.depositEscrow + d
        shareEscrow := s.shareEscrow + m
        releaseEscrow := s.releaseEscrow + l
        feeEscrow := s.feeEscrow + f }
    else none
  | .request r =>
    if s.phase = .active ∧ 0 < r.amount ∧ find s r.id = none ∧ (r.deposit = false → s.shareEscrow + r.amount ≤ s.supply) then
      some { s with
        depositEscrow := s.depositEscrow + (if r.deposit then r.amount else 0)
        shareEscrow := s.shareEscrow + (if r.deposit then 0 else r.amount)
        pendingDeposit := s.pendingDeposit + (if r.deposit then r.amount else 0)
        pendingRedeem := s.pendingRedeem + (if r.deposit then 0 else r.amount)
        requests := { r with pending := true, owedQuote := 0, owedShares := 0 } :: s.requests
        reserved := if usesLot r then r.id :: s.reserved else s.reserved }
    else none
  | .execute id evidence age quoteOk sharesOk =>
    match find s id with
    | none => none
    | some r =>
      if r.pending = false then none
      else if executesPriced (s.phase = .active) age then
        if evidence = false then none
        else if r.deposit then some (executeDeposit (LpModel.settleFees s) r quoteOk sharesOk)
        else some (executeRedemption (LpModel.settleFees s) r quoteOk sharesOk)
      else some (giveBack s r (if r.deposit then quoteOk else sharesOk))
  | .cancel id qualifies interrupted owner armed age ok =>
    match find s id with
    | none => none
    | some r =>
      if r.pending = false ∨ cancelCode (s.phase = .active) qualifies interrupted owner armed age ≠ 0 ∨ (owner = true ∧ ok = false) then none
      else some (giveBack s r ok)
  | .collectRequest id caller =>
    match find s id with
    | none => none
    | some r =>
      if r.pending = true ∨ caller ≠ r.owner then none
      else some { s with
        depositEscrow := s.depositEscrow - r.owedQuote
        shareEscrow := s.shareEscrow - r.owedShares
        owedQuote := s.owedQuote - r.owedQuote
        owedShares := s.owedShares - r.owedShares
        requests := s.requests.filter (fun x => x.id != r.id) }
  | .settleLocked open_ =>
    match s.phase with
    | .windDown => none
    | .active => if open_ then none else settleCohort (LpModel.settleFees s)
    | .resolved => if s.swept then settleCohort (LpModel.settleFees s) else none
  | .collectLocked holder index =>
    match s.claims[index]? with
    | none => none
    | some c =>
      if c.holder ≠ holder then none
      else some { s with releaseEscrow := s.releaseEscrow - c.due, unpaid := s.unpaid - c.due, claims := s.claims.eraseIdx index }
  | .settleFees => some (LpModel.settleFees s)
  | .claimFees =>
    if min s.held s.feeEscrow = 0 then none
    else some { s with held := s.held - min s.held s.feeEscrow, feeEscrow := s.feeEscrow - min s.held s.feeEscrow }
  | .redeemResolved shares =>
    if s.phase = .resolved ∧ s.locked = 0 ∧ s.swept = true ∧ 0 < shares ∧ shares + s.shareEscrow ≤ s.supply then
      let t := LpModel.settleFees s
      some { t with free := t.free - shares * t.equity / t.total, supply := t.supply - shares }
    else none
  | .recoverOrphan =>
    if s.total = 0 ∧ s.pendingDeposit = 0 ∧ s.pendingRedeem = 0 ∧ s.owedQuote = 0 ∧ s.owedShares = 0 ∧ s.phase = .resolved then
      let t := LpModel.settleFees s
      if t.quote = 0 then none
      else some { t with free := t.free - t.quote, feeEscrow := t.feeEscrow + t.quote, held := t.held + t.quote }
    else none
  | .outsideBurn n => if n + s.shareEscrow ≤ s.supply then some { s with supply := s.supply - n } else none
  | .outsideDeposit n => some { s with free := s.free + n }

/-! ### Invariant -/

def depositPart (r : Request) : Nat := if r.pending ∧ r.deposit then r.amount else 0
def redeemPart (r : Request) : Nat := if r.pending ∧ r.deposit = false then r.amount else 0
def quotePart (r : Request) : Nat := if r.pending then 0 else r.owedQuote
def sharesPart (r : Request) : Nat := if r.pending then 0 else r.owedShares

def sumOf (f : Request → Nat) (l : List Request) : Nat := (l.map f).sum

/-- The lots of the current epoch, newest first, cover `0..total` without gap or overlap. -/
def Tiles : List Lot → Nat → Prop
  | [], total => total = 0
  | l :: rest, total => 0 < l.lock ∧ l.start + l.lock = total ∧ Tiles rest l.start

structure Inv (s : State) : Prop where
  ids : (s.requests.map (·.id)).Nodup
  deposits : s.pendingDeposit = sumOf depositPart s.requests
  redemptions : s.pendingRedeem = sumOf redeemPart s.requests
  quotes : s.owedQuote = sumOf quotePart s.requests
  shares : s.owedShares = sumOf sharesPart s.requests
  depositEscrow : s.pendingDeposit + s.owedQuote ≤ s.depositEscrow
  shareEscrow : s.pendingRedeem + s.owedShares ≤ s.shareEscrow
  supply : s.shareEscrow ≤ s.supply
  release : s.unpaid ≤ s.releaseEscrow
  unpaid : s.unpaid = (s.claims.map (·.due)).sum
  fee : s.held ≤ s.feeEscrow
  carry : s.carry < 10000
  tiles : Tiles s.cohort s.locked
  lots : ∀ id, id ∈ s.reserved ↔ ∃ r ∈ s.requests, r.id = id ∧ r.pending = true ∧ usesLot r = true
  once : s.reserved.Nodup

theorem find_some {s : State} {id : Nat} {r : Request} (h : find s id = some r) : r ∈ s.requests ∧ r.id = id := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by have := List.find?_some h; simpa using this⟩

theorem sum_split (f : Request → Nat) {l : List Request} {r : Request} (nd : (l.map (·.id)).Nodup) (h : r ∈ l) :
    sumOf f l = f r + sumOf f (l.filter (fun x => x.id != r.id)) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with e | m
    · subst e
      have keep : t.filter (fun x => x.id != r.id) = t := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [bne_iff_ne, ne_eq]
        intro e
        exact nd.1 (List.mem_map.mpr ⟨x, hx, e⟩)
      simp [sumOf, keep]
    · have ne : a.id ≠ r.id := fun e => nd.1 (List.mem_map.mpr ⟨r, m, e.symm⟩)
      have := ih nd.2 m
      simp only [sumOf, List.map_cons, List.sum_cons, List.filter_cons, bne_iff_ne, ne_eq, ne, not_false_eq_true, ite_true] at *
      omega

theorem same_id {l : List Request} {r x : Request} (nd : (l.map (·.id)).Nodup) (h : r ∈ l) (hx : x ∈ l) (e : x.id = r.id) :
    x = r := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with e1 | m1 <;> rcases List.mem_cons.mp hx with e2 | m2
    · rw [e1, e2]
    · subst e1; exact absurd (List.mem_map.mpr ⟨x, m2, e⟩) nd.1
    · subst e2; exact absurd (List.mem_map.mpr ⟨r, m1, e.symm⟩) nd.1
    · exact ih nd.2 m1 m2

theorem settleFees_inv {s : State} (h : Inv s) : Inv (settleFees s) := by
  have c : carryOf s.income s.carry < 10000 := Nat.mod_lt _ (by decide)
  have f := h.fee
  exact { h with fee := by simp only [settleFees]; omega, carry := c }

/-- Ending a request keeps the invariant when the escrows hold the result on top of the others. -/
theorem finish_inv {s : State} {r : Request} {q m : Nat} {qo mo : Bool} (ids : (s.requests.map (·.id)).Nodup)
    (mem : r ∈ s.requests) (pend : r.pending = true)
    (deposits : s.pendingDeposit = sumOf depositPart s.requests) (redemptions : s.pendingRedeem = sumOf redeemPart s.requests)
    (quotes : s.owedQuote = sumOf quotePart s.requests) (shares : s.owedShares = sumOf sharesPart s.requests)
    (de : s.pendingDeposit - (if r.deposit then r.amount else 0) + s.owedQuote + q ≤ s.depositEscrow)
    (se : s.pendingRedeem - (if r.deposit then 0 else r.amount) + s.owedShares + m ≤ s.shareEscrow)
    (supply : s.shareEscrow ≤ s.supply) (release : s.unpaid ≤ s.releaseEscrow) (unpaid : s.unpaid = (s.claims.map (·.due)).sum)
    (fee : s.held ≤ s.feeEscrow) (carry : s.carry < 10000) (tiles : Tiles s.cohort s.locked)
    (lots : ∀ id, id ∈ s.reserved ↔ ∃ x ∈ s.requests, x.id = id ∧ x.pending = true ∧ usesLot x = true) (once : s.reserved.Nodup) :
    Inv (finish s r q m qo mo) := by
  have s1 := sum_split depositPart ids mem
  have s2 := sum_split redeemPart ids mem
  have s3 := sum_split quotePart ids mem
  have s4 := sum_split sharesPart ids mem
  have p1 : depositPart r = if r.deposit then r.amount else 0 := by simp [depositPart, pend]
  have p2 : redeemPart r = if r.deposit then 0 else r.amount := by cases d : r.deposit <;> simp [redeemPart, pend, d]
  have p3 : quotePart r = 0 := by simp [quotePart, pend]
  have p4 : sharesPart r = 0 := by simp [sharesPart, pend]
  rw [p1] at s1; rw [p2] at s2; rw [p3] at s3; rw [p4] at s4
  have fids : ((s.requests.filter (fun x => x.id != r.id)).map (·.id)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ids
  have fresh : r.id ∉ (s.requests.filter (fun x => x.id != r.id)).map (·.id) := by simp
  have oq : (if qo then 0 else q) ≤ q := by cases qo <;> simp
  have om : (if mo then 0 else m) ≤ m := by cases mo <;> simp
  have lots' : ∀ id, id ∈ s.reserved.filter (fun i => i != r.id) ↔
      ∃ x ∈ s.requests.filter (fun x => x.id != r.id), x.id = id ∧ x.pending = true ∧ usesLot x = true := by
    intro id
    simp only [List.mem_filter, bne_iff_ne, ne_eq, lots]
    constructor
    · rintro ⟨⟨x, hx, e, a, b⟩, n⟩; exact ⟨x, ⟨hx, by rw [e]; exact n⟩, e, a, b⟩
    · rintro ⟨x, ⟨hx, n⟩, e, a, b⟩; exact ⟨⟨x, hx, e, a, b⟩, by rw [← e]; exact n⟩
  have once' : (s.reserved.filter (fun i => i != r.id)).Nodup := List.Nodup.sublist List.filter_sublist once
  unfold finish
  generalize (if qo then 0 else q) = uq at *
  generalize (if mo then 0 else m) = um at *
  by_cases z : uq = 0 ∧ um = 0
  · obtain ⟨z1, z2⟩ := z
    subst z1; subst z2
    constructor <;> simp only [and_self, ite_true] <;> first | assumption | omega
  · constructor <;> simp only [z, ite_false]
    · simp only [List.map_cons, List.nodup_cons]; exact ⟨fresh, fids⟩
    · simp only [sumOf, List.map_cons, List.sum_cons, depositPart] at *; simp; omega
    · simp only [sumOf, List.map_cons, List.sum_cons, redeemPart] at *; simp; omega
    · simp only [sumOf, List.map_cons, List.sum_cons, quotePart] at *; simp; omega
    · simp only [sumOf, List.map_cons, List.sum_cons, sharesPart] at *; simp; omega
    all_goals first
      | assumption
      | omega
      | (intro id
         rw [lots' id]
         constructor
         · rintro ⟨x, hx, rest⟩; exact ⟨x, List.mem_cons_of_mem _ hx, rest⟩
         · rintro ⟨x, hx, e, a, b⟩
           rcases List.mem_cons.mp hx with e' | hx'
           · subst e'; exact absurd a (by simp)
           · exact ⟨x, hx', e, a, b⟩)

theorem part_le {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true) :
    (if r.deposit then r.amount else 0) ≤ s.pendingDeposit ∧ (if r.deposit then 0 else r.amount) ≤ s.pendingRedeem := by
  have s1 := sum_split depositPart h.ids mem
  have s2 := sum_split redeemPart h.ids mem
  have p1 : depositPart r = if r.deposit then r.amount else 0 := by simp [depositPart, pend]
  have p2 : redeemPart r = if r.deposit then 0 else r.amount := by cases d : r.deposit <;> simp [redeemPart, pend, d]
  rw [h.deposits, h.redemptions]
  omega

theorem giveBack_inv {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true) (ok : Bool) :
    Inv (giveBack s r ok) := by
  have p := part_le h mem pend
  have a := h.depositEscrow
  have b := h.shareEscrow
  unfold giveBack
  cases d : r.deposit <;> simp only [d, Bool.false_eq_true, ite_false, ite_true] at p ⊢ <;>
    exact finish_inv h.ids mem pend h.deposits h.redemptions h.quotes h.shares
      (by simp only [d, Bool.false_eq_true, ite_false, ite_true]; omega) (by simp only [d, Bool.false_eq_true, ite_false, ite_true]; omega)
      h.supply h.release h.unpaid h.fee h.carry h.tiles h.lots h.once

theorem executeDeposit_inv {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true)
    (dep : r.deposit = true) (qo mo : Bool) : Inv (executeDeposit s r qo mo) := by
  have p := part_le h mem pend
  have a := h.depositEscrow
  have b := h.shareEscrow
  have c := h.supply
  unfold executeDeposit
  by_cases z : mintedFor s r = 0
  · simp only [z, ite_true]; exact giveBack_inv h mem pend _
  · have same : mintedFor s r = minted r.amount r.minOut s.total (s.equity + s.profit + s.counted) s.profit := (mintedAt_some z).2
    have cost := (cost_bounds (same ▸ z)).1
    simp only [z, ite_false]
    simp only [dep, ite_true] at p
    rw [same]
    refine finish_inv h.ids mem pend h.deposits h.redemptions h.quotes h.shares ?_ ?_ ?_
      h.release h.unpaid h.fee h.carry h.tiles h.lots h.once
    · simp only [dep, ite_true]; omega
    · simp only [dep, ite_true]; omega
    · simp only; omega

theorem executeRedemption_inv {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true)
    (dep : r.deposit = false) (qo mo : Bool) : Inv (executeRedemption s r qo mo) := by
  have p := part_le h mem pend
  have a := h.depositEscrow
  have b := h.shareEscrow
  have c := h.supply
  unfold executeRedemption
  split
  · exact giveBack_inv h mem pend _
  · simp only [dep, Bool.false_eq_true, ite_false] at p
    refine finish_inv h.ids mem pend h.deposits h.redemptions h.quotes h.shares
      (by simp only [dep, Bool.false_eq_true, ite_false]; omega) (by simp only [dep, Bool.false_eq_true, ite_false]; omega)
      (by simp only; omega) h.release h.unpaid h.fee h.carry ?_ h.lots h.once
    simp only
    by_cases z : r.amount - paidFor s r = 0
    · simp only [z, ite_true, Nat.add_zero]; exact h.tiles
    · simp only [z, ite_false]; exact ⟨Nat.pos_of_ne_zero z, rfl, h.tiles⟩

/-- **The payments of all lots of a cohort add up to the cohort's payment, to the atom.** -/
theorem lots_sum {l : List Lot} {n total quote : Nat} (t : Tiles l n) :
    (l.map (fun x => lotDue x.start x.lock total quote)).sum = quote * n / total := by
  induction l generalizing n with
  | nil => cases t; simp
  | cons a rest ih =>
    obtain ⟨_, e, t'⟩ := t
    have mono : quote * a.start / total ≤ quote * (a.start + a.lock) / total :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    simp only [List.map_cons, List.sum_cons, ih t']
    subst e
    unfold lotDue
    omega

theorem settleCohort_inv {s t : State} (h : Inv s) (e : settleCohort s = some t) : Inv t := by
  unfold settleCohort at e
  split at e
  · rename_i c
    cases e
    have sum := lots_sum (total := s.locked) (quote := cohortPayment s) h.tiles
    rw [Nat.mul_div_cancel _ c.1] at sum
    have u := h.unpaid
    have rel := h.release
    exact { h with
      release := by simp only; omega
      unpaid := by
        simp only [List.map_append, List.sum_append, List.map_map]
        rw [u, Nat.add_comm]
        congr 1
        exact sum.symm
      tiles := rfl }
  · cases e

theorem erase_sum {l : List Claim} {i : Nat} {c : Claim} (h : l[i]? = some c) :
    (l.map (·.due)).sum = c.due + ((l.eraseIdx i).map (·.due)).sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.map_cons, List.sum_cons, List.eraseIdx_cons_succ] at *
      omega

/-- **TH-23.** Every step keeps the invariant: escrows, counters, lots. -/
theorem step_inv {s t : State} (h : Inv s) (a : Action) (e : step s a = some t) : Inv t := by
  cases a with
  | market free margin initial profit fees =>
    simp only [step] at e; split at e
    · cases e
    · cases e; exact { h with }
  | windDown => simp only [step] at e; split at e <;> cases e; exact { h with }
  | resolve => simp only [step] at e; split at e <;> cases e; exact { h with }
  | sweep c fees => simp only [step] at e; split at e <;> cases e; exact { h with }
  | donate d m l f =>
    have a := h.depositEscrow
    have b := h.shareEscrow
    have c := h.release
    have g := h.fee
    simp only [step] at e; split at e <;> cases e
    exact { h with
      depositEscrow := by simp only; omega
      shareEscrow := by simp only; omega
      supply := by simpa
      release := by simp only; omega
      fee := by simp only; omega }
  | request r =>
    simp only [step] at e; split at e
    · rename_i c
      cases e
      obtain ⟨_, _, fresh, room⟩ := c
      have none_ : ∀ x ∈ s.requests, x.id ≠ r.id := by
        intro x hx
        have := (List.find?_eq_none.mp fresh) x hx
        simpa using this
      have a := h.depositEscrow
      have b := h.shareEscrow
      have c := h.supply
      have i := h.deposits
      have j := h.redemptions
      have k := h.quotes
      have l := h.shares
      refine { h with
        ids := ?_
        deposits := ?_
        redemptions := ?_
        quotes := ?_
        shares := ?_
        depositEscrow := ?_
        shareEscrow := ?_
        supply := ?_
        lots := ?_
        once := ?_ }
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun m => by obtain ⟨x, hx, e⟩ := List.mem_map.mp m; exact none_ x hx e, h.ids⟩
      · simp only [sumOf, List.map_cons, List.sum_cons, depositPart] at *; cases r.deposit <;> simp <;> omega
      · simp only [sumOf, List.map_cons, List.sum_cons, redeemPart] at *; cases r.deposit <;> simp <;> omega
      · simp only [sumOf, List.map_cons, List.sum_cons, quotePart] at *; simp; omega
      · simp only [sumOf, List.map_cons, List.sum_cons, sharesPart] at *; simp; omega
      · simp only; omega
      · simp only; omega
      · simp only; cases d : r.deposit
        · have := room d; simpa [d] using this
        · simpa [d] using c
      · intro id
        have old := h.lots id
        by_cases u : usesLot r = true
        · simp only [u, ite_true, List.mem_cons, old]
          constructor
          · rintro (e | ⟨x, hx, rest⟩)
            · exact ⟨_, Or.inl rfl, e.symm, rfl, u⟩
            · exact ⟨x, Or.inr hx, rest⟩
          · rintro ⟨x, e | hx, e', rest⟩
            · subst e; exact Or.inl e'.symm
            · exact Or.inr ⟨x, hx, e', rest⟩
        · simp only [u, Bool.false_eq_true, ite_false, List.mem_cons, old]
          constructor
          · rintro ⟨x, hx, rest⟩; exact ⟨x, Or.inr hx, rest⟩
          · rintro ⟨x, e | hx, e', b, c⟩
            · subst e; exact absurd c u
            · exact ⟨x, hx, e', b, c⟩
      · simp only
        split
        · refine List.nodup_cons.mpr ⟨?_, h.once⟩
          intro m
          obtain ⟨x, hx, e, _⟩ := (h.lots r.id).mp m
          exact none_ x hx e
        · exact h.once
    · cases e
  | execute id evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · rename_i r hf
      obtain ⟨mem, _⟩ := find_some hf
      have hs := settleFees_inv h
      split at e
      · cases e
      · rename_i np
        have pend : r.pending = true := by simpa using np
        split at e
        · split at e
          · cases e
          · split at e
            · rename_i d; cases e; exact executeDeposit_inv hs mem pend d _ _
            · rename_i d; cases e; exact executeRedemption_inv hs mem pend (by simpa using d) _ _
        · cases e; exact giveBack_inv h mem pend _
  | cancel id qualifies interrupted owner armed age ok =>
    simp only [step] at e
    split at e
    · cases e
    · rename_i r hf
      obtain ⟨mem, _⟩ := find_some hf
      split at e
      · cases e
      · rename_i c
        cases e
        exact giveBack_inv h mem (by cases hp : r.pending <;> simp_all) _
  | collectRequest id caller =>
    simp only [step] at e
    split at e
    · cases e
    · rename_i r hf
      obtain ⟨mem, _⟩ := find_some hf
      split at e
      · cases e
      · rename_i c
        cases e
        have np : r.pending = false := by cases hp : r.pending <;> simp_all
        have s1 := sum_split depositPart h.ids mem
        have s2 := sum_split redeemPart h.ids mem
        have s3 := sum_split quotePart h.ids mem
        have s4 := sum_split sharesPart h.ids mem
        have p1 : depositPart r = 0 := by simp [depositPart, np]
        have p2 : redeemPart r = 0 := by simp [redeemPart, np]
        have p3 : quotePart r = r.owedQuote := by simp [quotePart, np]
        have p4 : sharesPart r = r.owedShares := by simp [sharesPart, np]
        have a := h.depositEscrow
        have b := h.shareEscrow
        have c := h.supply
        have i := h.deposits
        have j := h.redemptions
        have k := h.quotes
        have l := h.shares
        refine { h with
          ids := List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h.ids
          deposits := ?_
          redemptions := ?_
          quotes := ?_
          shares := ?_
          depositEscrow := ?_
          shareEscrow := ?_
          supply := ?_
          lots := ?_ }
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · intro id
          rw [h.lots id]
          constructor
          · rintro ⟨x, hx, e, p, u⟩
            refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, e, p, u⟩
            simp only [bne_iff_ne, ne_eq]
            intro same
            rw [same_id h.ids mem hx same, np] at p
            cases p
          · rintro ⟨x, hx, rest⟩; exact ⟨x, (List.mem_filter.mp hx).1, rest⟩
  | settleLocked o =>
    have hs := settleFees_inv h
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · exact settleCohort_inv hs e
    · split at e
      · exact settleCohort_inv hs e
      · cases e
  | collectLocked holder index =>
    simp only [step] at e
    split at e
    · cases e
    · rename_i c hc
      split at e
      · cases e
      · cases e
        have sum := erase_sum hc
        have u := h.unpaid
        have r := h.release
        exact { h with release := by simp only; omega, unpaid := by simp only; omega }
  | settleFees => simp only [step] at e; cases e; exact settleFees_inv h
  | claimFees =>
    have f := h.fee
    simp only [step] at e; split at e <;> cases e
    exact { h with fee := by simp only; omega }
  | redeemResolved shares =>
    simp only [step] at e; split at e
    · rename_i c
      cases e
      have hs := settleFees_inv h
      exact { hs with supply := by simp only [settleFees]; omega }
    · cases e
  | recoverOrphan =>
    simp only [step] at e; split at e
    · split at e
      · cases e
      · cases e
        have hs := settleFees_inv h
        have f := hs.fee
        exact { hs with fee := by simp only; omega }
    · cases e
  | outsideBurn n =>
    simp only [step] at e; split at e <;> cases e
    exact { h with supply := by simp only; omega }
  | outsideDeposit n => simp only [step] at e; cases e; exact { h with }

/-! ### Runs -/

def run : State → List Action → Option State
  | s, [] => some s
  | s, a :: rest => (step s a).bind (fun t => run t rest)

theorem run_cons {s t : State} {a : Action} {l : List Action} (e : run s (a :: l) = some t) :
    ∃ u, step s a = some u ∧ run u l = some t := by
  simp only [run, Option.bind_eq_some_iff] at e
  exact e

theorem run_inv {s t : State} (h : Inv s) (l : List Action) (e : run s l = some t) : Inv t := by
  induction l generalizing s with
  | nil => cases e; exact h
  | cons a rest ih => obtain ⟨u, h1, h2⟩ := run_cons e; exact ih (step_inv h a h1) h2

/-- A pool as graduation leaves it: its shares, its cash and the buffer it seeded in the market. -/
def start (supply free buffer : Nat) : State :=
  { phase := .active, swept := false, supply, locked := 0, free, margin := 0, initial := 0, profit := 0, buffer, income := 0, returned := 0,
    taken := 0, carry := 0, depositEscrow := 0, shareEscrow := 0, releaseEscrow := 0, feeEscrow := 0, pendingDeposit := 0, pendingRedeem := 0,
    owedQuote := 0, owedShares := 0, unpaid := 0, held := 0, epoch := 0, requests := [], reserved := [], cohort := [], claims := [] }

theorem start_inv (supply free buffer : Nat) : Inv (start supply free buffer) := by
  constructor <;> simp [start, sumOf, Tiles]

/-! ### The buffer is released at the resolution, once

The program takes the buffer pot with the first fee settlement after the resolution, before or after
outside claims finish, and Core takes no money into the pot of a resolved market. -/

/-- The money of the buffer is in one place in every phase: before the resolution in the pot, where a
    joiner's price counts it once; from then on released or taken, and the price counts the pot no more. -/
structure BufferPlace (s : State) : Prop where
  running : s.phase ≠ .resolved → s.returned = 0 ∧ s.taken = 0
  ended : s.phase = .resolved → s.buffer = 0 ∧ s.counted = 0

/-- What a step may change of the buffer's places. -/
def keepsBuffer (s t : State) : Prop :=
  t.phase = s.phase ∧ t.buffer = s.buffer ∧ t.returned + t.taken = s.returned + s.taken
    ∧ (s.returned = 0 → t.returned = 0 ∧ t.taken = s.taken)

theorem keeps_refl (s : State) : keepsBuffer s s := ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩

theorem keeps_settle (s : State) : keepsBuffer s (LpModel.settleFees s) :=
  ⟨rfl, rfl, by simp only [LpModel.settleFees]; omega, fun z => ⟨rfl, by simp only [LpModel.settleFees]; omega⟩⟩

theorem keeps_trans {s t u : State} (a : keepsBuffer s t) (b : keepsBuffer t u) : keepsBuffer s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    fun z => ⟨(b.2.2.2 (a.2.2.2 z).1).1, (b.2.2.2 (a.2.2.2 z).1).2.trans (a.2.2.2 z).2⟩⟩

theorem keeps_finish (s : State) (r : Request) (q m : Nat) (qo so : Bool) : keepsBuffer s (finish s r q m qo so) :=
  ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩

theorem keeps_giveBack (s : State) (r : Request) (ok : Bool) : keepsBuffer s (giveBack s r ok) := by
  unfold giveBack
  split <;> exact keeps_finish _ _ _ _ _ _

theorem keeps_deposit (s : State) (r : Request) (qo so : Bool) : keepsBuffer s (executeDeposit s r qo so) := by
  unfold executeDeposit
  simp only
  split
  · exact keeps_giveBack _ _ _
  · exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩

theorem keeps_redemption (s : State) (r : Request) (qo so : Bool) : keepsBuffer s (executeRedemption s r qo so) := by
  unfold executeRedemption
  split
  · exact keeps_giveBack _ _ _
  · exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩

/-- Only a market action, the wind-down and the resolution change where the buffer's money is; every other
    step leaves it or takes the released part into the capital. -/
theorem step_keeps_buffer {s t : State} (a : Action) (e : step s a = some t)
    (nm : ∀ f m i p g b, a ≠ .market f m i p g b) (nw : a ≠ .windDown) (nr : a ≠ .resolve) : keepsBuffer s t := by
  cases a with
  | market f m i p g b => exact absurd rfl (nm f m i p g b)
  | windDown => exact absurd rfl nw
  | resolve => exact absurd rfl nr
  | sweep f g => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | donate => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | request => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | execute id evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · split at e
        · split at e
          · cases e
          · split at e
            · cases e; exact keeps_trans (keeps_settle s) (keeps_deposit _ _ _ _)
            · cases e; exact keeps_trans (keeps_settle s) (keeps_redemption _ _ _ _)
        · cases e; exact keeps_giveBack _ _ _
  | cancel id qualifies interrupted owner armed age ok =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · cases e; exact keeps_giveBack _ _ _
  | collectRequest id caller =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | settleLocked o =>
    have cohort (u : State) (x : settleCohort (LpModel.settleFees s) = some u) : keepsBuffer s u := by
      unfold settleCohort at x
      split at x <;> cases x
      exact keeps_trans (keeps_settle s) ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · exact cohort t e
    · split at e
      · exact cohort t e
      · cases e
  | collectLocked holder index =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | settleFees => simp only [step] at e; cases e; exact keeps_settle s
  | claimFees => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | redeemResolved shares =>
    simp only [step] at e
    split at e <;> cases e
    exact keeps_trans (keeps_settle s) ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | recoverOrphan =>
    simp only [step] at e
    split at e
    · split at e
      · cases e
      · cases e; exact keeps_trans (keeps_settle s) ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
    · cases e
  | outsideBurn n => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | outsideDeposit n => simp only [step] at e; cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩

theorem step_place {s t : State} (h : BufferPlace s) (a : Action) (e : step s a = some t) : BufferPlace t := by
  by_cases nm : ∃ f m i p g b, a = .market f m i p g b
  · obtain ⟨f, m, i, p, g, b, rfl⟩ := nm
    simp only [step] at e
    split at e <;> cases e
    rename_i c
    have nr : s.phase ≠ .resolved := fun x => c (Or.inr x)
    exact ⟨fun _ => h.running nr, fun x => absurd x nr⟩
  by_cases nw : a = .windDown
  · subst nw
    simp only [step] at e
    split at e <;> cases e
    rename_i c
    have nr : s.phase ≠ .resolved := by rw [c]; decide
    exact ⟨fun _ => h.running nr, fun x => by cases x⟩
  by_cases nr : a = .resolve
  · subst nr
    simp only [step] at e
    split at e <;> cases e
    exact ⟨fun x => absurd rfl x, fun _ => ⟨rfl, by simp [State.counted]⟩⟩
  have k := step_keeps_buffer a e (fun f m i p g b x => nm ⟨f, m, i, p, g, b, x⟩) nw nr
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have o := h.running (by rw [← k.1]; exact x)
    have z := k.2.2.2 o.1
    exact ⟨z.1, z.2.trans o.2⟩
  · have o := h.ended (by rw [← k.1]; exact x)
    have p : t.phase ≠ .active := by rw [x]; decide
    exact ⟨k.2.1.trans o.1, by simp [State.counted, p]⟩

/-- **No figure counts the buffer twice.** In every state a run can reach, the released buffer is zero
    before the resolution, and after it the pot is empty and no price adds it to the capital. -/
theorem buffer_has_one_place {supply free buffer : Nat} {l : List Action} {s : State} (e : run (start supply free buffer) l = some s) :
    BufferPlace s := by
  have keep : ∀ (l : List Action) (u v : State), BufferPlace u → run u l = some v → BufferPlace v := by
    intro l
    induction l with
    | nil => intro u v h e; cases e; exact h
    | cons a rest ih =>
      intro u v h e
      obtain ⟨w, one, more⟩ := run_cons e
      exact ih w v (step_place h a one) more
  refine keep l _ s ⟨fun _ => ⟨rfl, rfl⟩, fun x => ?_⟩ e
  cases x

/-- **The resolution releases the buffer exactly once.** It moves the whole pot, and whatever follows,
    in any order, the released and the taken part add up to it: nothing is released again and nothing of it
    is lost. -/
theorem buffer_released_once {s t u : State} (p : BufferPlace s) (r : step s .resolve = some t) (l : List Action)
    (e : run t l = some u) : u.buffer = 0 ∧ u.returned + u.taken = s.buffer := by
  have w : s.phase = .windDown := by
    simp only [step] at r
    split at r
    · assumption
    · cases r
  have o := p.running (by rw [w]; decide)
  simp only [step, w, ite_true, Option.some.injEq] at r
  have first : t.phase = .resolved ∧ t.buffer = 0 ∧ t.returned + t.taken = s.buffer := by
    subst r
    exact ⟨rfl, rfl, by simp only [o.1, o.2]; omega⟩
  clear r
  induction l generalizing t with
  | nil => cases e; exact ⟨first.2.1, first.2.2⟩
  | cons a rest ih =>
    obtain ⟨v, one, more⟩ := run_cons e
    refine ih (t := v) more ?_
    have nw : a ≠ .windDown := fun x => by subst x; simp [step, first.1] at one
    have nr : a ≠ .resolve := fun x => by subst x; simp [step, first.1] at one
    have nm : ∀ f m i q g b, a ≠ .market f m i q g b := fun f m i q g b x => by subst x; simp [step, first.1] at one
    have k := step_keeps_buffer a one nm nw nr
    exact ⟨k.1.trans first.1, k.2.1.trans first.2.1, k.2.2.1.trans first.2.2⟩

/-- **TH-23.** The escrow invariants of section 5.4 in every reachable state. -/
theorem escrows_cover {supply free buffer : Nat} {l : List Action} {s : State} (e : run (start supply free buffer) l = some s) :
    s.pendingDeposit + s.owedQuote ≤ s.depositEscrow ∧ s.pendingRedeem + s.owedShares ≤ s.shareEscrow
      ∧ s.unpaid ≤ s.releaseEscrow ∧ s.held ≤ s.feeEscrow := by
  have h := run_inv (start_inv supply free buffer) l e
  exact ⟨h.depositEscrow, h.shareEscrow, h.release, h.fee⟩

/-- **TH-23.** In every reachable state a reserved lot exists exactly when its request is a pending
    redemption that may lock. -/
theorem reserved_iff_pending {supply free buffer : Nat} {l : List Action} {s : State} (e : run (start supply free buffer) l = some s) (id : Nat) :
    id ∈ s.reserved ↔ ∃ r ∈ s.requests, r.id = id ∧ r.pending = true ∧ usesLot r = true :=
  (run_inv (start_inv supply free buffer) l e).lots id

/-! ### Receipts and requests are consumed once (TH-23) -/

/-- Every receipt can be collected by its owner in every phase, for exactly what is owed. -/
theorem receipt_collectible {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (np : r.pending = false) :
    ∃ t, step s (.collectRequest r.id r.owner) = some t ∧ t.depositEscrow + r.owedQuote = s.depositEscrow
      ∧ t.shareEscrow + r.owedShares = s.shareEscrow ∧ find t r.id = none := by
  have s3 := sum_split quotePart h.ids mem
  have s4 := sum_split sharesPart h.ids mem
  have p3 : quotePart r = r.owedQuote := by simp [quotePart, np]
  have p4 : sharesPart r = r.owedShares := by simp [sharesPart, np]
  have a := h.depositEscrow
  have b := h.shareEscrow
  have k := h.quotes
  have l := h.shares
  have f : find s r.id = some r := by
    unfold find
    cases q : s.requests.find? (fun x => x.id == r.id) with
    | none => exact absurd (List.find?_eq_none.mp q r mem) (by simp)
    | some x =>
      have x1 := List.mem_of_find?_eq_some q
      have x2 : x.id = r.id := by have := List.find?_some q; simpa using this
      rw [same_id h.ids mem x1 x2]
  refine ⟨{ s with
    depositEscrow := s.depositEscrow - r.owedQuote
    shareEscrow := s.shareEscrow - r.owedShares
    owedQuote := s.owedQuote - r.owedQuote
    owedShares := s.owedShares - r.owedShares
    requests := s.requests.filter (fun x => x.id != r.id) }, by simp [step, f, np], ?_, ?_, ?_⟩
  · simp only; omega
  · simp only; omega
  · apply List.find?_eq_none.mpr
    intro x hx
    simpa using (List.mem_filter.mp hx).2

/-- After an execution or a cancellation no pending request has this id: neither can happen again. -/
theorem ended_once {s : State} {r : Request} {q m : Nat} {qo mo : Bool} :
    ∀ x ∈ (finish s r q m qo mo).requests, x.id = r.id → x.pending = false := by
  intro x hx e
  unfold finish at hx
  generalize (if qo then 0 else q) = uq at hx
  generalize (if mo then 0 else m) = um at hx
  simp only at hx
  split at hx
  · have := (List.mem_filter.mp hx).2; simp [e] at this
  · rcases List.mem_cons.mp hx with e' | hx
    · subst e'; rfl
    · have := (List.mem_filter.mp hx).2; simp [e] at this

/-- What an end delivers and what it records as owed is the whole result. -/
theorem delivery_complete (s : State) (r : Request) (q m : Nat) (qo mo : Bool) (hq : q ≤ s.depositEscrow) (hm : m ≤ s.shareEscrow) :
    (s.depositEscrow - (finish s r q m qo mo).depositEscrow) + ((finish s r q m qo mo).owedQuote - s.owedQuote) = q
      ∧ (s.shareEscrow - (finish s r q m qo mo).shareEscrow) + ((finish s r q m qo mo).owedShares - s.owedShares) = m := by
  cases qo <;> cases mo <;> simp only [finish, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-! ### The locked cohort (TH-21) -/

/-- What the pool will be worth once the fees are settled. -/
def terminal (s : State) : Nat := s.equity + lpPart s.income s.carry + s.returned

theorem settle_refused (s : State) (o : Bool) (h : s.phase = .windDown ∨ (s.phase = .active ∧ o = true) ∨ (s.phase = .resolved ∧ s.swept = false)) :
    step s (.settleLocked o) = none := by
  rcases h with h | ⟨h, k⟩ | ⟨h, k⟩
  · simp [step, h]
  · simp [step, h, k]
  · simp [step, h, k]

theorem terminal_settled (s : State) : terminal (settleFees s) = terminal s := by
  have z : lpPart 0 (carryOf s.income s.carry) = 0 := by unfold lpPart carryOf; omega
  simp only [terminal, settleFees, State.equity, z]
  omega

/-- `SettleLocked` pays `floor(L x E / T)` of the settled pool, and never more than `Q`. -/
theorem settlement_payment {s t : State} {o : Bool} (e : step s (.settleLocked o) = some t) :
    t.unpaid = s.unpaid + s.locked * terminal s / s.total ∧ s.locked * terminal s / s.total ≤ (settleFees s).quote ∧ t.locked = 0 := by
  have core : ∀ t, settleCohort (settleFees s) = some t →
      t.unpaid = s.unpaid + s.locked * terminal s / s.total ∧ s.locked * terminal s / s.total ≤ (settleFees s).quote ∧ t.locked = 0 := by
    intro t e
    have v : cohortPayment (settleFees s) = s.locked * terminal s / s.total := by
      simp only [cohortPayment, terminal, settleFees, State.equity, State.total]
      congr 2
      omega
    unfold settleCohort at e
    split at e
    · rename_i c
      cases e
      rw [v] at c
      exact ⟨by simp only [v]; rfl, c.2.2, rfl⟩
    · cases e
  simp only [step] at e
  split at e
  · cases e
  · split at e
    · cases e
    · exact core t e
  · split at e
    · exact core t e
    · cases e

def isSettlement : Action → Bool
  | .settleLocked _ => true
  | _ => false


theorem giveBack_fixed (s : State) (r : Request) (ok : Bool) :
    (giveBack s r ok).phase = s.phase ∧ (giveBack s r ok).swept = s.swept ∧ (giveBack s r ok).locked = s.locked
      ∧ (giveBack s r ok).supply = s.supply ∧ terminal (giveBack s r ok) = terminal s ∧ (giveBack s r ok).unpaid = s.unpaid := by
  unfold giveBack
  split <;> simp [finish, terminal, State.equity]

theorem swept_step {s t : State} (r : s.phase = .resolved) (w : s.swept = true) (l : 0 < s.locked) (a : Action)
    (n : isSettlement a = false) (x : isOutside a = false) (e : step s a = some t) :
    t.phase = .resolved ∧ t.swept = true ∧ t.locked = s.locked ∧ t.supply = s.supply ∧ terminal t = terminal s := by
  cases a with
  | settleLocked o => cases n
  | outsideBurn => cases x
  | outsideDeposit => cases x
  | market => simp [step, w, r] at e
  | windDown => simp [step, r] at e
  | resolve => simp [step, r] at e
  | sweep => simp [step, w] at e
  | donate => simp only [step] at e; split at e <;> cases e; exact ⟨r, w, rfl, rfl, rfl⟩
  | request => simp [step, r] at e
  | execute id evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · have na : executesPriced (decide (s.phase = .active)) age = false := by simp [executesPriced, r]
        simp only [na, Bool.false_eq_true, ite_false] at e
        cases e
        have g := giveBack_fixed s
        refine ⟨(g _ _).1.trans r, (g _ _).2.1.trans w, (g _ _).2.2.1, (g _ _).2.2.2.1, (g _ _).2.2.2.2.1⟩
  | cancel id qualifies interrupted owner armed age ok =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · cases e
        have g := giveBack_fixed s
        refine ⟨(g _ _).1.trans r, (g _ _).2.1.trans w, (g _ _).2.2.1, (g _ _).2.2.2.1, (g _ _).2.2.2.2.1⟩
  | collectRequest id caller =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact ⟨r, w, rfl, rfl, rfl⟩
  | collectLocked holder index =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact ⟨r, w, rfl, rfl, rfl⟩
  | settleFees => simp only [step] at e; cases e; exact ⟨r, w, rfl, rfl, terminal_settled s⟩
  | claimFees => simp only [step] at e; split at e <;> cases e; exact ⟨r, w, rfl, rfl, rfl⟩
  | redeemResolved => simp only [step] at e; split at e <;> first | (rename_i c; omega) | cases e
  | recoverOrphan => simp only [step] at e; split at e <;> first | (rename_i c; have := c.1; simp only [State.total] at this; omega) | cases e

/-- **TH-21.** From the sweep on, in every order of permitted instructions, the settlement of the
    outstanding cohort pays `floor(L x E / T)` of the equity at the sweep. Two assumptions stand in `x`:
    until the settlement the supply changes only through this program, so nobody burns shares elsewhere,
    and nobody deposits quote into the pool's portfolio. `outside_steps_matter` shows that both are needed. -/
theorem cohort_payment_fixed {s t u : State} (h : Inv s) (r : s.phase = .resolved) (w : s.swept = true) (l : 0 < s.locked)
    (acts : List Action) (n : ∀ a ∈ acts, isSettlement a = false) (x : ∀ a ∈ acts, isOutside a = false)
    (e : run s acts = some t) (o : Bool)
    (fin : step t (.settleLocked o) = some u) : u.unpaid = t.unpaid + s.locked * terminal s / s.total := by
  have keep : ∀ (acts : List Action) (s t : State), Inv s → s.phase = .resolved → s.swept = true → 0 < s.locked →
      (∀ a ∈ acts, isSettlement a = false) → (∀ a ∈ acts, isOutside a = false) → run s acts = some t →
      t.locked = s.locked ∧ t.supply = s.supply ∧ terminal t = terminal s := by
    intro acts
    induction acts with
    | nil => intro s t _ _ _ _ _ _ e; cases e; exact ⟨rfl, rfl, rfl⟩
    | cons a rest ih =>
      intro s t h r w l n x e
      obtain ⟨v, e1, e2⟩ := run_cons e
      obtain ⟨a1, a2, a3, a4, a5⟩ := swept_step r w l a (n a List.mem_cons_self) (x a List.mem_cons_self) e1
      obtain ⟨b1, b2, b3⟩ := ih v t (step_inv h a e1) a1 a2 (by omega) (fun y hy => n y (List.mem_cons_of_mem _ hy))
        (fun y hy => x y (List.mem_cons_of_mem _ hy)) e2
      exact ⟨b1.trans a3, b2.trans a4, b3.trans a5⟩
  obtain ⟨k1, k2, k3⟩ := keep acts s t h r w l n x e
  have p := (settlement_payment fin).1
  rw [p, k1, k3]
  simp only [State.total, k1, k2]

/-- A swept pool with the equity 101, one ordinary and one locked share. -/
def twoShares : State :=
  { phase := .resolved, swept := true, supply := 1, locked := 1, free := 101, margin := 0, initial := 0, profit := 0, buffer := 0, income := 0,
    returned := 0, taken := 0, carry := 0, depositEscrow := 0, shareEscrow := 0, releaseEscrow := 0, feeEscrow := 0,
    pendingDeposit := 0, pendingRedeem := 0, owedQuote := 0, owedShares := 0, unpaid := 0, held := 0, epoch := 0, requests := [], reserved := [],
    cohort := [⟨0, 0, 1⟩], claims := [] }

/-- The locked share receives 50. After a burn of the other share it receives 101, and after an outside
    deposit of 2 it receives 51. -/
theorem outside_steps_matter :
    (run twoShares [.settleLocked false]).map (·.unpaid) = some 50
      ∧ (run twoShares [.outsideBurn 1, .settleLocked false]).map (·.unpaid) = some 101
      ∧ (run twoShares [.outsideDeposit 2, .settleLocked false]).map (·.unpaid) = some 51 := by decide

/-- Between the start of the wind-down and the sweep no step of the program touches the cohort. -/
theorem cohort_waits {s t : State} (a : Action) (p : s.phase = .windDown ∨ (s.phase = .resolved ∧ s.swept = false))
    (l : 0 < s.locked) (x : isOutside a = false) (e : step s a = some t) : t.locked = s.locked ∧ t.cohort = s.cohort ∧ t.supply = s.supply := by
  have na : s.phase ≠ .active := by rcases p with p | ⟨p, _⟩ <;> simp [p]
  have back (r : Request) (ok : Bool) : (giveBack s r ok).locked = s.locked ∧ (giveBack s r ok).cohort = s.cohort
      ∧ (giveBack s r ok).supply = s.supply := by unfold giveBack; split <;> simp [finish]
  cases a with
  | outsideBurn => cases x
  | outsideDeposit => cases x
  | settleLocked o =>
    rw [settle_refused s o (by rcases p with p | p <;> simp [p])] at e
    cases e
  | request r => simp [step, na] at e
  | windDown => simp [step, na] at e
  | execute id evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · have q : executesPriced (decide (s.phase = .active)) age = false := by simp [executesPriced, na]
        simp only [q, Bool.false_eq_true, ite_false] at e
        cases e; exact back _ _
  | cancel id qualifies interrupted owner armed age ok =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · cases e; exact back _ _
  | collectRequest id caller =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩
  | collectLocked holder index =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩
  | redeemResolved => simp only [step] at e; split at e <;> first | (rename_i c; omega) | cases e
  | recoverOrphan => simp only [step] at e; split at e <;> first | (rename_i c; have := c.1; simp only [State.total] at this; omega) | cases e
  | settleFees => simp only [step] at e; cases e; exact ⟨rfl, rfl, rfl⟩
  | market => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩
  | resolve => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩
  | sweep => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩
  | donate => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩
  | claimFees => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl⟩

/-- **TH-22.** The treasury claim lowers what is held by exactly what leaves the escrow, and in a
    reachable state it pays everything held. -/
theorem claim_pays_held {s t : State} (h : Inv s) (e : step s .claimFees = some t) :
    t.held = 0 ∧ t.feeEscrow + s.held = s.feeEscrow := by
  have f := h.fee
  simp only [step] at e
  split at e <;> cases e
  simp only
  omega

/-- **TH-22**, arithmetic on words only, about no function of the program: `accrued = paid + held` holds
    modulo 2^64 after an addition to the treasury part and after a payment, also when a total wraps. -/
theorem totals_identity (accrued paid held x : UInt64) (h : accrued = paid + held) :
    accrued + x = paid + (held + x) ∧ accrued = (paid + x) + (held - x) := by
  subst h
  refine ⟨UInt64.add_assoc _ _ _, ?_⟩
  rw [UInt64.add_assoc, UInt64.add_comm x, UInt64.sub_add_cancel]

/-- **TH-21.** Without available quote an executed redemption pays nothing, takes nothing from the
    pool's capital and locks what it did not pay. -/
theorem dry_redemption {s : State} {r : Request} (hq : s.quote = 0) (hr : r.amount ≤ s.supply) (qo mo : Bool) :
    (executeRedemption s r qo mo).free = s.free ∧ paymentFor s r = 0 := by
  have z : paymentFor s r = 0 := by unfold paymentFor paidFor; rw [hq]; exact no_quote_no_payment _ _ _ _ hr
  refine ⟨?_, z⟩
  unfold executeRedemption
  split
  · unfold giveBack; split <;> simp [finish]
  · simp [finish, z]

/-- **TH-23.** An executed redemption gives up at most the amount stored in the request. -/
theorem forfeit_bounded {s : State} {r : Request} (h : redeemReturns s r = false) : forfeitFor s r ≤ r.maxForfeit := by
  simp only [redeemReturns, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact Nat.le_of_not_gt h.1.2

/-! ### Holders are covered, and the last one -/

/-- **Every receipt of a settled cohort is covered by the release escrow**, in every reachable state:
    what the receipts say adds up to what the program holds back for them, and the escrow has it. -/
theorem holders_covered {supply free buffer : Nat} {l : List Action} {s : State} (e : run (start supply free buffer) l = some s) :
    (s.claims.map (·.due)).sum ≤ s.releaseEscrow := by
  have h := run_inv (start_inv supply free buffer) l e
  rw [← h.unpaid]
  exact h.release

/-- **Whoever holds every share gets all of the equity, and not the buffer.** With the pool's money free,
    nothing locked and an execution that does not return the request, the last holder is paid the whole
    equity, no share remains, and the buffer pot of the market is as before. -/
theorem last_holder {s : State} {r : Request} (all : r.amount = s.supply) (unlocked : s.locked = 0)
    (shares : 0 < s.supply) (money : s.equity ≤ s.quote) (goes : redeemReturns s r = false) (qo so : Bool) :
    paymentFor s r = s.equity ∧ (executeRedemption s r qo so).supply = 0
      ∧ (executeRedemption s r qo so).buffer = s.buffer := by
  have total : s.total = s.supply := by simp [State.total, unlocked]
  have paid : paidFor s r = s.supply := by
    unfold paidFor payable
    split
    · exact all
    · rename_i nz
      rw [all, total]
      refine Nat.min_eq_left ?_
      have pos : 0 < s.supply * s.equity := Nat.mul_pos shares (Nat.pos_of_ne_zero nz)
      rw [Nat.le_div_iff_mul_le pos]
      have le := Nat.mul_le_mul_left (s.supply * s.supply) money
      simp only [Nat.mul_comm, Nat.mul_assoc] at le ⊢
      exact le
  refine ⟨?_, ?_, ?_⟩
  · unfold paymentFor
    rw [paid, total, Nat.mul_div_cancel_left _ shares]
  · unfold executeRedemption
    rw [goes]
    simp [finish, all]
  · unfold executeRedemption
    rw [goes]
    simp [finish]

/-! ### The cash after the resolution -/

/-- The cash that is the holders' in a market that ended: in the pool, and released from the buffer. -/
def cash (s : State) : Nat := s.free + s.margin + s.returned

/-- What an accepted step adds to it: the pool's claim, its part of the fee income that the step settles,
    and quote that somebody pays into the portfolio. -/
def inflow (s : State) : Action → Nat
  | .sweep claimed _ => claimed
  | .outsideDeposit n => n
  | .settleFees | .redeemResolved _ | .recoverOrphan | .settleLocked _ => lpPart s.income s.carry
  | _ => 0

/-- What an accepted step pays out of it. -/
def outflow (s : State) : Action → Nat
  | .redeemResolved shares => shares * (LpModel.settleFees s).equity / s.total
  | .settleLocked _ => cohortPayment (LpModel.settleFees s)
  | .recoverOrphan => (LpModel.settleFees s).quote
  | _ => 0

/-- What a step of a market that ended keeps: it stays ended, and a pool that was swept holds no margin. -/
structure Ended (s : State) : Prop where
  resolved : s.phase = .resolved
  free : s.swept = true → s.margin = 0

theorem cash_settle (s : State) : cash (LpModel.settleFees s) = cash s + lpPart s.income s.carry := by
  simp only [cash, LpModel.settleFees]; omega

theorem available_le (F E I : Nat) : available F E I ≤ F := by
  unfold available; split <;> omega

theorem cash_step {s t : State} (h : Ended s) (a : Action) (e : step s a = some t) :
    Ended t ∧ cash t + outflow s a = cash s + inflow s a := by
  have nactive : s.phase ≠ .active := by rw [h.resolved]; decide
  have same (u : State) (p : u.phase = s.phase) (w : u.swept = s.swept) (f : u.free = s.free) (m : u.margin = s.margin)
      (b : u.returned = s.returned) : Ended u ∧ cash u = cash s :=
    ⟨⟨p.trans h.resolved, fun x => m.trans (h.free (w ▸ x))⟩, by simp only [cash, f, m, b]⟩
  have back (r : Request) (ok : Bool) : Ended (giveBack s r ok) ∧ cash (giveBack s r ok) = cash s := by
    refine same _ ?_ ?_ ?_ ?_ ?_ <;> (unfold giveBack; split <;> rfl)
  have paid (u : State) (pay : Nat) (inside : pay ≤ s.free + lpPart s.income s.carry + s.returned)
      (p : u.phase = s.phase) (w : u.swept = s.swept) (f : u.free = (LpModel.settleFees s).free - pay)
      (m : u.margin = s.margin) (b : u.returned = 0) : Ended u ∧ cash u + pay = cash s + lpPart s.income s.carry := by
    refine ⟨⟨p.trans h.resolved, fun x => m.trans (h.free (w ▸ x))⟩, ?_⟩
    simp only [cash, f, m, b, LpModel.settleFees]
    omega
  have within : (LpModel.settleFees s).quote ≤ s.free + lpPart s.income s.carry + s.returned := available_le _ _ _
  have cohort (u : State) (x : settleCohort (LpModel.settleFees s) = some u) :
      Ended u ∧ cash u + cohortPayment (LpModel.settleFees s) = cash s + lpPart s.income s.carry := by
    unfold settleCohort at x
    split at x <;> cases x
    rename_i c
    exact paid _ _ (Nat.le_trans c.2.2 within) rfl rfl rfl rfl rfl
  cases a with
  | market => simp [step, h.resolved] at e
  | windDown => simp [step, h.resolved] at e
  | resolve => simp [step, h.resolved] at e
  | sweep c f =>
    simp only [step] at e; split at e <;> cases e
    exact ⟨⟨h.resolved, fun _ => rfl⟩, by simp only [cash, outflow, inflow]; omega⟩
  | donate =>
    simp only [step] at e; split at e <;> cases e
    exact same _ rfl rfl rfl rfl rfl
  | request => simp [step, nactive] at e
  | execute id evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · have q : executesPriced (decide (s.phase = .active)) age = false := by simp [executesPriced, nactive]
        simp only [q, Bool.false_eq_true, ite_false] at e
        cases e
        exact back _ _
  | cancel id qualifies interrupted owner armed age ok =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · cases e; exact back _ _
  | collectRequest id caller =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e
      exact same _ rfl rfl rfl rfl rfl
  | settleLocked o =>
    simp only [step, h.resolved] at e
    split at e
    · exact cohort t e
    · cases e
  | collectLocked holder index =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e
      exact same _ rfl rfl rfl rfl rfl
  | settleFees =>
    simp only [step] at e; cases e
    exact ⟨⟨h.resolved, h.free⟩, by simp only [outflow, inflow, Nat.add_zero]; exact cash_settle s⟩
  | claimFees =>
    simp only [step] at e; split at e <;> cases e
    exact same _ rfl rfl rfl rfl rfl
  | redeemResolved shares =>
    simp only [step] at e
    split at e <;> cases e
    rename_i c
    have m : s.margin = 0 := h.free c.2.2.1
    have total : s.total = s.supply := by simp [State.total, c.2.1]
    have le : shares * (LpModel.settleFees s).equity / s.total ≤ s.free + lpPart s.income s.carry + s.returned := by
      have q : (LpModel.settleFees s).equity = s.free + lpPart s.income s.carry + s.returned := by
        simp only [State.equity, LpModel.settleFees, m, Nat.add_zero]
      rw [q, total]
      refine Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ ?_)
      have := c.2.2.2.2
      omega
    exact paid _ _ le rfl rfl rfl rfl rfl
  | recoverOrphan =>
    simp only [step] at e
    split at e
    · split at e
      · cases e
      · cases e; exact paid _ _ within rfl rfl rfl rfl rfl
    · cases e
  | outsideBurn n =>
    simp only [step] at e; split at e <;> cases e
    exact same _ rfl rfl rfl rfl rfl
  | outsideDeposit n =>
    simp only [step] at e; cases e
    exact ⟨⟨h.resolved, h.free⟩, by simp only [cash, outflow, inflow]; omega⟩

/-- What the accepted steps of a run add and pay out. -/
def added : State → List Action → Nat
  | _, [] => 0
  | s, a :: rest => inflow s a + ((step s a).map (fun t => added t rest)).getD 0

def paidOut : State → List Action → Nat
  | _, [] => 0
  | s, a :: rest => outflow s a + ((step s a).map (fun t => paidOut t rest)).getD 0

/-- **After the resolution no cash appears or disappears.** Whatever follows, in any order: the cash at the
    end and everything paid out are the cash at the start, the pool's claim, the pool's parts of the fees
    and what was paid in from outside. The claim adds to the pool's cash; no step replaces it. -/
theorem cash_conserved {s t : State} (h : Ended s) (l : List Action) (e : run s l = some t) :
    cash t + paidOut s l = cash s + added s l := by
  induction l generalizing s with
  | nil => cases e; rfl
  | cons a rest ih =>
    obtain ⟨u, one, more⟩ := run_cons e
    have first := cash_step h a one
    have then' := ih first.1 more
    have := first.2
    simp only [added, paidOut, one, Option.map_some, Option.getD_some]
    omega

/-- The resolution of a pool that was never swept starts that account, with the whole buffer in it. -/
theorem resolution_cash {s t : State} (w : s.swept = false) (e : step s .resolve = some t) :
    Ended t ∧ cash t = cash s + s.buffer := by
  simp only [step] at e; split at e <;> cases e
  exact ⟨⟨rfl, fun x => absurd x (by simp [w])⟩, by simp only [cash]; omega⟩

end PerpUpG0004.LpModel
