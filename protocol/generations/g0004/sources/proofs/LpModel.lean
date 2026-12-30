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

/-- `a x b / d`, rounded up, and at most the largest word. -/
def scaled (a b d : Nat) : Nat := min (2 ^ 64 - 1) ((a * b + d - 1) / d)

/-- What stays in the pool for a position of value `V`: 3.33 times the value, rounded up, and at most the largest word. -/
def reserveOf (V : Nat) : Nat := scaled V 33300 10000

/-- What stays while anything is open: four times the larger open side or two and a half times the ceiling per side, whichever is
    more, both at the mark, and at least 1.025642 USDC. -/
def openReserveOf (side ceiling mark : Nat) : Nat :=
  max 1025642 (max (scaled (scaled side mark 1000000) 40000 10000) (scaled (scaled ceiling mark 1000000) 25000 10000))

/-- The free quote: capital `F`, as far as equity `E` stays above the margin `I` and above the reserve `K`. -/
def available (F E I K : Nat) : Nat := min (min F (E - I)) (E - K)

/-- Shares that end out of `x`. -/
def burnable (x T E Q : Nat) : Nat := if E = 0 then x else min x (Q * T / E)

/-- The exit fee on a payment of `g` for `b` of `T` shares: 0.2 %, rounded up, and none for the last share. -/
def feeOf (g b T : Nat) : Nat := if b = T then 0 else (g * 20 + 9999) / 10000

/-- Shares minted, or 0 for a return. -/
def minted (amount minOut T base : Nat) : Nat :=
  if T = 0 ∨ base = 0 ∨ 2 ^ 64 ≤ T + amount * T / base ∨ amount * T / base < minOut then 0
  else amount * T / base

/-- The same from equity, pending profit and the market's buffer. A sum that does not fit 64 bits sends
    everything back. -/
def mintedAt (amount minOut T E R B : Nat) : Nat := if 2 ^ 64 ≤ E + R + B then 0 else minted amount minOut T (E + R + B)

def costOf (m base T : Nat) : Nat := (m * base + T - 1) / T

/-- What the `m` new shares are worth right after a deposit that costs `c`, in a pool that had the equity `E` for `T` shares and
    loses `L` of it up to the look. The program computes with words, so an equity that does not fit counts as the largest one. -/
def worthAfter (m c T E L : Nat) : Nat := m * (min (E + c) (2 ^ 64 - 1) - L) / (T + m)

/-- What a deposit costs who leaves at once: the cost less what leaving would pay, the exit fee included. -/
def lossOf (m c T E L : Nat) : Nat := c - worthAfter m c T E L + feeOf (worthAfter m c T E L) m (T + m)

def lpPart (W c : Nat) : Nat := (W * 8000 + c) / 10000
def carryOf (W c : Nat) : Nat := (W * 8000 + c) % 10000

/-! ### Comparison of products -/

theorem wide_le_exact (aH aL bH bL : UInt64) :
    wideLe aH aL bH bL = decide (aH.toNat * 2 ^ 64 + aL.toNat ≤ bH.toNat * 2 ^ 64 + bL.toNat) := by
  have h1 := aL.toNat_lt
  have h2 := bL.toNat_lt
  rw [Bool.eq_iff_iff]
  simp only [wideLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  omega

/-- The program compares two products exactly, also above 64 bits. -/
theorem products_exact (a b c d : UInt64) :
    wideLe (productHigh a b) (a * b) (productHigh c d) (c * d) = decide (a.toNat * b.toNat ≤ c.toNat * d.toNat) := by
  rw [wide_le_exact, product_exact, product_exact]

/-! ### Policy values as numbers -/

theorem reserve_rate : Policy.LP_RESERVE_POSITION_BPS = 33300 ∧ Policy.LP_EXIT_FEE_BPS = 20 ∧ Policy.BPS = 10000 := by decide
theorem fee_share : LP_FEE_DEN = 5 ∧ LP_FEE_NUM = 4 ∧ Policy.LP_FEE_SHARE_BPS = 8000 := by decide
theorem request_slots : Policy.LP_CANCEL_MIN_SLOTS = 286 ∧ Policy.LP_RETURN_SLOTS = 3429 ∧ Policy.LP_OUTAGE_SLOTS = 3429
    ∧ Policy.LP_PRICE_WINDOW_SLOTS = 1500 := by decide

/-! ### Deposit -/

/-- **TH-23, deposit.** `mintedShares` is the rule of 11.2 in natural numbers. Zero means that the
    whole amount goes back; that includes every result that does not fit 64 bits. -/
theorem minted_exact (amount minOut T base : UInt64) :
    (mintedShares amount minOut T base).toNat = minted amount.toNat minOut.toNat T.toNat base.toNat := by
  have bl := base.toNat_lt
  have tl := T.toNat_lt
  by_cases hT : T = 0
  · subst hT; simp [mintedShares, minted]
  by_cases hb : base = 0
  · subst hb; simp [mintedShares, minted]
  have hT' : T.toNat ≠ 0 := fun h => hT ((zero_iff T).mpr h)
  have hb' : base.toNat ≠ 0 := fun h => hb ((zero_iff base).mpr h)
  have h0 : (T == 0 || base == 0) = false := by simp [hT, hb]
  unfold mintedShares minted
  simp only [h0, Bool.false_eq_true, ite_false, hT', hb', false_or]
  have ex := product_exact amount T
  have hpos := Nat.pos_of_ne_zero hb'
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

/-- **A deposit pays for a gain up to the look like for the buffer**, and a sum that does not fit mints nothing. -/
theorem join_exact (amount minOut T E R B U : UInt64) :
    (joinShares amount minOut T E R B U).toNat = mintedAt amount.toNat minOut.toNat T.toNat E.toNat R.toNat (B.toNat + U.toNat) := by
  have bl := B.toNat_lt
  have ul := U.toNat_lt
  have sum : (B + U).toNat = (B.toNat + U.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  unfold joinShares
  by_cases c : 2 ^ 64 ≤ B.toNat + U.toNat
  · have w : B + U < B := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
    have c' : 2 ^ 64 ≤ E.toNat + R.toNat + (B.toNat + U.toNat) := by omega
    simp [w, mintedAt, c']
  · have w : ¬ B + U < B := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
    simp only [w, ite_false]
    rw [deposit_exact, sum, Nat.mod_eq_of_lt (by omega)]

/-- Shares that are minted come from a sum of buffer and gain that fits. -/
theorem join_some {amount minOut T E R B U : UInt64} (h : joinShares amount minOut T E R B U ≠ 0) :
    joinShares amount minOut T E R B U = depositShares amount minOut T E R (B + U) ∧ (B + U).toNat = B.toNat + U.toNat := by
  have bl := B.toNat_lt
  have sum : (B + U).toNat = (B.toNat + U.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have w : ¬ B + U < B := fun w => h (by simp [joinShares, w])
  refine ⟨by simp [joinShares, w], ?_⟩
  rw [UInt64.lt_iff_toNat_lt, sum] at w
  have := U.toNat_lt
  omega

theorem mintedAt_some {amount minOut T E R B : Nat} (h : mintedAt amount minOut T E R B ≠ 0) :
    E + R + B < 2 ^ 64 ∧ mintedAt amount minOut T E R B = minted amount minOut T (E + R + B) := by
  unfold mintedAt at *
  split at h
  · exact absurd rfl h
  · rename_i c; exact ⟨by omega, by simp [c]⟩

theorem minted_bounds {amount minOut T base : Nat} (h : minted amount minOut T base ≠ 0) :
    0 < T ∧ 0 < base ∧ T + minted amount minOut T base < 2 ^ 64
      ∧ minOut ≤ minted amount minOut T base ∧ minted amount minOut T base * base ≤ amount * T := by
  unfold minted at *
  split at h
  · exact absurd rfl h
  · rename_i n
    have d := Nat.div_mul_le_self (amount * T) base
    simp only [n, ite_false]
    omega

/-- A deposit never costs more than its amount, never nothing, and never dilutes: the pool's value
    per share does not fall. -/
theorem cost_bounds {amount minOut T base : Nat} (h : minted amount minOut T base ≠ 0) :
    costOf (minted amount minOut T base) base T ≤ amount ∧ 0 < costOf (minted amount minOut T base) base T
      ∧ minted amount minOut T base * base ≤ costOf (minted amount minOut T base) base T * T := by
  obtain ⟨hT, hb, _, _, le⟩ := minted_bounds h
  have pos : 0 < minted amount minOut T base * base := Nat.mul_pos (Nat.pos_of_ne_zero h) hb
  unfold costOf
  generalize minted amount minOut T base * base = v at *
  have dm := Nat.div_add_mod (v + T - 1) T
  have ml := Nat.mod_lt (v + T - 1) hT
  rw [Nat.mul_comm] at dm
  refine ⟨?_, Nat.div_pos (by omega) hT, by omega⟩
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hT, Nat.succ_mul]
  omega

theorem cost_exact (amount minOut T base : UInt64) (h : mintedShares amount minOut T base ≠ 0) :
    (depositCost (mintedShares amount minOut T base) base T).toNat
      = costOf (mintedShares amount minOut T base).toNat base.toNat T.toNat := by
  have h' : minted amount.toNat minOut.toNat T.toNat base.toNat ≠ 0 := by
    rw [← minted_exact]; exact fun z => h ((zero_iff _).mpr z)
  obtain ⟨hT, _, _, _, le⟩ := minted_bounds h'
  have al := amount.toNat_lt
  unfold depositCost costOf
  apply quotient_up_exact _ _ _ hT
  rw [minted_exact]
  exact Nat.le_trans le (Nat.mul_le_mul_right _ (by omega))

/-! ### Redemption -/

theorem burnable_le (x T E Q : Nat) : burnable x T E Q ≤ x := by
  unfold burnable
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- **`scaledUp` is the quotient rounded up, or the largest word where that does not fit.** There is no premise about the
    amounts. -/
theorem scaled_exact (a b d : UInt64) (hd : 0 < d.toNat) : (scaledUp a b d).toNat = scaled a.toNat b.toNat d.toNat := by
  have ex := product_exact a b
  have dl := d.toNat_lt
  have top : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  unfold scaledUp scaled
  by_cases big : productHigh a b ≥ d
  · have ge : d.toNat ≤ (productHigh a b).toNat := UInt64.le_iff_toNat_le.mp big
    have : 2 ^ 64 - 1 ≤ (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
      rw [Nat.le_div_iff_mul_le hd]
      have := Nat.mul_le_mul_right (2 ^ 64) ge
      omega
    simp only [big, ite_true, top]
    omega
  have lt : (productHigh a b).toNat < d.toNat := Nat.lt_of_not_le fun h => big (UInt64.le_iff_toNat_le.mpr h)
  have small : a.toNat * b.toNat / d.toNat < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul hd, ← ex]
    have := (a * b).toNat_lt
    have := Nat.mul_le_mul_right (2 ^ 64) lt
    omega
  have q := quotient_exact a b d hd small
  have dm := Nat.div_add_mod (a.toNat * b.toNat) d.toNat
  have rl := Nat.mod_lt (a.toNat * b.toNat) hd
  have wrapped : (quotient a b d * d == a * b) = decide (a.toNat * b.toNat % d.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_mul, q,
      Nat.mul_comm _ d.toNat]
    generalize d.toNat * (a.toNat * b.toNat / d.toNat) = m at *
    omega
  have last : (quotient a b d == 0xffffffffffffffff) = decide (a.toNat * b.toNat / d.toNat = 2 ^ 64 - 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, q, top]
  simp only [big, ite_false, wrapped, last, Bool.or_eq_true, decide_eq_true_eq]
  have up : a.toNat * b.toNat % d.toNat = 0 → (a.toNat * b.toNat + d.toNat - 1) / d.toNat = a.toNat * b.toNat / d.toNat := fun z => by
    rw [Nat.div_eq_iff hd, Nat.mul_comm _ d.toNat]; omega
  have up' : a.toNat * b.toNat % d.toNat ≠ 0 → (a.toNat * b.toNat + d.toNat - 1) / d.toNat = a.toNat * b.toNat / d.toNat + 1 := fun z => by
    rw [Nat.div_eq_iff hd, Nat.add_mul, Nat.mul_comm _ d.toNat]; omega
  by_cases r0 : a.toNat * b.toNat % d.toNat = 0
  · rw [ite_eq_left (.inl r0), q, up r0]; omega
  by_cases l : a.toNat * b.toNat / d.toNat = 2 ^ 64 - 1
  · rw [ite_eq_left (.inr l), q, up' r0]; omega
  · rw [ite_eq_right (by simp [r0, l]), up' r0, UInt64.toNat_add, q, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega

/-- The program's reserve for the pool's own position is the rule's, for all values. -/
theorem reserve_exact (V : UInt64) : (reserveFor V).toNat = reserveOf V.toNat := scaled_exact V _ _ (by decide)

/-- Below the largest word nothing is lost by it. -/
theorem scaled_covers {a b d : Nat} (hd : 0 < d) (h : scaled a b d < 2 ^ 64 - 1) : a * b ≤ scaled a b d * d := by
  unfold scaled at *
  have e : min (2 ^ 64 - 1) ((a * b + d - 1) / d) = (a * b + d - 1) / d := by omega
  rw [e]
  have dm := Nat.div_add_mod (a * b + d - 1) d
  have rl := Nat.mod_lt (a * b + d - 1) hd
  rw [Nat.mul_comm] at dm
  omega

/-- The program's reserve for what is open is the rule's, for all words. -/
theorem open_reserve_exact (side ceiling mark : UInt64) :
    (openReserve side ceiling mark).toNat = openReserveOf side.toNat ceiling.toNat mark.toNat := by
  have p : Policy.POS_SCALE.toNat = 1000000 := rfl
  have b : Policy.BPS.toNat = 10000 := rfl
  have o : Policy.LP_RESERVE_OPEN_BPS.toNat = 40000 := rfl
  have c : Policy.LP_RESERVE_CEILING_BPS.toNat = 25000 := rfl
  have l : Policy.LP_RESERVE_LEAST.toNat = 1025642 := rfl
  have used := scaled_exact (scaledUp side mark Policy.POS_SCALE) Policy.LP_RESERVE_OPEN_BPS Policy.BPS (by decide)
  have room := scaled_exact (scaledUp ceiling mark Policy.POS_SCALE) Policy.LP_RESERVE_CEILING_BPS Policy.BPS (by decide)
  rw [scaled_exact side _ _ (by decide), p, b, o] at used
  rw [scaled_exact ceiling _ _ (by decide), p, b, c] at room
  unfold openReserve openReserveOf
  rw [← used, ← room]
  generalize scaledUp (scaledUp side mark Policy.POS_SCALE) Policy.LP_RESERVE_OPEN_BPS Policy.BPS = x
  generalize scaledUp (scaledUp ceiling mark Policy.POS_SCALE) Policy.LP_RESERVE_CEILING_BPS Policy.BPS = y
  have larger (a b : UInt64) : (if a < b then b else a).toNat = max a.toNat b.toNat := by
    simp only [UInt64.lt_iff_toNat_lt]
    split <;> omega
  dsimp only
  rw [larger, larger, l, Nat.max_comm]

theorem open_reserve_parts (side ceiling mark : Nat) :
    scaled (scaled side mark 1000000) 40000 10000 ≤ openReserveOf side ceiling mark ∧
      scaled (scaled ceiling mark 1000000) 25000 10000 ≤ openReserveOf side ceiling mark ∧ 1025642 ≤ openReserveOf side ceiling mark :=
  ⟨Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..), Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..),
    Nat.le_max_left ..⟩

/-- **What a reserve below the largest word covers**: four times the value of the larger open side, two and a half times that of
    the ceiling, and 1.025642 USDC. The mark is the price of 1,000,000 contracts. -/
theorem open_reserve_covers {side ceiling mark : Nat} (h : openReserveOf side ceiling mark < 2 ^ 64 - 1) :
    4 * (side * mark) ≤ openReserveOf side ceiling mark * 1000000 ∧
      5 * (ceiling * mark) ≤ 2 * (openReserveOf side ceiling mark * 1000000) ∧ 1025642 ≤ openReserveOf side ceiling mark := by
  obtain ⟨p1, p2, p3⟩ := open_reserve_parts side ceiling mark
  generalize openReserveOf side ceiling mark = K at *
  have h1 : scaled (scaled side mark 1000000) 40000 10000 < 2 ^ 64 - 1 := by omega
  have h2 : scaled (scaled ceiling mark 1000000) 25000 10000 < 2 ^ 64 - 1 := by omega
  have c1 := scaled_covers (by decide) h1
  have c2 := scaled_covers (by decide) h2
  have d1 := scaled_covers (a := side) (b := mark) (d := 1000000) (by decide) (by omega)
  have d2 := scaled_covers (a := ceiling) (b := mark) (d := 1000000) (by decide) (by omega)
  omega

theorem min_mono {a b c : Nat} (h : a ≤ b) : min c a ≤ min c b := by omega

/-- **What stays while anything is open carries any position up to the larger side.** For `q` contracts, at most `side`, a rate
    `im` of the initial margin of at most a half and a trading fee `fee` of at most a tenth: the initial margin, which is at least
    `MARKET_MIN_MM`, and the fee on all of them, each rounded up on the value rounded up, together are at most the reserve. The
    figures are those of a side that was not cut. A loss that the pool makes afterwards is not in it. -/
theorem open_reserve_carries {q side ceiling mark im fee : Nat} (le : q ≤ side) (hi : im ≤ Policy.MARKET_IM_BPS_2X.toNat)
    (hf : fee ≤ Policy.MARKET_TRADE_FEE_MAX_BPS.toNat) (h : openReserveOf side ceiling mark < 2 ^ 64 - 1) :
    max Policy.MARKET_MIN_MM.toNat (scaled (scaled q mark 1000000) im 10000) + scaled (scaled q mark 1000000) fee 10000 ≤
      openReserveOf side ceiling mark := by
  have e1 : Policy.MARKET_IM_BPS_2X.toNat = 5000 := rfl
  have e2 : Policy.MARKET_TRADE_FEE_MAX_BPS.toNat = 1000 := rfl
  have e3 : Policy.MARKET_MIN_MM.toNat = 1000000 := rfl
  rw [e1] at hi; rw [e2] at hf; rw [e3]
  have more : scaled q mark 1000000 ≤ scaled side mark 1000000 := by
    have m := Nat.mul_le_mul_right mark le
    exact min_mono (Nat.div_le_div_right (by omega))
  have four : 4 * scaled side mark 1000000 ≤ openReserveOf side ceiling mark := by
    have a := (open_reserve_parts side ceiling mark).1
    have c := scaled_covers (a := scaled side mark 1000000) (b := 40000) (d := 10000) (by decide) (by omega)
    omega
  have least := (open_reserve_parts side ceiling mark).2.2
  generalize openReserveOf side ceiling mark = K at *
  generalize scaled side mark 1000000 = W at *
  generalize scaled q mark 1000000 = V at *
  have rate {x most : Nat} (l : x ≤ most) : scaled V x 10000 ≤ (V * most + 9999) / 10000 := by
    have m := Nat.mul_le_mul_left V l
    have d : (V * x + 10000 - 1) / 10000 ≤ (V * most + 9999) / 10000 := Nat.div_le_div_right (by omega)
    exact Nat.le_trans (Nat.min_le_right _ _) d
  have r1 := rate hi
  have r2 := rate hf
  generalize scaled V im 10000 = a at *
  generalize scaled V fee 10000 = b at *
  rcases Nat.le_total 1000000 a with z | z
  · rw [Nat.max_eq_right z]; omega
  · rw [Nat.max_eq_left z]; omega

/-- What the program takes for free is the rule. -/
theorem available_exact (F E I K : UInt64) :
    (availableQuote F E I K).toNat = available F.toNat E.toNat I.toNat K.toNat := by
  unfold availableQuote available
  have low (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
    by_cases l : a ≤ b
    · have l' := UInt64.le_iff_toNat_le.mp l
      simp only [UInt64.min_def, l, ite_true]; omega
    · have l' : ¬ a.toNat ≤ b.toNat := fun z => l (UInt64.le_iff_toNat_le.mpr z)
      simp only [UInt64.min_def, l, ite_false]; omega
  have sub {a b : UInt64} (h : ¬ b > a) : (a - b).toNat = a.toNat - b.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h)
  have over {a b : UInt64} (h : b > a) : a.toNat < b.toNat := h
  by_cases k : K > E
  · have := over k; simp only [k, ite_true]; change 0 = _; omega
  by_cases i : I > E
  · have := over i
    simp only [k, i, ite_true, ite_false, low, sub k]; change min 0 _ = _; omega
  · simp only [k, i, ite_false, low, sub k, sub i]

/-- What is free is part of the capital, and with the margin or the reserve it is at most the equity. -/
theorem available_bounds (F E I K : Nat) : available F E I K ≤ F ∧ available F E I K ≤ E - I ∧ available F E I K ≤ E - K := by
  unfold available; omega

/-- **TH-20.** `burnedShares` is `min(x, floor(Q x T / E))`, and `x` for a pool without equity. -/
theorem burned_exact (x T E Q : UInt64) (within : Q.toNat ≤ E.toNat) :
    (burnedShares x T E Q).toNat = burnable x.toNat T.toNat E.toNat Q.toNat := by
  unfold burnedShares burnable
  by_cases z : E = 0
  · simp [z]
  have z' : E.toNat ≠ 0 := fun h => z ((zero_iff E).mpr h)
  have small : Q.toNat * T.toNat / E.toNat ≤ T.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ within)
  have q := quotient_exact Q T E (Nat.pos_of_ne_zero z') (by have := T.toNat_lt; omega)
  simp only [beq_iff_eq, z, z', ite_false, UInt64.min_def, UInt64.le_iff_toNat_le, q]
  split <;> omega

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

/-- **TH-21, first sentence.** What the burned shares are worth is at most what is free. -/
theorem payment_le_available (x T E Q : Nat) : burnable x T E Q * E / T ≤ Q := by
  rcases Nat.eq_zero_or_pos E with z | hE
  · subst z; simp
  have p : burnable x T E Q ≤ Q * T / E := by
    unfold burnable
    simp only [Nat.pos_iff_ne_zero.mp hE, ite_false]
    exact Nat.min_le_right _ _
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_comm T]
  exact Nat.le_trans (Nat.mul_le_mul_right E p) (Nat.div_mul_le_self _ _)

/-- Where nothing is free, no share ends. -/
theorem no_quote_no_burn {x T E : Nat} (some : E ≠ 0) : burnable x T E 0 = 0 := by simp [burnable, some]

/-- Enough is free for all of `x`: then all of it ends. -/
theorem burnable_full {x T E Q : Nat} (enough : x * E ≤ Q * T) : burnable x T E Q = x := by
  unfold burnable
  split
  · rfl
  · rename_i z
    exact Nat.min_eq_left ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).mpr enough)

theorem fee_le (g b T : Nat) : feeOf g b T ≤ g := by unfold feeOf; split <;> omega

theorem fee_exact (g b T : UInt64) : (exitFee g b T).toNat = feeOf g.toNat b.toNat T.toNat := by
  unfold exitFee feeOf
  by_cases z : b = T
  · simp [z]
  · have z' : b.toNat ≠ T.toNat := fun h => z (UInt64.toNat_inj.mp h)
    simp only [beq_iff_eq, z, z', ite_false]
    rw [reserve_rate.2.1, reserve_rate.2.2]
    have a : (20 : UInt64).toNat = 20 := rfl
    have b : (10000 : UInt64).toNat = 10000 := rfl
    rw [quotient_up_exact g 20 10000 (by rw [b]; decide) (by have := g.toNat_lt; rw [a, b]; omega), a, b]
    omega

/-- **A redemption that is not returned stays within what its holder signed.** The least payment and the most
    unpaid gain to give up were signed for all `shares`; each holds in proportion to the shares that end.
    Nothing is paid only with the holder's flag for it. -/
theorem executed_redemption (shares burned pay forfeit minOut maxForfeit flags : UInt64)
    (h : redemptionReturns shares burned pay forfeit minOut maxForfeit flags = false) :
    burned ≠ 0 ∧ minOut.toNat * burned.toNat ≤ pay.toNat * shares.toNat
      ∧ forfeit.toNat * shares.toNat ≤ maxForfeit.toNat * burned.toNat
      ∧ (pay = 0 → flags &&& 1 ≠ 0) := by
  simp only [redemptionReturns, products_exact, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  exact ⟨a, b, d, fun z => c.resolve_left (fun n => n z)⟩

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

/-! ### What a deposit costs who leaves at once -/

theorem less_exact (a b : UInt64) : (less a b).toNat = a.toNat - b.toNat := by
  unfold less
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    rw [UInt64.le_iff_toNat_le] at h
    change 0 = _
    omega
  · rw [ite_eq_right h]
    rw [UInt64.le_iff_toNat_le] at h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))

/-- **New shares are worth at most what they cost**, if the cost is at least their part of the equity. -/
theorem worth_le_cost {m c T E : Nat} (L : Nat) (paid : m * E ≤ c * T) : worthAfter m c T E L ≤ c := by
  unfold worthAfter
  refine Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_left _ _))) ?_)
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm T c, Nat.mul_comm m c]
  omega

/-- **The figure is at least one unit and at most the cost.** -/
theorem loss_bounds {m c T E : Nat} (L : Nat) (some' : 0 < T) (cost : 0 < c) (paid : m * E ≤ c * T) :
    1 ≤ lossOf m c T E L ∧ lossOf m c T E L ≤ c := by
  have a := worth_le_cost L paid
  have f := fee_le (worthAfter m c T E L) m (T + m)
  have g : 0 < worthAfter m c T E L → 0 < feeOf (worthAfter m c T E L) m (T + m) := fun w => by
    unfold feeOf
    rw [ite_eq_right (by omega)]
    omega
  unfold lossOf
  omega

/-- **`exitLoss` is that figure in natural numbers**, for a cost of at least the shares' part of the equity and a number of shares
    that fits; both hold for every deposit that mints (`minted_bounds`, `cost_bounds`). -/
theorem loss_exact (m c T E L : UInt64) (hT : 0 < T.toNat) (fits : T.toNat + m.toNat < 2 ^ 64)
    (paid : m.toNat * E.toNat ≤ c.toNat * T.toNat) : (exitLoss m c T E L).toNat = lossOf m.toNat c.toNat T.toNat E.toNat L.toNat := by
  have el := E.toNat_lt
  have cl := c.toNat_lt
  have after : (T + m).toNat = T.toNat + m.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have sum : (E + c).toNat = (E.toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have worth : (if E + c < E then (0xffffffffffffffff : UInt64) else E + c).toNat = min (E.toNat + c.toNat) (2 ^ 64 - 1) := by
    by_cases w : E.toNat + c.toNat < 2 ^ 64
    · have n : ¬ E + c < E := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
      rw [ite_eq_right n, sum]; omega
    · have n : E + c < E := by rw [UInt64.lt_iff_toNat_lt, sum]; omega
      rw [ite_eq_left n]
      change 2 ^ 64 - 1 = _
      omega
  have worth : (less (if E + c < E then (0xffffffffffffffff : UInt64) else E + c) L).toNat
      = min (E.toNat + c.toNat) (2 ^ 64 - 1) - L.toNat := by rw [less_exact, worth]
  have gross : (quotient m (less (if E + c < E then 0xffffffffffffffff else E + c) L) (T + m)).toNat
      = worthAfter m.toNat c.toNat T.toNat E.toNat L.toNat := by
    unfold worthAfter
    have small : m.toNat * (min (E.toNat + c.toNat) (2 ^ 64 - 1) - L.toNat) / (T.toNat + m.toNat)
        ≤ min (E.toNat + c.toNat) (2 ^ 64 - 1) - L.toNat :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
    rw [quotient_exact _ _ _ (by omega) (by rw [worth, after]; omega), worth, after]
  have le := worth_le_cost L.toNat paid
  have fee := fee_exact (quotient m (less (if E + c < E then 0xffffffffffffffff else E + c) L) (T + m)) m (T + m)
  have small := fee_le (worthAfter m.toNat c.toNat T.toNat E.toNat L.toNat) m.toNat (T.toNat + m.toNat)
  unfold exitLoss lossOf
  simp only
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [gross]; exact le)), fee, gross, after,
    Nat.mod_eq_of_lt (by omega)]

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

/-- An outage is exactly 3,429 slots without a publication in the pool's price account. -/
theorem outage_exact (slot posted : UInt64) : outage slot posted = true ↔ posted.toNat + 3429 ≤ slot.toNat := quiet_exact slot posted

/-- The table of 11.3. -/
theorem cancel_permitted (active qualifies interrupted owner : Bool) (age : UInt64) :
    cancelCode active qualifies interrupted owner age = 0 ↔
      (active = false ∧ owner = true) ∨ (active = true ∧ qualifies = false ∧
        (3429 ≤ age.toNat ∨ (286 ≤ age.toNat ∧ owner = true))) ∨
      (active = true ∧ qualifies = true ∧ owner = true ∧ (1500 ≤ age.toNat ∨ (interrupted = true ∧ 3429 ≤ age.toNat))) := by
  have a : age < 286 ↔ age.toNat < 286 := UInt64.lt_iff_toNat_lt
  have b : age < 3429 ↔ age.toNat < 3429 := UInt64.lt_iff_toNat_lt
  have c : age ≥ 3429 ↔ 3429 ≤ age.toNat := UInt64.le_iff_toNat_le
  have d : age ≥ 1500 ↔ 1500 ≤ age.toNat := UInt64.le_iff_toNat_le
  unfold cancelCode
  simp only [request_slots, a, b, c, d]
  cases active <;> cases qualifies <;> cases interrupted <;> cases owner <;>
    by_cases h : age.toNat < 286 <;> by_cases k : age.toNat < 3429 <;> by_cases x : 1500 ≤ age.toNat <;>
    by_cases l : 3429 ≤ age.toNat <;> by_cases m : 286 ≤ age.toNat <;>
    first
      | (exfalso; omega)
      | simp [h, k, x, l, m, errOwnerOnly, errTooEarly, errRoundExists]

/-- **TH-23.** The built check of a cancellation is rows C1 to C7 of the decision table of 11.3. Its
    outage is conditions 2 to 4 together, of which `cancelCode` judges the age itself. -/
theorem cancel_is_table (active qCancel quiet owner : Bool) (age : UInt64) :
    (cancelCode active qCancel quiet owner age).toNat =
      LpTable.cancel active qCancel (quiet && decide (3429 ≤ age.toNat)) owner age.toNat := by
  have a : age < 286 ↔ age.toNat < 286 := UInt64.lt_iff_toNat_lt
  have b : age < 3429 ↔ age.toNat < 3429 := UInt64.lt_iff_toNat_lt
  have c : age ≥ 3429 ↔ 3429 ≤ age.toNat := UInt64.le_iff_toNat_le
  have d : age ≥ 1500 ↔ 1500 ≤ age.toNat := UInt64.le_iff_toNat_le
  unfold cancelCode LpTable.cancel
  simp only [request_slots, a, b, c, d]
  cases active <;> cases qCancel <;> cases quiet <;> cases owner <;>
    by_cases h : age.toNat < 286 <;> by_cases k : age.toNat < 3429 <;> by_cases l : 3429 ≤ age.toNat <;>
    by_cases x : 1500 ≤ age.toNat <;>
    simp [h, k, l, x, errOwnerOnly, errTooEarly, errRoundExists] <;> omega

/-- **TH-23.** No state permits a cancellation and an execution at a price. A round in the price
    account qualifies for a cancellation too, and an outage leaves no usable evidence
    (`outage_has_no_evidence`). -/
theorem never_both (active qExecute qCancel outage usable owner : Bool) (age : Nat)
    (implies : qExecute = true → qCancel = true) (dead : outage = true → usable = false)
    (priced : LpTable.execute active qExecute usable age = .priced) :
    LpTable.cancel active qCancel outage owner age = 1435 := by
  unfold LpTable.execute at priced
  unfold LpTable.cancel
  cases active <;> cases qExecute <;> cases qCancel <;> cases outage <;> cases usable <;>
    by_cases x : 1500 ≤ age <;> simp_all <;> intro late <;> omega

/-- **TH-23.** As long as an execution prices the request and rounds arrive, a request with a
    qualifying round cannot be cancelled by anybody. -/
theorem qualified_is_final (owner : Bool) (age : UInt64) (priced : executesPriced true age = true) :
    cancelCode true true false owner age = 1435 := by
  have n : ¬ age ≥ 1500 := by
    simp only [executesPriced, request_slots, Bool.true_and, decide_eq_true_eq] at priced
    exact UInt64.not_le.mpr priced
  simp [cancelCode, request_slots, n, errRoundExists]

/-- **TH-23.** In an outage no evidence is usable: every round the price account can show was signed no
    later than it was posted, and usable evidence is at most 286 slots old. Execution and the
    owner's cancellation are never available together. -/
theorem outage_has_no_evidence (slot posted signed : UInt64)
    (h : outage slot posted = true) (s : signed.toNat ≤ posted.toNat) : 286 < slot.toNat - signed.toNat := by
  have := (outage_exact _ _).mp h
  omega

theorem older_exact (slot last limit : UInt64) : olderThan slot last limit = true ↔ last.toNat + limit.toNat < slot.toNat := by
  simp only [olderThan, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, GT.gt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  by_cases h : last.toNat ≤ slot.toNat
  · rw [age_exact h]; omega
  · omega

/-! ### Transition model of one pool -/

inductive Phase
  | active | windDown | resolved
  deriving DecidableEq

/-- `deposit` amounts are quote, redemption amounts shares. `maxForfeit` is of a redemption the most unpaid gain it gives up, and of
    a deposit the most that leaving at once may cost. A receipt has `pending = false`. -/
structure Request where
  id : Nat
  owner : Nat
  deposit : Bool
  amount : Nat
  minOut : Nat
  takeFree : Bool
  acceptZero : Bool
  maxForfeit : Nat
  pending : Bool
  owedQuote : Nat
  owedShares : Nat

/-- One pool with its escrows. `reserve` is what must stay in it: a pool value that the model takes as given. `rise` and `fall` are
    what the pool's position gains and loses from the mark to the look, given too. `income` is the fee income in Core's reward pot. `buffer` is the
    market's buffer pot while the market is not resolved, `returned` the same money from the resolution on,
    until a fee settlement takes it into the pool's capital, and `taken` what settlements took. `taken` is
    a record of the model alone. -/
structure State where
  phase : Phase
  swept : Bool
  supply : Nat
  free : Nat
  margin : Nat
  initial : Nat
  reserve : Nat
  profit : Nat
  rise : Nat
  fall : Nat
  /-- The buffer of the market, which is the pool's only after resolution. A joiner pays for it. -/
  buffer : Nat
  income : Nat
  returned : Nat
  taken : Nat
  carry : Nat
  depositEscrow : Nat
  shareEscrow : Nat
  feeEscrow : Nat
  pendingDeposit : Nat
  pendingRedeem : Nat
  owedQuote : Nat
  owedShares : Nat
  held : Nat
  requests : List Request

def State.equity (s : State) : Nat := s.free + s.margin
def State.quote (s : State) : Nat := available s.free s.equity s.initial s.reserve
/-- The part of the loss up to the look that the unpaid gain does not cover. -/
def State.drop (s : State) : Nat := s.fall - s.profit
/-- What shares are paid from: the equity at the worse of mark and look (`worth_is`). -/
def State.worth (s : State) : Nat := s.equity - s.drop

/-- **Shares are paid from the smaller of the equity at the mark and what the pool has at the look**, its unpaid gain included,
    and from nothing where that is below zero. -/
theorem worth_is (s : State) : s.worth = min s.equity (s.equity + s.profit - s.fall) := by
  unfold State.worth State.drop; omega

theorem worth_le (s : State) : s.worth ≤ s.equity := Nat.sub_le _ _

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
    requests := if oq = 0 ∧ om = 0 then rest else { r with pending := false, owedQuote := oq, owedShares := om } :: rest }

/-- The asset goes back unchanged. -/
def giveBack (s : State) (r : Request) (ok : Bool) : State :=
  if r.deposit then finish s r r.amount 0 ok ok else finish s r 0 r.amount ok ok

def State.counted (s : State) : Nat := if s.phase = .active then s.buffer else 0
/-- What a joiner pays for: the equity at the better of mark and look, the unpaid gain and the buffer. -/
def State.price (s : State) : Nat := s.equity + s.profit + (s.counted + s.rise)
def mintedFor (s : State) (r : Request) : Nat := mintedAt r.amount r.minOut s.supply s.equity s.profit (s.counted + s.rise)
def costFor (s : State) (r : Request) : Nat := costOf (mintedFor s r) s.price s.supply

/-- Whether a deposit cannot be filled as signed: it mints nothing, or leaving at once would cost more than its owner signed. -/
def depositReturns (s : State) (r : Request) : Bool :=
  mintedFor s r == 0 || decide (r.maxForfeit < lossOf (mintedFor s r) (costFor s r) s.supply s.equity s.drop)

/-- A deposit that cannot be filled as signed is returned. -/
def executeDeposit (s : State) (r : Request) (quoteOk sharesOk : Bool) : State :=
  let m := mintedFor s r
  let cost := costFor s r
  if m = 0 then giveBack s r quoteOk
  else if r.maxForfeit < lossOf m cost s.supply s.equity s.drop then giveBack s r quoteOk
  else
    finish { s with
      free := s.free + cost
      depositEscrow := s.depositEscrow - cost
      supply := s.supply + m
      shareEscrow := s.shareEscrow + m } r (r.amount - cost) m quoteOk sharesOk

def burnedFor (s : State) (r : Request) : Nat := burnable r.amount s.supply s.equity s.quote
/-- What the burned shares are worth, the fee that stays in the pool, and the payment. -/
def grossFor (s : State) (r : Request) : Nat := burnedFor s r * s.worth / s.supply
def feeFor (s : State) (r : Request) : Nat := feeOf (grossFor s r) (burnedFor s r) s.supply
def paymentFor (s : State) (r : Request) : Nat := grossFor s r - feeFor s r
def forfeitFor (s : State) (r : Request) : Nat :=
  burnedFor s r * (s.equity + s.profit) / s.supply - burnedFor s r * s.equity / s.supply

/-- Only a part of the shares would end, and the holder asked for all or nothing. -/
def scarce (s : State) (r : Request) : Bool := decide (burnedFor s r < r.amount) && !r.takeFree

/-- The pool has equity at the mark and none at the look: no share ends for that. -/
def goneAtLook (s : State) : Bool := s.worth == 0 && s.equity != 0

/-- Whether a redemption cannot be filled as signed: a signed bound is missed, or not all is free, or nothing is left at the look. -/
def redeemReturns (s : State) (r : Request) : Bool :=
  burnedFor s r == 0 || !decide (r.minOut * burnedFor s r ≤ paymentFor s r * r.amount) || (paymentFor s r == 0 && !r.acceptZero)
    || !decide (forfeitFor s r * r.amount ≤ r.maxForfeit * burnedFor s r) || scarce s r || goneAtLook s

def executeRedemption (s : State) (r : Request) (quoteOk sharesOk : Bool) : State :=
  if redeemReturns s r then giveBack s r sharesOk
  else
    finish { s with
      supply := s.supply - burnedFor s r
      shareEscrow := s.shareEscrow - burnedFor s r
      free := s.free - paymentFor s r
      depositEscrow := s.depositEscrow + paymentFor s r } r (paymentFor s r) (r.amount - burnedFor s r) quoteOk sharesOk

/-- Whether a request cannot be filled as signed. Then only its owner can execute it, who gets the asset back. -/
def unfilled (s : State) (r : Request) : Bool := if r.deposit then depositReturns s r else redeemReturns s r

/-- Whether the look is too far from the mark for anybody but the owner: the way there costs the owner more than the exit fee's
    part of what the shares are priced from. -/
def far (s : State) (r : Request) : Bool :=
  if r.deposit then decide ((s.equity + s.profit + s.counted) * 20 < s.rise * 10000) else decide (s.equity * 20 < s.drop * 10000)

/-- One step. The last two are not steps of this program: anybody can take them with the Token program or
    with Core. A refusal is `none`. Evidence, valuation and Core's freshness are given as flags. -/
inductive Action
  /-- Trading and Core operations before the resolution; fee income only grows. -/
  | market (free margin initial reserve profit rise fall fees buffer : Nat)
  | windDown
  | resolve
  /-- The last resolved claim: the pool is paid `claimed` of its gain and its margin is free again. What
      it holds stays: the claim adds to it. -/
  | sweep (claimed fees : Nat)
  /-- Unsolicited tokens sent to the escrows. -/
  | donate (deposit shares fee : Nat)
  | request (r : Request)
  | execute (id caller : Nat) (evidence : Bool) (age : UInt64) (quoteOk sharesOk : Bool)
  | cancel (id : Nat) (qualifies interrupted owner : Bool) (age : UInt64) (ok : Bool)
  | collectRequest (id caller : Nat)
  | settleFees
  | claimFees
  | redeemResolved (shares : Nat)
  | recoverOrphan
  /-- A holder burns shares with the Token program. -/
  | outsideBurn (shares : Nat)
  /-- Somebody pays quote into the portfolio of the pool, for nothing. -/
  | outsideDeposit (amount : Nat)

/-- Steps that change the supply of shares or the equity from outside the program. -/
def isOutside : Action → Bool
  | .outsideBurn _ => true
  | .outsideDeposit _ => true
  | _ => false

def find (s : State) (id : Nat) : Option Request := s.requests.find? (fun r => r.id == id)

def step (s : State) : Action → Option State
  | .market free margin initial reserve profit rise fall fees buffer =>
    if s.swept = true ∨ s.phase = .resolved then none else some { s with free, margin, initial, reserve, profit, rise, fall, buffer, income := s.income + fees }
  | .windDown => if s.phase = .active then some { s with phase := .windDown } else none
  | .resolve =>
    if s.phase = .windDown then some { s with phase := .resolved, returned := s.returned + s.buffer, buffer := 0 } else none
  | .sweep claimed fees =>
    if s.phase = .resolved ∧ s.swept = false then
      some { s with swept := true, free := s.free + s.margin + claimed, margin := 0, initial := 0, reserve := 0, profit := 0, rise := 0, fall := 0, income := s.income + fees }
    else none
  | .donate d m f =>
    if s.shareEscrow + m ≤ s.supply then
      some { s with
        depositEscrow := s.depositEscrow + d
        shareEscrow := s.shareEscrow + m
        feeEscrow := s.feeEscrow + f }
    else none
  | .request r =>
    if s.phase = .active ∧ 0 < r.amount ∧ find s r.id = none ∧ (r.deposit = false → s.shareEscrow + r.amount ≤ s.supply) then
      some { s with
        depositEscrow := s.depositEscrow + (if r.deposit then r.amount else 0)
        shareEscrow := s.shareEscrow + (if r.deposit then 0 else r.amount)
        pendingDeposit := s.pendingDeposit + (if r.deposit then r.amount else 0)
        pendingRedeem := s.pendingRedeem + (if r.deposit then 0 else r.amount)
        requests := { r with pending := true, owedQuote := 0, owedShares := 0 } :: s.requests }
    else none
  | .execute id caller evidence age quoteOk sharesOk =>
    match find s id with
    | none => none
    | some r =>
      if r.pending = false then none
      else if executesPriced (s.phase = .active) age then
        if evidence = false then none
        else if (unfilled (LpModel.settleFees s) r = true ∨ far (LpModel.settleFees s) r = true) ∧ caller ≠ r.owner then none
        else if r.deposit then some (executeDeposit (LpModel.settleFees s) r quoteOk sharesOk)
        else some (executeRedemption (LpModel.settleFees s) r quoteOk sharesOk)
      else some (giveBack s r (if r.deposit then quoteOk else sharesOk))
  | .cancel id qualifies interrupted owner age ok =>
    match find s id with
    | none => none
    | some r =>
      if r.pending = false ∨ cancelCode (s.phase = .active) qualifies interrupted owner age ≠ 0 ∨ (owner = true ∧ ok = false) then none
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
  | .settleFees => some (LpModel.settleFees s)
  | .claimFees =>
    if min s.held s.feeEscrow = 0 then none
    else some { s with held := s.held - min s.held s.feeEscrow, feeEscrow := s.feeEscrow - min s.held s.feeEscrow }
  | .redeemResolved shares =>
    if s.phase = .resolved ∧ s.swept = true ∧ 0 < shares ∧ shares + s.shareEscrow ≤ s.supply then
      let t := LpModel.settleFees s
      some { t with free := t.free - shares * t.equity / t.supply, supply := t.supply - shares }
    else none
  | .recoverOrphan =>
    if s.supply = 0 ∧ s.pendingDeposit = 0 ∧ s.pendingRedeem = 0 ∧ s.owedQuote = 0 ∧ s.owedShares = 0 ∧ s.phase = .resolved then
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

structure Inv (s : State) : Prop where
  ids : (s.requests.map (·.id)).Nodup
  deposits : s.pendingDeposit = sumOf depositPart s.requests
  redemptions : s.pendingRedeem = sumOf redeemPart s.requests
  quotes : s.owedQuote = sumOf quotePart s.requests
  shares : s.owedShares = sumOf sharesPart s.requests
  depositEscrow : s.pendingDeposit + s.owedQuote ≤ s.depositEscrow
  shareEscrow : s.pendingRedeem + s.owedShares ≤ s.shareEscrow
  supply : s.shareEscrow ≤ s.supply
  fee : s.held ≤ s.feeEscrow
  carry : s.carry < 10000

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
    (supply : s.shareEscrow ≤ s.supply)
    (fee : s.held ≤ s.feeEscrow) (carry : s.carry < 10000) :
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
    all_goals first | assumption | omega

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
      h.supply h.fee h.carry

theorem executeDeposit_inv {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true)
    (dep : r.deposit = true) (qo mo : Bool) : Inv (executeDeposit s r qo mo) := by
  have p := part_le h mem pend
  have a := h.depositEscrow
  have b := h.shareEscrow
  have c := h.supply
  unfold executeDeposit
  by_cases z : mintedFor s r = 0
  · simp only [z, ite_true]; exact giveBack_inv h mem pend _
  · have same : mintedFor s r = minted r.amount r.minOut s.supply s.price := (mintedAt_some z).2
    have cost : costFor s r ≤ r.amount := by
      unfold costFor; rw [same]; exact (cost_bounds (same ▸ z)).1
    simp only [z, ite_false]
    split
    · exact giveBack_inv h mem pend _
    simp only [dep, ite_true] at p
    refine finish_inv h.ids mem pend h.deposits h.redemptions h.quotes h.shares ?_ ?_ ?_
      h.fee h.carry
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
    have le := burnable_le r.amount s.supply s.equity s.quote
    exact finish_inv h.ids mem pend h.deposits h.redemptions h.quotes h.shares
      (by simp only [dep, Bool.false_eq_true, ite_false]; omega)
      (by simp only [dep, Bool.false_eq_true, ite_false, burnedFor]; omega)
      (by simp only [burnedFor]; omega) h.fee h.carry

/-- **TH-23.** Every step keeps the invariant: escrows and counters. -/
theorem step_inv {s t : State} (h : Inv s) (a : Action) (e : step s a = some t) : Inv t := by
  cases a with
  | market free margin initial reserve profit rise fall fees buffer =>
    simp only [step] at e; split at e
    · cases e
    · cases e; exact { h with }
  | windDown => simp only [step] at e; split at e <;> cases e; exact { h with }
  | resolve => simp only [step] at e; split at e <;> cases e; exact { h with }
  | sweep c fees => simp only [step] at e; split at e <;> cases e; exact { h with }
  | donate d m f =>
    have a := h.depositEscrow
    have b := h.shareEscrow
    have g := h.fee
    simp only [step] at e; split at e <;> cases e
    exact { h with
      depositEscrow := by simp only; omega
      shareEscrow := by simp only; omega
      supply := by simpa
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
        supply := ?_ }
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
    · cases e
  | execute id caller evidence age qo mo =>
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
            · cases e
            split at e
            · rename_i d; cases e; exact executeDeposit_inv hs mem pend d _ _
            · rename_i d
              cases e
              exact executeRedemption_inv hs mem pend (by simpa using d) _ _
        · cases e; exact giveBack_inv h mem pend _
  | cancel id qualifies interrupted owner age ok =>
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
          supply := ?_ }
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · simp only; omega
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
  { phase := .active, swept := false, supply, free, margin := 0, initial := 0, reserve := 0, profit := 0, rise := 0, fall := 0, buffer, income := 0, returned := 0,
    taken := 0, carry := 0, depositEscrow := 0, shareEscrow := 0, feeEscrow := 0, pendingDeposit := 0, pendingRedeem := 0,
    owedQuote := 0, owedShares := 0, held := 0, requests := [] }

theorem start_inv (supply free buffer : Nat) : Inv (start supply free buffer) := by
  constructor <;> simp [start, sumOf]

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
    (nm : ∀ f m i v p u l g b, a ≠ .market f m i v p u l g b) (nw : a ≠ .windDown) (nr : a ≠ .resolve) : keepsBuffer s t := by
  cases a with
  | market f m i v p u l g b => exact absurd rfl (nm f m i v p u l g b)
  | windDown => exact absurd rfl nw
  | resolve => exact absurd rfl nr
  | sweep f g => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | donate => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | request => simp only [step] at e; split at e <;> cases e; exact ⟨rfl, rfl, rfl, fun z => ⟨z, rfl⟩⟩
  | execute id caller evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · split at e
        · split at e
          · cases e
          · split at e
            · cases e
            split at e
            · cases e; exact keeps_trans (keeps_settle s) (keeps_deposit _ _ _ _)
            · cases e; exact keeps_trans (keeps_settle s) (keeps_redemption _ _ _ _)
        · cases e; exact keeps_giveBack _ _ _
  | cancel id qualifies interrupted owner age ok =>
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
  by_cases nm : ∃ f m i v p u l g b, a = .market f m i v p u l g b
  · obtain ⟨f, m, i, v, p, u, l, g, b, rfl⟩ := nm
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
  have k := step_keeps_buffer a e (fun f m i v p u l g b x => nm ⟨f, m, i, v, p, u, l, g, b, x⟩) nw nr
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
    have nm : ∀ f m i v q u l g b, a ≠ .market f m i v q u l g b := fun f m i v q u l g b x => by subst x; simp [step, first.1] at one
    have k := step_keeps_buffer a one nm nw nr
    exact ⟨k.1.trans first.1, k.2.1.trans first.2.1, k.2.2.1.trans first.2.2⟩

/-- **TH-23.** The escrow invariants of section 5.4 in every reachable state. -/
theorem escrows_cover {supply free buffer : Nat} {l : List Action} {s : State} (e : run (start supply free buffer) l = some s) :
    s.pendingDeposit + s.owedQuote ≤ s.depositEscrow ∧ s.pendingRedeem + s.owedShares ≤ s.shareEscrow
      ∧ s.held ≤ s.feeEscrow := by
  have h := run_inv (start_inv supply free buffer) l e
  exact ⟨h.depositEscrow, h.shareEscrow, h.fee⟩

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

/-- **TH-21.** A payment is at most what is free: at most the pool's capital, and what stays covers the margin
    and the reserve. -/
theorem payment_free (s : State) (r : Request) :
    paymentFor s r ≤ s.quote ∧ paymentFor s r ≤ s.free ∧ paymentFor s r + s.reserve ≤ max s.equity s.reserve := by
  have a : grossFor s r ≤ s.quote :=
    Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (worth_le s))) (payment_le_available _ _ _ _)
  have b := available_bounds s.free s.equity s.initial s.reserve
  have c : paymentFor s r ≤ grossFor s r := Nat.sub_le _ _
  unfold State.quote at *
  omega

/-- **TH-21.** Where nothing is free a redemption takes nothing: all shares go back, also if the holder
    accepted zero. -/
theorem dry_redemption {s : State} {r : Request} (hq : s.quote = 0) (some : s.equity ≠ 0) (qo mo : Bool) :
    executeRedemption s r qo mo = giveBack s r mo := by
  have z : burnedFor s r = 0 := by unfold burnedFor; rw [hq]; exact no_quote_no_burn some
  simp [executeRedemption, redeemReturns, z]

/-- **While enough is free the amounts are those of a redemption in full:** the shares to burn are all that were asked for, and
    the payment is their whole part of the equity at the worse of mark and look, less the exit fee. The one premise is that
    `quote` covers them at the mark. The statement is about these two amounts and does not say that the execution goes
    through: the signed limits can still return the request, and so does a pool that has equity at the mark and nothing at
    the look. -/
theorem full_redemption {s : State} {r : Request} (enough : r.amount * s.equity ≤ s.quote * s.supply) :
    burnedFor s r = r.amount
      ∧ paymentFor s r = r.amount * s.worth / s.supply - feeOf (r.amount * s.worth / s.supply) r.amount s.supply := by
  have b : burnedFor s r = r.amount := burnable_full enough
  exact ⟨b, by simp only [paymentFor, feeFor, grossFor, b]⟩

/-- Burned and returned shares are the shares asked for, and the escrow and the supply give up what is burned. -/
theorem redemption_shares {s : State} {r : Request} (goes : redeemReturns s r = false) (mem : r.amount ≤ s.shareEscrow)
    (cover : s.shareEscrow ≤ s.supply) (qo mo : Bool) :
    burnedFor s r + (r.amount - burnedFor s r) = r.amount
      ∧ (executeRedemption s r qo mo).supply + burnedFor s r = s.supply
      ∧ (executeRedemption s r qo mo).shareEscrow + burnedFor s r + (r.amount - burnedFor s r)
          = s.shareEscrow + ((executeRedemption s r qo mo).owedShares - s.owedShares) := by
  have le : burnedFor s r ≤ r.amount := burnable_le _ _ _ _
  unfold executeRedemption
  rw [goes]
  simp only [Bool.false_eq_true, ite_false, finish]
  cases mo <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- **A request for all or nothing never ends in part**: if an execution burns, it burns all the shares. -/
theorem all_or_nothing {s : State} {r : Request} (goes : redeemReturns s r = false) (all : r.takeFree = false) :
    burnedFor s r = r.amount := by
  have le : burnedFor s r ≤ r.amount := burnable_le _ _ _ _
  simp only [redeemReturns, scarce, all, Bool.or_eq_false_iff, Bool.not_false, Bool.and_true, decide_eq_false_iff_not] at goes
  omega

/-- **A request that cannot be filled as signed stays**: whoever else executes it at a price is refused, so nothing changes. -/
theorem unfilled_kept {s : State} {id caller : Nat} {r : Request} {age : UInt64} {qo so evidence : Bool} (f : find s id = some r)
    (priced : executesPriced (s.phase = .active) age = true) (w : unfilled (LpModel.settleFees s) r = true)
    (other : caller ≠ r.owner) : step s (.execute id caller evidence age qo so) = none := by
  simp [step, f, priced, w, other]

/-- **Its owner gets the asset back** by executing it, a deposit as well as a redemption. -/
theorem unfilled_returned {s : State} {r : Request} (w : unfilled s r = true) (qo so : Bool) :
    (if r.deposit then executeDeposit s r qo so else executeRedemption s r qo so) = giveBack s r (if r.deposit then qo else so) := by
  unfold unfilled at w
  split at w
  · rename_i d
    simp only [d, ite_true]
    simp only [depositReturns, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at w
    unfold executeDeposit
    dsimp only
    split
    · rfl
    · rename_i z
      rw [ite_eq_left (w.resolve_left z)]
  · rename_i d
    simp only [d, executeRedemption, w, ite_true]
    simp

/-- **An accepted execution by somebody else fills the request within its signed terms**, if it is priced. -/
theorem stranger_fills {s t : State} {id caller : Nat} {r : Request} {age : UInt64} {qo so evidence : Bool} (f : find s id = some r)
    (priced : executesPriced (s.phase = .active) age = true) (other : caller ≠ r.owner)
    (e : step s (.execute id caller evidence age qo so) = some t) : unfilled (LpModel.settleFees s) r = false := by
  refine Bool.eq_false_iff.mpr fun w => ?_
  rw [unfilled_kept f priced w other] at e
  cases e

/-- **Where the look is too far from the mark, the request stays**: whoever else executes it at a price is refused. -/
theorem far_kept {s : State} {id caller : Nat} {r : Request} {age : UInt64} {qo so evidence : Bool} (f : find s id = some r)
    (priced : executesPriced (s.phase = .active) age = true) (w : far (LpModel.settleFees s) r = true)
    (other : caller ≠ r.owner) : step s (.execute id caller evidence age qo so) = none := by
  simp [step, f, priced, w, other]

/-- **An accepted execution by somebody else costs the owner at most the exit fee's part** on the way from the mark to the look. -/
theorem stranger_near {s t : State} {id caller : Nat} {r : Request} {age : UInt64} {qo so evidence : Bool} (f : find s id = some r)
    (priced : executesPriced (s.phase = .active) age = true) (other : caller ≠ r.owner)
    (e : step s (.execute id caller evidence age qo so) = some t) : far (LpModel.settleFees s) r = false := by
  refine Bool.eq_false_iff.mpr fun w => ?_
  rw [far_kept f priced w other] at e
  cases e

/-- **When the window is over, or the market does not run any more, anybody can end it**: the asset goes back, whoever executes. -/
theorem late_returned {s : State} {id caller : Nat} {r : Request} {age : UInt64} {qo so evidence : Bool} (f : find s id = some r)
    (pend : r.pending = true) (late : executesPriced (s.phase = .active) age = false) :
    step s (.execute id caller evidence age qo so) = some (giveBack s r (if r.deposit then qo else so)) := by
  simp [step, f, pend, late]

/-- **A deposit that is not returned costs who leaves at once at most what its owner signed**, and at least one unit: a signed
    zero refuses every purchase. -/
theorem deposit_loss {s : State} {r : Request} (z : mintedFor s r ≠ 0) :
    1 ≤ lossOf (mintedFor s r) (costFor s r) s.supply s.equity s.drop
      ∧ lossOf (mintedFor s r) (costFor s r) s.supply s.equity s.drop ≤ costFor s r ∧ costFor s r ≤ r.amount
      ∧ (r.maxForfeit < lossOf (mintedFor s r) (costFor s r) s.supply s.equity s.drop →
          ∀ qo so, executeDeposit s r qo so = giveBack s r qo) := by
  have same : mintedFor s r = minted r.amount r.minOut s.supply s.price := (mintedAt_some z).2
  have b := minted_bounds (same ▸ z)
  have c := cost_bounds (same ▸ z)
  rw [← same] at c
  have part : mintedFor s r * s.equity ≤ costFor s r * s.supply :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by unfold State.price; omega)) c.2.2
  have l := loss_bounds s.drop b.1 c.2.1 part
  exact ⟨l.1, l.2, c.1, fun over qo so => by simp only [executeDeposit, over, ite_true, ite_self]⟩

/-- **TH-23.** An executed redemption gives up at most the amount stored in the request, in proportion to
    the shares that end, and its payment meets the least one in the same proportion. -/
theorem forfeit_bounded {s : State} {r : Request} (h : redeemReturns s r = false) :
    forfeitFor s r * r.amount ≤ r.maxForfeit * burnedFor s r ∧ r.minOut * burnedFor s r ≤ paymentFor s r * r.amount := by
  simp only [redeemReturns, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.1.1.1.2⟩

/-! ### The last holder -/

/-- **Whoever holds every share gets all that the pool is worth, and not the buffer.** With the pool's money free
    and an execution that does not return the request, the last holder is paid the whole equity at the worse of mark and look,
    no share remains, and the buffer pot of the market is as before. A pool without a position moves nowhere up to the look
    and pays the whole equity. The premises: the request is for every share, there are shares, the whole equity is free
    (`money`), and the execution is accepted (`goes`). While anything is open in the market a reserve above zero stays, so a
    pool with equity meets `money` only when nothing is open: the statement says nothing of a pool with equity that holds
    a position. -/
theorem last_holder {s : State} {r : Request} (all : r.amount = s.supply)
    (shares : 0 < s.supply) (money : s.equity ≤ s.quote) (goes : redeemReturns s r = false) (qo so : Bool) :
    paymentFor s r = s.worth ∧ (s.fall ≤ s.profit → s.worth = s.equity) ∧ (executeRedemption s r qo so).supply = 0
      ∧ (executeRedemption s r qo so).buffer = s.buffer := by
  have burned : burnedFor s r = s.supply := by
    rw [← all]
    exact burnable_full (by rw [all, Nat.mul_comm]; exact Nat.mul_le_mul_right _ money)
  have gross : grossFor s r = s.worth := by unfold grossFor; rw [burned, Nat.mul_div_cancel_left _ shares]
  refine ⟨?_, fun h => by unfold State.worth State.drop; omega, ?_, ?_⟩
  · simp [paymentFor, feeFor, feeOf, gross, burned]
  · unfold executeRedemption
    rw [goes]
    simp [finish, burned]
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
  | .settleFees | .redeemResolved _ | .recoverOrphan => lpPart s.income s.carry
  | _ => 0

/-- What an accepted step pays out of it. -/
def outflow (s : State) : Action → Nat
  | .redeemResolved shares => shares * (LpModel.settleFees s).equity / s.supply
  | .recoverOrphan => (LpModel.settleFees s).quote
  | _ => 0

/-- What a step of a market that ended keeps: it stays ended, and a pool that was swept holds no margin. -/
structure Ended (s : State) : Prop where
  resolved : s.phase = .resolved
  free : s.swept = true → s.margin = 0

theorem cash_settle (s : State) : cash (LpModel.settleFees s) = cash s + lpPart s.income s.carry := by
  simp only [cash, LpModel.settleFees]; omega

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
  have within : (LpModel.settleFees s).quote ≤ s.free + lpPart s.income s.carry + s.returned := (available_bounds _ _ _ _).1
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
  | execute id caller evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · split at e
      · cases e
      · have q : executesPriced (decide (s.phase = .active)) age = false := by simp [executesPriced, nactive]
        simp only [q, Bool.false_eq_true, ite_false] at e
        cases e
        exact back _ _
  | cancel id qualifies interrupted owner age ok =>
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
    have m : s.margin = 0 := h.free c.2.1
    have le : shares * (LpModel.settleFees s).equity / s.supply ≤ s.free + lpPart s.income s.carry + s.returned := by
      have q : (LpModel.settleFees s).equity = s.free + lpPart s.income s.carry + s.returned := by
        simp only [State.equity, LpModel.settleFees, m, Nat.add_zero]
      rw [q]
      refine Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ ?_)
      have := c.2.2.2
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

/-! ### Nobody who stays loses to somebody who leaves or joins -/

/-- The equity per share of `t` is at least that of `s`, as a comparison of products. -/
def Holds (s t : State) : Prop := s.equity * t.supply ≤ t.equity * s.supply

theorem holds_more {s t : State} (e : s.equity ≤ t.equity) (n : t.supply ≤ s.supply) : Holds s t := Nat.mul_le_mul e n

theorem holds_trans {s u t : State} (a : Holds s u) (b : Holds u t) (none : u.supply = 0 → t.supply = 0) : Holds s t := by
  unfold Holds at *
  rcases Nat.eq_zero_or_pos u.supply with z | p
  · rw [none z]; simp
  · refine Nat.le_of_mul_le_mul_left ?_ p
    calc u.supply * (s.equity * t.supply) = s.equity * u.supply * t.supply := by ac_rfl
      _ ≤ u.equity * s.supply * t.supply := Nat.mul_le_mul_right _ a
      _ = u.equity * t.supply * s.supply := by ac_rfl
      _ ≤ t.equity * u.supply * s.supply := Nat.mul_le_mul_right _ b
      _ = u.supply * (t.equity * s.supply) := by ac_rfl

/-- A payment of at most the leaver's part leaves every remaining share its equity. -/
theorem holds_leave {E T b pay : Nat} (fair : pay * T ≤ b * E) : E * (T - b) ≤ (E - pay) * T := by
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm E b]
  omega

/-- **The equity per remaining share does not fall through a redemption.** The exit fee stays in the pool:
    what leaves is the payment, and it and the fee are together the rounded part of the burned shares. -/
theorem redemption_holds {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true)
    (redeem : r.deposit = false) (qo mo : Bool) : Holds s (executeRedemption s r qo mo) := by
  have p := (part_le h mem pend).2
  simp only [redeem, Bool.false_eq_true, ite_false] at p
  have a := h.shareEscrow
  have b := h.supply
  have le : burnedFor s r ≤ r.amount := burnable_le _ _ _ _
  unfold executeRedemption
  split
  · exact holds_more (by simp [giveBack, redeem, finish, State.equity]) (by simp [giveBack, redeem, finish])
  · have gross : grossFor s r * s.supply ≤ burnedFor s r * s.equity :=
      Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ (worth_le s))
    have fair : paymentFor s r * s.supply ≤ burnedFor s r * s.equity :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) gross
    have free : paymentFor s r ≤ s.free := (payment_free s r).2.1
    have e : s.free - paymentFor s r + s.margin = s.equity - paymentFor s r := by unfold State.equity; omega
    unfold Holds
    simp only [finish]
    change s.equity * (s.supply - burnedFor s r) ≤ (s.free - paymentFor s r + s.margin) * s.supply
    rw [e]
    exact holds_leave fair

/-- A deposit pays at least the equity of the shares it gets. -/
theorem deposit_holds (s : State) (r : Request) (qo mo : Bool) : Holds s (executeDeposit s r qo mo) := by
  have back : Holds s (giveBack s r qo) := by
    refine holds_more ?_ ?_ <;> (unfold giveBack; split <;> exact Nat.le_refl _)
  unfold executeDeposit
  by_cases z : mintedFor s r = 0
  · simp only [z, ite_true]; exact back
  · have same : mintedFor s r = minted r.amount r.minOut s.supply s.price := (mintedAt_some z).2
    have cost : mintedFor s r * s.price ≤ costFor s r * s.supply := by
      unfold costFor; rw [same]; exact (cost_bounds (same ▸ z)).2.2
    simp only [z, ite_false]
    split
    · exact back
    generalize costFor s r = c at *
    generalize mintedFor s r = m at *
    unfold Holds
    simp only [finish]
    change s.equity * (s.supply + m) ≤ (s.free + c + s.margin) * s.supply
    have e : s.free + c + s.margin = s.equity + c := by unfold State.equity; omega
    have part : m * s.equity ≤ m * s.price := Nat.mul_le_mul_left _ (by unfold State.price; omega)
    rw [e, Nat.mul_add, Nat.add_mul, Nat.mul_comm s.equity m]
    omega

/-- Trading and prices change the pool's equity; everything else here is a step of the program, of the wind-down
    or of somebody who gives. -/
def isTrading : Action → Bool
  | .market .. => true
  | _ => false

/-- **No step of the program lowers the equity per share.** Not in the statement: trading and the price. The
    recovery of an ownerless pool takes the equity of a pool without a share. -/
theorem step_holds {s t : State} (h : Inv s) (a : Action) (n : isTrading a = false) (e : step s a = some t) : Holds s t := by
  have fees : Holds s (LpModel.settleFees s) :=
    holds_more (by simp only [State.equity, LpModel.settleFees]; omega) (Nat.le_refl _)
  have back (r : Request) (ok : Bool) : Holds s (giveBack s r ok) := by
    refine holds_more ?_ ?_ <;> (unfold giveBack; split <;> exact Nat.le_refl _)
  have still (u : State) (f : u.free = s.free) (m : u.margin = s.margin) (n : u.supply = s.supply) : Holds s u := by
    simp only [Holds, State.equity, f, m, n]; exact Nat.le_refl _
  cases a with
  | market => cases n
  | windDown => simp only [step] at e; split at e <;> cases e; exact still _ rfl rfl rfl
  | resolve => simp only [step] at e; split at e <;> cases e; exact still _ rfl rfl rfl
  | sweep => simp only [step] at e; split at e <;> cases e; exact holds_more (by simp only [State.equity]; omega) (Nat.le_refl _)
  | donate => simp only [step] at e; split at e <;> cases e; exact still _ rfl rfl rfl
  | request => simp only [step] at e; split at e <;> cases e; exact still _ rfl rfl rfl
  | execute id caller evidence age qo mo =>
    simp only [step] at e
    split at e
    · cases e
    · rename_i r hf
      split at e
      · cases e
      · rename_i np
        split at e
        · split at e
          · cases e
          · have hs := settleFees_inv h
            split at e
            · cases e
            split at e
            · cases e
              refine holds_trans fees (deposit_holds _ r qo mo) fun z => ?_
              have none : mintedFor (LpModel.settleFees s) r = 0 := by
                refine Classical.byContradiction fun some => ?_
                have same := (mintedAt_some some).2
                have := (minted_bounds (by rw [← same]; exact some)).1
                omega
              simp only [executeDeposit, none, ite_true, giveBack]
              split <;> exact z
            · rename_i d
              cases e
              refine holds_trans fees (redemption_holds hs (find_some hf).1 (by simpa using np) (by simpa using d) qo mo) fun z => ?_
              unfold executeRedemption
              split
              · simp only [giveBack]; split <;> exact z
              · simp only [finish]; omega
        · cases e; exact back _ _
  | cancel =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact back _ _
  | collectRequest =>
    simp only [step] at e
    split at e
    · cases e
    · split at e <;> cases e; exact still _ rfl rfl rfl
  | settleFees => simp only [step] at e; cases e; exact fees
  | claimFees => simp only [step] at e; split at e <;> cases e; exact still _ rfl rfl rfl
  | redeemResolved shares =>
    simp only [step] at e; split at e <;> cases e
    rename_i c
    refine holds_trans fees ?_ fun z => ?_
    · have fair : shares * (LpModel.settleFees s).equity / (LpModel.settleFees s).supply * (LpModel.settleFees s).supply
          ≤ shares * (LpModel.settleFees s).equity := Nat.div_mul_le_self _ _
      generalize LpModel.settleFees s = v at *
      generalize shares * v.equity / v.supply = pay at *
      refine Nat.le_trans (holds_leave fair) (Nat.mul_le_mul_right _ ?_)
      simp only [State.equity]; omega
    · simp only [LpModel.settleFees] at z ⊢; omega
  | recoverOrphan =>
    simp only [step] at e
    split at e
    · rename_i c
      split at e <;> cases e
      simp [Holds, LpModel.settleFees, c.1]
    · cases e
  | outsideBurn => simp only [step] at e; split at e <;> cases e; exact holds_more (Nat.le_refl _) (Nat.sub_le _ _)
  | outsideDeposit => simp only [step] at e; cases e; exact holds_more (by simp only [State.equity]; omega) (Nat.le_refl _)

/-! ### Nor at the look -/

/-- Per share of `t` there is at least as much as per share of `s`, of a value that is `a` before and `b` after. -/
def Keeps (a b : Nat) (s t : State) : Prop := a * t.supply ≤ b * s.supply

/-- **A redemption leaves every remaining share at least what it was worth**, at the look as at the mark: what the shares are
    paid from does not fall per share, nor does the price of a new one, which counts a gain up to the look too. The mark, the look
    and the unpaid gain are the same before and after. -/
theorem redemption_keeps {s : State} (h : Inv s) {r : Request} (mem : r ∈ s.requests) (pend : r.pending = true)
    (redeem : r.deposit = false) (qo mo : Bool) :
    Keeps s.worth (executeRedemption s r qo mo).worth s (executeRedemption s r qo mo) ∧
      Keeps s.price (executeRedemption s r qo mo).price s (executeRedemption s r qo mo) := by
  have p := (part_le h mem pend).2
  simp only [redeem, Bool.false_eq_true, ite_false] at p
  have a := h.shareEscrow
  have b := h.supply
  have le : burnedFor s r ≤ r.amount := burnable_le _ _ _ _
  unfold executeRedemption
  split
  · simp [giveBack, redeem, finish, Keeps, State.worth, State.price, State.equity, State.drop, State.counted]
  · have fair : paymentFor s r * s.supply ≤ burnedFor s r * s.worth :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
    have free : paymentFor s r ≤ s.free := (payment_free s r).2.1
    have high : s.worth ≤ s.price := Nat.le_trans (worth_le s) (by unfold State.price; omega)
    have fair' : paymentFor s r * s.supply ≤ burnedFor s r * s.price := Nat.le_trans fair (Nat.mul_le_mul_left _ high)
    unfold Keeps
    simp only [finish]
    refine ⟨Nat.le_trans (holds_leave fair) (Nat.le_of_eq ?_), Nat.le_trans (holds_leave fair') (Nat.le_of_eq ?_)⟩ <;> congr 1
    · simp only [State.worth, State.equity, State.drop]; omega
    · simp only [State.price, State.equity, State.counted]; omega

/-- **A deposit leaves every older share at least what it was worth**, at the look as at the mark, in the same two senses. -/
theorem deposit_keeps (s : State) (r : Request) (qo mo : Bool) :
    Keeps s.worth (executeDeposit s r qo mo).worth s (executeDeposit s r qo mo) ∧
      Keeps s.price (executeDeposit s r qo mo).price s (executeDeposit s r qo mo) := by
  have back : Keeps s.worth (giveBack s r qo).worth s (giveBack s r qo) ∧ Keeps s.price (giveBack s r qo).price s (giveBack s r qo) := by
    unfold giveBack
    split <;> simp [finish, Keeps, State.worth, State.price, State.equity, State.drop, State.counted]
  unfold executeDeposit
  by_cases z : mintedFor s r = 0
  · simp only [z, ite_true]; exact back
  · have same : mintedFor s r = minted r.amount r.minOut s.supply s.price := (mintedAt_some z).2
    have cost : mintedFor s r * s.price ≤ costFor s r * s.supply := by
      unfold costFor; rw [same]; exact (cost_bounds (same ▸ z)).2.2
    simp only [z, ite_false]
    split
    · exact back
    generalize costFor s r = c at *
    generalize mintedFor s r = m at *
    have joins {v w : Nat} (low : v ≤ s.price) (more : v + c ≤ w) : v * (s.supply + m) ≤ w * s.supply := by
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ more)
      have part : m * v ≤ m * s.price := Nat.mul_le_mul_left _ low
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm v m]
      omega
    have high : s.worth ≤ s.price := Nat.le_trans (worth_le s) (by unfold State.price; omega)
    unfold Keeps
    simp only [finish]
    by_cases none : s.equity ≤ s.drop
    · have w : s.worth = 0 := by unfold State.worth; omega
      rw [w]
      exact ⟨by simp, joins (Nat.le_refl _) (by simp only [State.price, State.equity, State.counted]; omega)⟩
    · refine ⟨joins high ?_, joins (Nat.le_refl _) ?_⟩
      · simp only [State.worth, State.equity, State.drop] at none ⊢; omega
      · simp only [State.price, State.equity, State.counted]; omega

end PerpUpG0004.LpModel
