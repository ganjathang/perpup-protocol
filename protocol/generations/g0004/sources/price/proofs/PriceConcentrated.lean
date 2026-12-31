-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.Price.Concentrated
import PerpUpG0004.PriceRound
import PerpUpG0004.PriceSources

/-!
# The ratio of a pool with concentrated liquidity

For every stored price: which are served, that every other is refused, how far the ratio may lie from the exact price and
on which side.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

namespace PerpUpG0004.PriceConcentrated
open PerpUpG0004.Price PerpUpG0004.Price.Concentrated
open PerpUpG0004.PriceSources (either_is both_is)

/-- The stored `u128` of two words. -/
def stored (hi lo : UInt64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

/-- `q / p` is not above `num / den`, and below it by less than `2^-51` of it. -/
def Down (q p num den : Nat) : Prop :=
  0 < q ∧ 0 < p ∧ q * den ≤ p * num ∧ p * num * (2 ^ 51 - 1) < q * den * 2 ^ 51

/-- What a ratio says about the exact price `num / den`: from 1 up the price is rounded down, below 1 its inverse. -/
def Is (r : Ratio) (num den : Nat) : Prop :=
  (den ≤ num → Down r.second.toNat r.first.toNat num den) ∧ (num < den → Down r.first.toNat r.second.toNat den num)

/-! ### The leading bits -/

theorem shl_is {x k : UInt64} (small : k.toNat < 64) (fits : x.toNat * 2 ^ k.toNat < 2 ^ 64) :
    (x <<< k).toNat = x.toNat * 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits]

theorem shr_is {x k : UInt64} (small : k.toNat < 64) : (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow]

/-- One step: a word below `2^(64 - w)` moves up by `w`. -/
theorem lift {x lim w : UInt64} (width : w.toNat ≤ 32) (is : lim.toNat = 2 ^ (64 - w.toNat))
    (low : 2 ^ (64 - 2 * w.toNat) ≤ x.toNat) :
    (x <<< (if x < lim then w else 0)).toNat = x.toNat * 2 ^ (if x < lim then w else 0).toNat ∧
      2 ^ (64 - w.toNat) ≤ (x <<< (if x < lim then w else 0)).toNat := by
  split
  · next less =>
    have less := UInt64.lt_iff_toNat_lt.mp less
    rw [is] at less
    have fits : x.toNat * 2 ^ w.toNat < 2 ^ 64 := by
      calc x.toNat * 2 ^ w.toNat < 2 ^ (64 - w.toNat) * 2 ^ w.toNat := Nat.mul_lt_mul_of_pos_right less (Nat.two_pow_pos _)
        _ = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    refine ⟨shl_is (by omega) fits, ?_⟩
    rw [shl_is (by omega) fits]
    calc 2 ^ (64 - w.toNat) = 2 ^ (64 - 2 * w.toNat) * 2 ^ w.toNat := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ x.toNat * 2 ^ w.toNat := Nat.mul_le_mul_right _ low
  · next more =>
    rw [UInt64.lt_iff_toNat_lt, is] at more
    have same : x <<< (0 : UInt64) = x := by simp
    rw [same]
    exact ⟨by simp, by omega⟩

theorem small_step {x lim w : UInt64} : (if x < lim then w else 0).toNat ≤ w.toNat := by
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- `lead` counts the zero bits above the highest one. -/
theorem lead_is {x : UInt64} (some_ : x ≠ 0) :
    (lead x).toNat ≤ 63 ∧ 2 ^ 63 ≤ x.toNat * 2 ^ (lead x).toNat ∧ x.toNat * 2 ^ (lead x).toNat < 2 ^ 64 := by
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun zero => some_ (UInt64.toNat_inj.mp zero)
  unfold lead
  dsimp only
  have h1 := lift (x := x) (lim := 0x100000000) (w := 32) (by decide) (by decide) pos
  have s1 := small_step (x := x) (lim := 0x100000000) (w := 32)
  generalize (if x < 0x100000000 then (32 : UInt64) else 0) = a at *
  generalize x <<< a = x1 at *
  have h2 := lift (x := x1) (lim := 0x1000000000000) (w := 16) (by decide) (by decide) h1.2
  have s2 := small_step (x := x1) (lim := 0x1000000000000) (w := 16)
  generalize (if x1 < 0x1000000000000 then (16 : UInt64) else 0) = b at *
  generalize x1 <<< b = x2 at *
  have h3 := lift (x := x2) (lim := 0x100000000000000) (w := 8) (by decide) (by decide) h2.2
  have s3 := small_step (x := x2) (lim := 0x100000000000000) (w := 8)
  generalize (if x2 < 0x100000000000000 then (8 : UInt64) else 0) = c at *
  generalize x2 <<< c = x3 at *
  have h4 := lift (x := x3) (lim := 0x1000000000000000) (w := 4) (by decide) (by decide) h3.2
  have s4 := small_step (x := x3) (lim := 0x1000000000000000) (w := 4)
  generalize (if x3 < 0x1000000000000000 then (4 : UInt64) else 0) = d at *
  generalize x3 <<< d = x4 at *
  have h5 := lift (x := x4) (lim := 0x4000000000000000) (w := 2) (by decide) (by decide) h4.2
  have s5 := small_step (x := x4) (lim := 0x4000000000000000) (w := 2)
  generalize (if x4 < 0x4000000000000000 then (2 : UInt64) else 0) = e at *
  generalize x4 <<< e = x5 at *
  have h6 := lift (x := x5) (lim := 0x8000000000000000) (w := 1) (by decide) (by decide) h5.2
  have s6 := small_step (x := x5) (lim := 0x8000000000000000) (w := 1)
  generalize (if x5 < 0x8000000000000000 then (1 : UInt64) else 0) = f at *
  have top := (x5 <<< f).toNat_lt
  change a.toNat ≤ 32 at s1
  change b.toNat ≤ 16 at s2
  change c.toNat ≤ 8 at s3
  change d.toNat ≤ 4 at s4
  change e.toNat ≤ 2 at s5
  change f.toNat ≤ 1 at s6
  have sum : (a + b + c + d + e + f).toNat = a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat := by
    simp only [UInt64.toNat_add]
    omega
  have all : x.toNat * 2 ^ (a + b + c + d + e + f).toNat = (x5 <<< f).toNat := by
    rw [sum, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1]
    simp only [Nat.pow_add, Nat.mul_assoc]
  exact ⟨by omega, by rw [all]; exact h6.2, by rw [all]; exact top⟩

/-- `leading` is `(top * 2^64 + low) * 2^z / 2^64`, rounded down. -/
theorem leading_is {top low : UInt64} (some_ : top ≠ 0) :
    2 ^ 63 ≤ (leading top low (lead top)).toNat ∧
      (leading top low (lead top)).toNat * 2 ^ 64 ≤ stored top low * 2 ^ (lead top).toNat ∧
      stored top low * 2 ^ (lead top).toNat < ((leading top low (lead top)).toNat + 1) * 2 ^ 64 := by
  obtain ⟨width, from_, fits⟩ := lead_is some_
  unfold leading stored
  generalize lead top = z at *
  have rest : (63 - z).toNat = 63 - z.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr width)
  have one : (low >>> 1).toNat = low.toNat / 2 := by
    rw [shr_is (by decide)]
    rfl
  have part : ((low >>> 1) >>> (63 - z)).toNat = low.toNat / 2 ^ (64 - z.toNat) := by
    rw [shr_is (by omega), rest, one, Nat.div_div_eq_div_mul]
    congr 1
    rw [show 64 - z.toNat = (63 - z.toNat) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have split_ : 2 ^ (64 - z.toNat) * 2 ^ z.toNat = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have small : low.toNat / 2 ^ (64 - z.toNat) < 2 ^ z.toNat :=
    Nat.div_lt_of_lt_mul (by rw [split_]; exact low.toNat_lt)
  have both : (top <<< z ||| (low >>> 1) >>> (63 - z)).toNat = top.toNat * 2 ^ z.toNat + low.toNat / 2 ^ (64 - z.toNat) := by
    rw [UInt64.toNat_or, shl_is (by omega) fits, part, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt small]
  rw [both]
  have floor := Nat.div_add_mod low.toNat (2 ^ (64 - z.toNat))
  have rem := Nat.mod_lt low.toNat (Nat.two_pow_pos (64 - z.toNat))
  generalize low.toNat / 2 ^ (64 - z.toNat) = q at *
  generalize low.toNat % 2 ^ (64 - z.toNat) = r at *
  have scaled : low.toNat * 2 ^ z.toNat = q * 2 ^ 64 + r * 2 ^ z.toNat := by
    rw [← floor, Nat.add_mul, ← split_]
    congr 1
    rw [Nat.mul_right_comm, Nat.mul_comm]
  have less : r * 2 ^ z.toNat < 2 ^ 64 := by
    rw [← split_]
    exact Nat.mul_lt_mul_of_pos_right rem (Nat.two_pow_pos _)
  have whole : (top.toNat * 2 ^ 64 + low.toNat) * 2 ^ z.toNat = top.toNat * 2 ^ z.toNat * 2 ^ 64 + low.toNat * 2 ^ z.toNat := by
    rw [Nat.add_mul, Nat.mul_right_comm]
  rw [whole, scaled]
  generalize r * 2 ^ z.toNat = rr at *
  generalize top.toNat * 2 ^ z.toNat = tt at *
  omega

/-! ### From mantissa and exponent to the ratio -/

theorem pick_true (a b : UInt64) : pick true a b = a := rfl
theorem pick_false (a b : UInt64) : pick false a b = b := rfl

theorem cancel {a b c : Nat} (pos : 0 < c) (le : a * c ≤ b * c) : a ≤ b := Nat.le_of_mul_le_mul_right le pos

/-- A mantissa cut by `t` bits: a price from 1 up. -/
theorem side_above {q m t p num den : Nat} (room : t ≤ 10) (big : 2 ^ 62 ≤ m) (some_ : 0 < p)
    (low : q * 2 ^ t ≤ m) (up : m < (q + 1) * 2 ^ t)
    (least : m * den ≤ num * (p * 2 ^ t)) (most : num * (p * 2 ^ t) < (m + 3) * den) : Down q p num den := by
  have width : 2 ^ t ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) room
  have unit : 0 < 2 ^ t := Nat.two_pow_pos t
  generalize 2 ^ t = u at *
  rw [Nat.add_mul, Nat.one_mul] at up
  refine ⟨?_, some_, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun zero => ?_
    subst zero
    omega
  · refine cancel unit ?_
    calc q * den * u = q * u * den := Nat.mul_right_comm ..
      _ ≤ m * den := Nat.mul_le_mul_right _ low
      _ ≤ num * (p * u) := least
      _ = p * num * u := by rw [← Nat.mul_assoc, Nat.mul_comm num]
  · refine Nat.lt_of_mul_lt_mul_right (a := u) ?_
    have gap : (m + 3) * (2 ^ 51 - 1) ≤ q * u * 2 ^ 51 := by omega
    calc p * num * (2 ^ 51 - 1) * u = num * (p * u) * (2 ^ 51 - 1) := by
          rw [Nat.mul_right_comm, Nat.mul_comm p, Nat.mul_assoc num]
      _ < (m + 3) * den * (2 ^ 51 - 1) := Nat.mul_lt_mul_of_pos_right most (by decide)
      _ = (m + 3) * (2 ^ 51 - 1) * den := Nat.mul_right_comm ..
      _ ≤ q * u * 2 ^ 51 * den := Nat.mul_le_mul_right _ gap
      _ = q * den * 2 ^ 51 * u := by
          rw [Nat.mul_right_comm (q * u), Nat.mul_right_comm q u den, Nat.mul_right_comm (q * den)]

/-- The inverse of a mantissa, cut by `t` bits: a price below 1. `c` is `2^126 / m` less 13. -/
theorem side_below {q c m t p num den f : Nat} (room : t ≤ 10) (big : 2 ^ 62 ≤ m) (word : m < 2 ^ 64) (cword : c < 2 ^ 64)
    (some_ : 0 < p) (pos : 0 < den) (scale : p * 2 ^ t * f = 2 ^ 126)
    (cLow : (c + 13) * m ≤ 2 ^ 126 - 2 ^ 63) (cUp : 2 ^ 126 - 2 ^ 63 < (c + 14) * m)
    (low : q * 2 ^ t ≤ c) (up : c < (q + 1) * 2 ^ t)
    (least : m * den ≤ num * f) (most : num * f < (m + 3) * den) : Down q p den num := by
  have width : 2 ^ t ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) room
  have unit : 0 < 2 ^ t := Nat.two_pow_pos t
  generalize 2 ^ t = u at *
  rw [Nat.add_mul, Nat.one_mul] at up
  have fpos : 0 < f := Nat.pos_of_ne_zero fun zero => by
    subst zero
    omega
  have npos : 0 < num := Nat.pos_of_ne_zero fun zero => by
    subst zero
    have : 0 < m * den := Nat.mul_pos (by omega) pos
    omega
  have large : 2 ^ 62 ≤ c + 14 := by
    refine Nat.le_of_not_lt fun less => ?_
    have : (c + 14) * m ≤ (2 ^ 62 - 1) * m := Nat.mul_le_mul_right _ (by omega)
    omega
  have cLow' : c * (m + 3) ≤ 2 ^ 126 := by
    rw [Nat.mul_add]
    rw [Nat.add_mul] at cLow
    omega
  have cUp' : 2 ^ 126 < (c + 16) * m := by
    rw [Nat.add_mul] at cUp ⊢
    omega
  have cNum : c * num ≤ p * u * den := by
    refine cancel fpos ?_
    calc c * num * f = c * (num * f) := Nat.mul_assoc ..
      _ ≤ c * ((m + 3) * den) := Nat.mul_le_mul_left _ (Nat.le_of_lt most)
      _ = c * (m + 3) * den := (Nat.mul_assoc ..).symm
      _ ≤ 2 ^ 126 * den := Nat.mul_le_mul_right _ cLow'
      _ = p * u * den * f := by rw [← scale, Nat.mul_right_comm]
  have numC : p * u * den < (c + 16) * num := by
    refine Nat.lt_of_mul_lt_mul_right (a := f) ?_
    calc p * u * den * f = 2 ^ 126 * den := by rw [← scale, Nat.mul_right_comm]
      _ < (c + 16) * m * den := Nat.mul_lt_mul_of_pos_right cUp' pos
      _ = (c + 16) * (m * den) := Nat.mul_assoc ..
      _ ≤ (c + 16) * (num * f) := Nat.mul_le_mul_left _ least
      _ = (c + 16) * num * f := (Nat.mul_assoc ..).symm
  refine ⟨?_, some_, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun zero => ?_
    subst zero
    omega
  · refine cancel unit ?_
    calc q * num * u = q * u * num := Nat.mul_right_comm ..
      _ ≤ c * num := Nat.mul_le_mul_right _ low
      _ ≤ p * u * den := cNum
      _ = p * den * u := Nat.mul_right_comm ..
  · refine Nat.lt_of_mul_lt_mul_right (a := u) ?_
    have gap : (c + 16) * (2 ^ 51 - 1) ≤ q * u * 2 ^ 51 := by omega
    calc p * den * (2 ^ 51 - 1) * u = p * u * den * (2 ^ 51 - 1) := by
          rw [Nat.mul_right_comm, Nat.mul_right_comm p den]
      _ < (c + 16) * num * (2 ^ 51 - 1) := Nat.mul_lt_mul_of_pos_right numC (by decide)
      _ = (c + 16) * (2 ^ 51 - 1) * num := Nat.mul_right_comm ..
      _ ≤ q * u * 2 ^ 51 * num := Nat.mul_le_mul_right _ gap
      _ = q * num * 2 ^ 51 * u := by
          rw [Nat.mul_right_comm (q * u), Nat.mul_right_comm q u num, Nat.mul_right_comm (q * num)]

/-- From a price of 1 up the side is the mantissa. -/
theorem side_same (m : UInt64) : (side m false).eval = .ok m := by
  have one : (1 : UInt64).toNat = 1 := rfl
  refine Scalar.eval_ok_bind.mpr ⟨m, (mulDivFloor_eval_ok_iff _ _ _ _).mpr ?_, congrArg Except.ok (UInt64.sub_zero m)⟩
  rw [pick_false, pick_false, pick_false, one, Nat.mul_one, Nat.div_one]
  exact ⟨by decide, m.toNat_lt, (UInt64.ofNat_toNat (x := m)).symm, rfl⟩

/-- Below 1 it exists for every mantissa and is `(2^126 - 2^63) / m`, rounded down, less 13. -/
theorem side_inverse {m : UInt64} (big : 2 ^ 62 ≤ m.toNat) :
    ∃ c, (side m true).eval = .ok c ∧ (c.toNat + 13) * m.toNat ≤ 2 ^ 126 - 2 ^ 63 ∧
      2 ^ 126 - 2 ^ 63 < (c.toNat + 14) * m.toNat := by
  have product : (0x8000000000000000 : UInt64).toNat * (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 126 - 2 ^ 63 := by decide
  have word := m.toNat_lt
  have low := Nat.div_mul_le_self (2 ^ 126 - 2 ^ 63) m.toNat
  have up := Nat.lt_div_mul_add (a := 2 ^ 126 - 2 ^ 63) (b := m.toNat) (by omega)
  have fits : (2 ^ 126 - 2 ^ 63) / m.toNat < 2 ^ 64 := by
    refine Nat.div_lt_of_lt_mul ?_
    calc 2 ^ 126 - 2 ^ 63 < 2 ^ 62 * 2 ^ 64 := by decide
      _ ≤ m.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ big
  generalize quotient : (2 ^ 126 - 2 ^ 63) / m.toNat = q at *
  have large : 13 ≤ q := by
    refine Nat.le_of_not_lt fun less => ?_
    have : q * m.toNat ≤ 13 * m.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  have some_ : (Scalar.mulDiv 0x8000000000000000 0x7FFFFFFFFFFFFFFF m).eval = .ok (UInt64.ofNat q) := by
    refine (mulDivFloor_eval_ok_iff _ _ _ _).mpr ⟨by omega, ?_⟩
    rw [product, quotient]
    exact ⟨fits, rfl, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]⟩
  refine ⟨UInt64.ofNat q - 13, Scalar.eval_ok_bind.mpr ⟨_, some_, rfl⟩, ?_⟩
  have back : (UInt64.ofNat q).toNat = q := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  have less : (UInt64.ofNat q - 13).toNat = q - 13 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [back]; exact large)), back]
    rfl
  rw [less, show q - 13 + 13 = q by omega, show q - 13 + 14 = q + 1 by omega, Nat.add_mul, Nat.one_mul]
  exact ⟨low, up⟩

/-- `ratioOf` never refuses a mantissa of 63 or 64 bits with an exponent up to 126, and its ratio is that of the exact
price `num / den` if the mantissa is `num * 2^e / den`, short by less than 3. With an exponent from 10 to 116 both sides
are below `2^54`. -/
theorem ratioOf_is {m e : UInt64} {num den : Nat} (big : 2 ^ 62 ≤ m.toNat) (small : e.toNat ≤ 126) (pos : 0 < den)
    (least : m.toNat * den ≤ num * 2 ^ e.toNat) (most : num * 2 ^ e.toNat < (m.toNat + 3) * den) :
    ∃ r, (ratioOf m e).eval = .ok r ∧ (e.toNat < 64 → Down r.second.toNat r.first.toNat num den) ∧
      (64 ≤ e.toNat → Down r.first.toNat r.second.toNat den num) ∧
      (10 ≤ e.toNat → e.toNat ≤ 116 → r.first.toNat < 2 ^ 54 ∧ r.second.toNat < 2 ^ 54) := by
  have cutting : ∀ x : UInt64, x.toNat < 64 → ∃ t : UInt64, pick (decide (x < ROOM)) x ROOM = t ∧ t.toNat ≤ 10 ∧
      t.toNat ≤ x.toNat ∧ (10 ≤ x.toNat → t.toNat = 10) ∧ ((1 : UInt64) <<< (x - t)).toNat * 2 ^ t.toNat = 2 ^ x.toNat ∧
      ((1 : UInt64) <<< (x - t)).toNat = 2 ^ (x.toNat - t.toNat) := by
    intro x less
    refine ⟨_, rfl, ?_⟩
    have ten : ROOM.toNat = 10 := rfl
    have bounds : (pick (decide (x < ROOM)) x ROOM).toNat ≤ 10 ∧ (pick (decide (x < ROOM)) x ROOM).toNat ≤ x.toNat ∧
        (10 ≤ x.toNat → (pick (decide (x < ROOM)) x ROOM).toNat = 10) := by
      by_cases under : x < ROOM
      · have := UInt64.lt_iff_toNat_lt.mp under
        rw [decide_eq_true under, pick_true]
        omega
      · have := mt UInt64.lt_iff_toNat_lt.mpr under
        rw [decide_eq_false under, pick_false]
        omega
    generalize pick (decide (x < ROOM)) x ROOM = t at *
    have rest : (x - t).toNat = x.toNat - t.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr bounds.2.1)
    have one : (1 : UInt64).toNat = 1 := rfl
    have power : ((1 : UInt64) <<< (x - t)).toNat = 2 ^ (x.toNat - t.toNat) := by
      rw [shl_is (by omega) (by rw [one, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), one, rest,
        Nat.one_mul]
    refine ⟨bounds.1, bounds.2.1, bounds.2.2, ?_, power⟩
    rw [power, ← Nat.pow_add, Nat.sub_add_cancel bounds.2.1]
  have floors : ∀ w t : UInt64, t.toNat ≤ 10 → (w >>> t).toNat * 2 ^ t.toNat ≤ w.toNat ∧
      w.toNat < ((w >>> t).toNat + 1) * 2 ^ t.toNat ∧ (t.toNat = 10 → (w >>> t).toNat < 2 ^ 54) := by
    intro w t less
    have word := w.toNat_lt
    rw [shr_is (by omega)]
    refine ⟨Nat.div_mul_le_self .., ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
    · intro ten
      rw [ten]
      omega
  unfold ratioOf
  dsimp only
  generalize xIs : pick (decide (e ≥ 64)) (126 - e) e = x
  by_cases below : e ≥ 64
  · have from_ : 64 ≤ e.toNat := UInt64.le_iff_toNat_le.mp below
    obtain ⟨c, some_, cLow, cUp⟩ := side_inverse big
    have rest : (126 - e).toNat = 126 - e.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr small)
    rw [decide_eq_true below] at xIs ⊢
    rw [pick_true] at xIs
    subst xIs
    simp only [pick_true]
    obtain ⟨t, is, room, within, full, scale, power⟩ := cutting (126 - e) (by omega)
    rw [is]
    refine ⟨⟨c >>> t, 1 <<< (126 - e - t)⟩, Scalar.eval_ok_bind.mpr ⟨c, some_, rfl⟩, fun less => absurd less (by omega),
      fun _ => ?_, fun _ more => ?_⟩
    · obtain ⟨low, up, _⟩ := floors c t room
      refine side_below room big m.toNat_lt c.toNat_lt ?_ pos ?_ cLow cUp low up least most
      · dsimp only
        rw [power]
        exact Nat.two_pow_pos _
      · dsimp only
        rw [scale, ← Nat.pow_add, rest, Nat.sub_add_cancel small]
    · refine ⟨(floors c t room).2.2 (full (by omega)), ?_⟩
      dsimp only
      rw [power]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  · have less : e.toNat < 64 := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le] at below
      exact Nat.lt_of_not_le below
    rw [decide_eq_false below] at xIs ⊢
    rw [pick_false] at xIs
    subst xIs
    simp only [pick_false]
    obtain ⟨t, is, room, within, full, scale, power⟩ := cutting e less
    rw [is]
    refine ⟨⟨1 <<< (e - t), m >>> t⟩, Scalar.eval_ok_bind.mpr ⟨m, side_same m, rfl⟩, fun _ => ?_, fun more => absurd more (by omega),
      fun from_ _ => ?_⟩
    · obtain ⟨low, up, _⟩ := floors m t room
      refine side_above room big ?_ low up ?_ ?_
      · dsimp only
        rw [power]
        exact Nat.two_pow_pos _
      · dsimp only
        rw [scale]
        exact least
      · dsimp only
        rw [scale]
        exact most
    · refine ⟨?_, (floors m t room).2.2 (full from_)⟩
      dsimp only
      rw [power]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem both_and (a b : Bool) : both a b = (a && b) := by cases a <;> cases b <;> decide

/-! ### The two functions -/

/-- The word with the highest bits, the one below it and the places that are missing above, for either size of a value. -/
theorem sides {hi lo : UInt64} (some_ : stored hi lo ≠ 0) :
    ∃ top low : UInt64, ∃ y : Nat, pick (decide (hi > 0)) hi lo = top ∧ pick (decide (hi > 0)) lo 0 = low ∧ top ≠ 0 ∧
      stored top low * 2 ^ (lead top).toNat = stored hi lo * 2 ^ y ∧
      (hi ≠ 0 → y = (lead top).toNat) ∧ (hi = 0 → y = (lead top).toNat + 64) := by
  by_cases zero : hi = 0
  · subst zero
    refine ⟨lo, 0, (lead lo).toNat + 64, rfl, rfl, ?_, ?_, fun no => absurd rfl no, fun _ => rfl⟩
    · intro none_
      subst none_
      exact some_ rfl
    · unfold stored
      rw [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.pow_add, Nat.mul_right_comm, Nat.mul_assoc]
  · have big : decide (hi > 0) = true := decide_eq_true (UInt64.pos_iff_ne_zero.mpr zero)
    rw [big]
    exact ⟨hi, lo, (lead hi).toNat, rfl, rfl, zero, rfl, fun _ => rfl, fun no => absurd no zero⟩

theorem hi_zero {hi lo : UInt64} : hi = 0 ↔ stored hi lo < 2 ^ 64 := by
  have := lo.toNat_lt
  unfold stored
  constructor
  · intro zero
    subst zero
    rw [UInt64.toNat_zero]
    omega
  · intro less
    exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)

/-- The bit length of the stored value, from the place of its highest bit. -/
theorem length_is {x y b : Nat} (low : 2 ^ 127 ≤ x * 2 ^ y) (up : x * 2 ^ y < 2 ^ 128) :
    (2 ^ b ≤ x → y + b ≤ 127) ∧ (x < 2 ^ b → 128 ≤ y + b) := by
  constructor
  · intro from_
    refine Nat.le_of_not_lt fun more => ?_
    have : 2 ^ 128 ≤ x * 2 ^ y := calc
      2 ^ 128 ≤ 2 ^ (b + y) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ b * 2 ^ y := Nat.pow_add ..
      _ ≤ x * 2 ^ y := Nat.mul_le_mul_right _ from_
    omega
  · intro less
    refine Nat.le_of_not_lt fun fewer => ?_
    have : x * 2 ^ y < 2 ^ 127 := calc
      x * 2 ^ y < 2 ^ b * 2 ^ y := Nat.mul_lt_mul_of_pos_right less (Nat.two_pow_pos _)
      _ = 2 ^ (b + y) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- The range check of a square root, in numbers. -/
theorem root_range (hi lo : UInt64) :
    (decide (pick (decide (hi > 0)) hi 0 < 0x100000000) && decide (pick (decide (hi > 0)) 0x100000000 lo ≥ 0x100000000)) = true ↔
      2 ^ 32 ≤ stored hi lo ∧ stored hi lo < 2 ^ 96 := by
  have word := lo.toNat_lt
  have limit : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
  by_cases zero : hi = 0
  · subst zero
    have none_ : decide ((0 : UInt64) < 0x100000000) = true := by decide
    rw [show decide ((0 : UInt64) > 0) = false from by decide, pick_false, pick_false, none_]
    unfold stored
    rw [Bool.true_and, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, limit, UInt64.toNat_zero]
    omega
  · have big : decide (hi > 0) = true := decide_eq_true (UInt64.pos_iff_ne_zero.mpr zero)
    have pos : 0 < hi.toNat := Nat.pos_of_ne_zero fun none_ => zero (UInt64.toNat_inj.mp none_)
    have whole : decide ((0x100000000 : UInt64) ≥ 0x100000000) = true := by decide
    rw [big, pick_true, pick_true, whole]
    unfold stored
    rw [Bool.and_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, limit]
    omega

/-- The range check of a bin's price, in numbers. -/
theorem bin_range (hi lo : UInt64) : decide (pick (decide (hi > 0)) 2 lo ≥ 2) = true ↔ 2 ≤ stored hi lo := by
  have two : (2 : UInt64).toNat = 2 := rfl
  by_cases zero : hi = 0
  · subst zero
    change decide (lo ≥ 2) = true ↔ _
    unfold stored
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, two, UInt64.toNat_zero]
    omega
  · have big : decide (hi > 0) = true := decide_eq_true (UInt64.pos_iff_ne_zero.mpr zero)
    have pos : 0 < hi.toNat := Nat.pos_of_ne_zero fun none_ => zero (UInt64.toNat_inj.mp none_)
    rw [big]
    unfold stored
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The square of a word that is short of `a / 2^64` by less than 1, cut to its upper word, is short of `a^2 / 2^192` by
less than 3. -/
theorem square_is {s m a : Nat} (word : s < 2 ^ 64) (low : s * 2 ^ 64 ≤ a) (up : a < (s + 1) * 2 ^ 64)
    (mLow : m * 2 ^ 64 ≤ s * s) (mUp : s * s < m * 2 ^ 64 + 2 ^ 64) :
    m * 2 ^ 192 ≤ a * a ∧ a * a < (m + 3) * 2 ^ 192 := by
  have over := Nat.mul_lt_mul'' up up
  have under := Nat.mul_le_mul low low
  rw [Nat.mul_mul_mul_comm] at over under
  have next : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [next] at over
  generalize a * a = aa at *
  generalize s * s = ss at *
  omega

/-- **From a square root.** Every root from `2^32` to `2^96 - 1` gives a ratio, and it is that of the exact price
`root^2 / 2^128`: rounded down from a price of 1 up, its inverse rounded down below 1, each by less than `2^-51` of it.
Both sides are below `2^54` for a root from `2^38` to `2^90`. -/
theorem root_is {hi lo : UInt64} (least : 2 ^ 32 ≤ stored hi lo) (most : stored hi lo < 2 ^ 96) :
    ∃ r, (ratioOfRoot hi lo).eval = .ok r ∧ Is r (stored hi lo ^ 2) (2 ^ 128) ∧
      (2 ^ 38 ≤ stored hi lo → stored hi lo < 2 ^ 90 → r.first.toNat < 2 ^ 54 ∧ r.second.toNat < 2 ^ 54) := by
  obtain ⟨top, low, y, topIs, lowIs, some_, same, large, short⟩ := sides (hi := hi) (lo := lo) (by omega)
  obtain ⟨sBig, sLow, sUp⟩ := leading_is (low := low) some_
  have width := (lead_is some_).1
  unfold ratioOfRoot
  dsimp only
  rw [topIs, lowIs]
  rw [same] at sLow sUp
  have sWord := (leading top low (lead top)).toNat_lt
  generalize leading top low (lead top) = s at *
  generalize lead top = z at *
  have low127 : 2 ^ 127 ≤ stored hi lo * 2 ^ y := by omega
  have up128 : stored hi lo * 2 ^ y < 2 ^ 128 := by omega
  have small := (length_is low127 up128 (b := 32)).1 least
  have from_ := (length_is low127 up128 (b := 96)).2 most
  have word := hi_zero (hi := hi) (lo := lo)
  have exponent : (pick (decide (hi > 0)) (z + z - 64) (z + z + 64)).toNat + 64 = 2 * y := by
    have twice : (z + z).toNat = 2 * z.toNat := by
      rw [UInt64.toNat_add]
      omega
    have sixty : (64 : UInt64).toNat = 64 := rfl
    by_cases zero : hi = 0
    · have at_ := short zero
      rw [show decide (hi > 0) = false from decide_eq_false (by rw [zero]; decide), pick_false, UInt64.toNat_add, twice, sixty]
      omega
    · have at_ := large zero
      rw [show decide (hi > 0) = true from decide_eq_true (UInt64.pos_iff_ne_zero.mpr zero), pick_true,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [twice, sixty]; omega)), twice, sixty]
      omega
  generalize pick (decide (hi > 0)) (z + z - 64) (z + z + 64) = e at *
  have square : (DslArithU128.mulHi64 s s).toNat = s.toNat * s.toNat / 2 ^ 64 := DslArithU128.mulHi64_toNat s s
  have mLow := Nat.div_mul_le_self (s.toNat * s.toNat) (2 ^ 64)
  have mUp := Nat.lt_div_mul_add (a := s.toNat * s.toNat) (b := 2 ^ 64) (by decide)
  rw [← square] at mLow mUp
  have mBig : 2 ^ 62 ≤ (DslArithU128.mulHi64 s s).toNat := by
    have squares := Nat.mul_le_mul sBig sBig
    omega
  have both := square_is sWord sLow sUp mLow (by omega)
  -- the exact mantissa is the square of `root * 2^y`, over `2^192`
  have exact_ : stored hi lo ^ 2 * 2 ^ e.toNat * 2 ^ 64 = stored hi lo * 2 ^ y * (stored hi lo * 2 ^ y) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, exponent, Nat.pow_two, Nat.mul_mul_mul_comm, ← Nat.pow_add, Nat.two_mul]
  rw [← exact_] at both
  obtain ⟨r, ok, above, below, room⟩ := ratioOf_is (m := DslArithU128.mulHi64 s s) (e := e) (num := stored hi lo ^ 2)
    (den := 2 ^ 128) mBig (by omega) (by decide)
    (cancel (Nat.two_pow_pos 64) (by rw [Nat.mul_assoc, ← Nat.pow_add]; exact both.1))
    (Nat.lt_of_mul_lt_mul_right (a := 2 ^ 64) (by rw [Nat.mul_assoc (_ + 3), ← Nat.pow_add]; exact both.2))
  have half := length_is low127 up128 (b := 64)
  have sq : (2 ^ 128 ≤ stored hi lo ^ 2 → 2 ^ 64 ≤ stored hi lo) ∧ (stored hi lo ^ 2 < 2 ^ 128 → stored hi lo < 2 ^ 64) := by
    constructor
    · intro from_
      refine Nat.le_of_not_lt fun less => ?_
      have := Nat.pow_lt_pow_left less (n := 2) (by decide)
      omega
    · intro less
      refine Nat.lt_of_not_le fun more => ?_
      have := Nat.pow_le_pow_left more 2
      omega
  refine ⟨r, Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr (by rw [both_and]; exact (root_range hi lo).mpr ⟨least, most⟩),
    Scalar.eval_ok_bind.mpr ⟨_, rfl, ok⟩⟩, ⟨fun from_ => above ?_, fun less => below ?_⟩, fun from_ less => room ?_ ?_⟩
  · have := half.1 (sq.1 from_)
    omega
  · have := half.2 (sq.2 less)
    omega
  · have := (length_is low127 up128 (b := 90)).2 less
    omega
  · have := (length_is low127 up128 (b := 38)).1 from_
    omega

/-- Every other root is refused. -/
theorem root_refused {hi lo : UInt64} (outside : stored hi lo < 2 ^ 32 ∨ 2 ^ 96 ≤ stored hi lo) :
    (ratioOfRoot hi lo).eval = .error errPrice := by
  have no : (decide (pick (decide (hi > 0)) hi 0 < 0x100000000) && decide (pick (decide (hi > 0)) 0x100000000 lo ≥ 0x100000000)) = false :=
    Bool.eq_false_iff.mpr fun yes => by
      have := (root_range hi lo).mp yes
      omega
  unfold ratioOfRoot
  dsimp only
  rw [both_and, no]
  rfl

/-- **From a bin's price.** Every value from 2 up gives a ratio, and it is that of the exact price `value / 2^64`, with the
rounding of `root_is`. Both sides are below `2^54` for a value from `2^12` to `2^116`. -/
theorem bin_is {hi lo : UInt64} (least : 2 ≤ stored hi lo) :
    ∃ r, (ratioOfBin hi lo).eval = .ok r ∧ Is r (stored hi lo) (2 ^ 64) ∧
      (2 ^ 12 ≤ stored hi lo → stored hi lo < 2 ^ 116 → r.first.toNat < 2 ^ 54 ∧ r.second.toNat < 2 ^ 54) := by
  obtain ⟨top, low, y, topIs, lowIs, some_, same, large, short⟩ := sides (hi := hi) (lo := lo) (by omega)
  obtain ⟨sBig, sLow, sUp⟩ := leading_is (low := low) some_
  have width := (lead_is some_).1
  unfold ratioOfBin
  dsimp only
  rw [topIs, lowIs]
  rw [same] at sLow sUp
  have sWord := (leading top low (lead top)).toNat_lt
  generalize leading top low (lead top) = s at *
  generalize lead top = z at *
  have low127 : 2 ^ 127 ≤ stored hi lo * 2 ^ y := by omega
  have up128 : stored hi lo * 2 ^ y < 2 ^ 128 := by omega
  have small := (length_is low127 up128 (b := 1)).1 least
  have exponent : (pick (decide (hi > 0)) z (z + 64)).toNat = y := by
    by_cases zero : hi = 0
    · have at_ := short zero
      have sixty : (64 : UInt64).toNat = 64 := rfl
      rw [show decide (hi > 0) = false from decide_eq_false (by rw [zero]; decide), pick_false, UInt64.toNat_add, sixty]
      omega
    · rw [show decide (hi > 0) = true from decide_eq_true (UInt64.pos_iff_ne_zero.mpr zero), pick_true, large zero]
  generalize pick (decide (hi > 0)) z (z + 64) = e at *
  subst exponent
  have half := length_is low127 up128 (b := 64)
  have ends := length_is low127 up128 (b := 12)
  have tops := length_is low127 up128 (b := 116)
  obtain ⟨r, ok, above, below, room⟩ := ratioOf_is (m := s) (e := e) (num := stored hi lo) (den := 2 ^ 64)
    (Nat.le_trans (by decide) sBig) (by omega) (by decide) sLow
    (Nat.lt_of_lt_of_le sUp (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨r, Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ((bin_range hi lo).mpr least), ok⟩,
    ⟨fun from_ => above ?_, fun less => below ?_⟩, fun from_ less => room ?_ ?_⟩
  · have := half.1 from_
    omega
  · have := half.2 less
    omega
  · have := tops.2 less
    omega
  · have := ends.1 from_
    omega

/-- 0 and 1 are refused. -/
theorem bin_refused {hi lo : UInt64} (outside : stored hi lo < 2) : (ratioOfBin hi lo).eval = .error errPrice := by
  have no : decide (pick (decide (hi > 0)) 2 lo ≥ 2) = false := Bool.eq_false_iff.mpr fun yes => by
    have := (bin_range hi lo).mp yes
    omega
  unfold ratioOfBin
  dsimp only
  rw [no]
  rfl

/-- Two values from `2^127` to `2^128` under two powers of two: the one with the larger exponent is the larger, and at
equal exponents the values decide. -/
theorem shifts {m n : Nat} (mBig : 2 ^ 127 ≤ m) (mUp : m < 2 ^ 128) (nBig : 2 ^ 127 ≤ n) (nUp : n < 2 ^ 128)
    (i j : Nat) : 2 ^ i * n ≤ 2 ^ j * m ↔ i + (if m < n then 1 else 0) ≤ j := by
  have pos : ∀ e : Nat, 0 < (2 : Nat) ^ e := Nat.two_pow_pos
  have double : ∀ e : Nat, (2 : Nat) ^ (e + 1) = 2 ^ e * 2 := fun e => Nat.pow_succ 2 e
  have wide : (2 : Nat) ^ 128 = 2 ^ 127 * 2 := double 127
  rcases Nat.lt_trichotomy i j with below | same | above
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have left : n ≤ 2 ^ (1 + d) * m := by
      refine Nat.le_trans (Nat.le_of_lt nUp) (Nat.le_trans ?_ (Nat.mul_le_mul_right m
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 1 d))))
      rw [wide, Nat.mul_comm, Nat.pow_one]
      exact Nat.mul_le_mul_left _ mBig
    have holds : 2 ^ i * n ≤ 2 ^ (i + 1 + d) * m := by
      rw [Nat.add_assoc, Nat.pow_add, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ left
    exact ⟨fun _ => by split <;> omega, fun _ => holds⟩
  · subst same
    rw [Nat.mul_le_mul_left_iff (pos i)]
    split <;> omega
  · have fails : ¬ 2 ^ i * n ≤ 2 ^ j * m := by
      intro holds
      obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - j - 1, by omega⟩
      rw [Nat.add_assoc, Nat.pow_add, Nat.mul_assoc] at holds
      have := Nat.le_of_mul_le_mul_left holds (pos j)
      have twice : 2 * n ≤ 2 ^ (1 + d) * n := by
        refine Nat.mul_le_mul_right n ?_
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (1 + d) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right 1 d)
      omega
    exact ⟨fun holds => absurd holds fails, fun le => by split at le <;> omega⟩

/-- The power of two that `inverseDepth` gives is at least `2^k` exactly if the difference of the two is at least `k`. -/
theorem power {above under : UInt64} {k : Nat} (small : k < 64) :
    2 ^ k ≤ (pick (above >= under) ((1 : UInt64) <<< pick (above - under < 63) (above - under) 63) 0).toNat ↔
      k + under.toNat ≤ above.toNat := by
  by_cases le : under ≤ above
  · have at_ := UInt64.le_iff_toNat_le.mp le
    have difference := UInt64.toNat_sub_of_le _ _ le
    rw [show decide (above ≥ under) = true from decide_eq_true le, pick_true]
    have capped : (pick (above - under < 63) (above - under) 63).toNat = min (above.toNat - under.toNat) 63 := by
      by_cases less : above - under < 63
      · have := UInt64.lt_iff_toNat_lt.mp less
        rw [show (63 : UInt64).toNat = 63 from rfl] at this
        rw [decide_eq_true less, pick_true, difference]
        omega
      · have : ¬ (above - under).toNat < 63 := fun h => less (UInt64.lt_iff_toNat_lt.mpr h)
        rw [decide_eq_false less, pick_false, show (63 : UInt64).toNat = 63 from rfl]
        omega
    have value : ((1 : UInt64) <<< pick (above - under < 63) (above - under) 63).toNat =
        2 ^ min (above.toNat - under.toNat) 63 := by
      rw [UInt64.toNat_shiftLeft, capped, show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (a := min _ 63) (by omega), Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    rw [value, Nat.pow_le_pow_iff_right (by decide)]
    omega
  · have : ¬ under.toNat ≤ above.toNat := fun h => le (UInt64.le_iff_toNat_le.mpr h)
    rw [show decide (above ≥ under) = false from decide_eq_false le, pick_false, UInt64.toNat_zero]
    have := Nat.two_pow_pos k
    omega

/-! ### The depth at the current price -/

/-- `widened` shifts a value of 128 bits up to its highest bit and counts its bits: the two words together are the
value times `2^(128 - len)`, from `2^127` on. -/
theorem widened_is {hi lo : UInt64} (some_ : stored hi lo ≠ 0) :
    1 ≤ (widened hi lo).len.toNat ∧ (widened hi lo).len.toNat ≤ 128 ∧
      stored (widened hi lo).top (widened hi lo).below = stored hi lo * 2 ^ (128 - (widened hi lo).len.toNat) ∧
      2 ^ 127 ≤ stored (widened hi lo).top (widened hi lo).below := by
  have loWord := lo.toNat_lt
  by_cases zero : hi = 0
  · have small : decide (hi > 0) = false := decide_eq_false (by rw [zero]; decide)
    have low0 : lo ≠ 0 := by
      intro none_
      subst zero none_
      exact some_ rfl
    obtain ⟨width, from_, fits⟩ := lead_is low0
    have bits := leading_is (low := 0) low0
    simp only [widened, small, pick_false]
    have z64 : (lead lo).toNat < 64 := by omega
    have len : (64 - lead lo : UInt64).toNat = 64 - (lead lo).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [show (64 : UInt64).toNat = 64 from rfl]; omega))
    obtain ⟨big, low, up⟩ := bits
    have whole : stored lo 0 * 2 ^ (lead lo).toNat = lo.toNat * 2 ^ (lead lo).toNat * 2 ^ 64 := by
      unfold stored
      rw [UInt64.toNat_zero, Nat.add_zero, Nat.mul_right_comm]
    rw [whole] at low up
    have top : (leading lo 0 (lead lo)).toNat = lo.toNat * 2 ^ (lead lo).toNat := by
      have a := Nat.le_of_mul_le_mul_right low (Nat.two_pow_pos 64)
      have b := Nat.lt_of_mul_lt_mul_right up
      omega
    have value : stored (leading lo 0 (lead lo)) 0 = stored hi lo * 2 ^ (128 - (64 - (lead lo).toNat)) := by
      rw [zero]
      unfold stored
      rw [top, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
        show 128 - (64 - (lead lo).toNat) = (lead lo).toNat + 64 by omega, Nat.pow_add, Nat.mul_assoc]
    rw [len]
    refine ⟨by omega, by omega, value, ?_⟩
    unfold stored
    rw [UInt64.toNat_zero, Nat.add_zero, show (127 : Nat) = 63 + 64 from rfl, Nat.pow_add]
    exact Nat.mul_le_mul_right _ big
  · have large : decide (hi > 0) = true := decide_eq_true (UInt64.pos_iff_ne_zero.mpr zero)
    obtain ⟨width, from_, fits⟩ := lead_is zero
    obtain ⟨big, low, up⟩ := leading_is (low := lo) zero
    simp only [widened, large, pick_true]
    have z64 : (lead hi).toNat < 64 := by omega
    have len : (128 - lead hi : UInt64).toNat = 128 - (lead hi).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [show (128 : UInt64).toNat = 128 from rfl]; omega))
    have below : (lo <<< lead hi).toNat = lo.toNat * 2 ^ (lead hi).toNat % 2 ^ 64 := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt z64, Nat.shiftLeft_eq]
    have value : stored (leading hi lo (lead hi)) (lo <<< lead hi) = stored hi lo * 2 ^ (lead hi).toNat := by
      have same : stored hi lo * 2 ^ (lead hi).toNat % 2 ^ 64 = lo.toNat * 2 ^ (lead hi).toNat % 2 ^ 64 := by
        unfold stored
        rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_add_mod_self_right]
      have quot : stored hi lo * 2 ^ (lead hi).toNat / 2 ^ 64 = (leading hi lo (lead hi)).toNat :=
        Nat.div_eq_of_lt_le low up
      conv => lhs; unfold stored
      rw [below, ← same, ← quot]
      exact Nat.div_add_mod' _ _
    rw [len]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [value, show 128 - (128 - (lead hi).toNat) = (lead hi).toNat by omega]
    · unfold stored
      rw [show (127 : Nat) = 63 + 64 from rfl, Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_right _ big) (Nat.le_add_right _ _)

/-- A value of 128 bits lies between the two powers of two that its length names. -/
theorem widened_range {hi lo : UInt64} (some_ : stored hi lo ≠ 0) :
    2 ^ ((widened hi lo).len.toNat - 1) ≤ stored hi lo ∧ stored hi lo < 2 ^ (widened hi lo).len.toNat := by
  obtain ⟨one, most, value, big⟩ := widened_is some_
  have below : stored (widened hi lo).top (widened hi lo).below < 2 ^ 128 := by
    have := (widened hi lo).top.toNat_lt
    have := (widened hi lo).below.toNat_lt
    unfold stored
    omega
  rw [value] at big below
  refine ⟨Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (128 - (widened hi lo).len.toNat)),
    Nat.lt_of_mul_lt_mul_right (a := 2 ^ (128 - (widened hi lo).len.toNat)) ?_⟩
  · rw [← Nat.pow_add, show (widened hi lo).len.toNat - 1 + (128 - (widened hi lo).len.toNat) = 127 by omega]
    exact big
  · rw [← Nat.pow_add, show (widened hi lo).len.toNat + (128 - (widened hi lo).len.toNat) = 128 by omega]
    exact below

/-- **The depth of the first token**: it is at least `2^k` exactly if `l / root` is. -/
theorem inverse_exact {lh ll rh rl : UInt64} (l0 : stored lh ll ≠ 0) (r0 : stored rh rl ≠ 0) {k : Nat} (small : k < 64) :
    2 ^ k ≤ (inverseDepth (widened lh ll) (widened rh rl)).toNat ↔ 2 ^ k * stored rh rl ≤ stored lh ll * 2 ^ 64 := by
  obtain ⟨a1, a128, lValue, lBig⟩ := widened_is l0
  obtain ⟨b1, b128, rValue, rBig⟩ := widened_is r0
  have lTop : stored (widened lh ll).top (widened lh ll).below < 2 ^ 128 := by
    have := (widened lh ll).top.toNat_lt
    have := (widened lh ll).below.toNat_lt
    unfold stored
    omega
  have rTop : stored (widened rh rl).top (widened rh rl).below < 2 ^ 128 := by
    have := (widened rh rl).top.toNat_lt
    have := (widened rh rl).below.toNat_lt
    unfold stored
    omega
  -- the words are compared as the numbers are
  have less : either ((widened lh ll).top < (widened rh rl).top)
        (both ((widened lh ll).top == (widened rh rl).top) ((widened lh ll).below < (widened rh rl).below)) = true ↔
      stored (widened lh ll).top (widened lh ll).below < stored (widened rh rl).top (widened rh rl).below := by
    have := (widened lh ll).below.toNat_lt
    have := (widened rh rl).below.toNat_lt
    rw [either_is, both_is]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
      ← UInt64.toNat_inj]
    unfold stored
    omega
  -- what the statement says, in the shifted values and one difference of lengths
  have shifted : 2 ^ k * stored rh rl ≤ stored lh ll * 2 ^ 64 ↔
      2 ^ (k + (widened rh rl).len.toNat) * stored (widened rh rl).top (widened rh rl).below ≤
        2 ^ ((widened lh ll).len.toNat + 64) * stored (widened lh ll).top (widened lh ll).below := by
    have left : 2 ^ (k + (widened rh rl).len.toNat) * stored (widened rh rl).top (widened rh rl).below =
        2 ^ k * stored rh rl * 2 ^ 128 := by
      rw [rValue, show (128 : Nat) = (widened rh rl).len.toNat + (128 - (widened rh rl).len.toNat) by omega,
        Nat.pow_add, show (widened rh rl).len.toNat + (128 - (widened rh rl).len.toNat) -
          (widened rh rl).len.toNat = 128 - (widened rh rl).len.toNat by omega, Nat.pow_add]
      ac_rfl
    have right : 2 ^ ((widened lh ll).len.toNat + 64) * stored (widened lh ll).top (widened lh ll).below =
        stored lh ll * 2 ^ 64 * 2 ^ 128 := by
      rw [lValue, show (128 : Nat) = (widened lh ll).len.toNat + (128 - (widened lh ll).len.toNat) by omega,
        Nat.pow_add 2 (widened lh ll).len.toNat (128 - _), show (widened lh ll).len.toNat +
          (128 - (widened lh ll).len.toNat) - (widened lh ll).len.toNat = 128 - (widened lh ll).len.toNat by omega,
        Nat.pow_add 2 (widened lh ll).len.toNat 64]
      ac_rfl
    rw [left, right]
    exact (Nat.mul_le_mul_right_iff (Nat.two_pow_pos 128)).symm
  have compared : (2 ^ (k + (widened rh rl).len.toNat) * stored (widened rh rl).top (widened rh rl).below ≤
        2 ^ ((widened lh ll).len.toNat + 64) * stored (widened lh ll).top (widened lh ll).below) ↔
      k + (widened rh rl).len.toNat +
          (if stored (widened lh ll).top (widened lh ll).below < stored (widened rh rl).top (widened rh rl).below
            then 1 else 0) ≤ (widened lh ll).len.toNat + 64 := by
    generalize stored (widened lh ll).top (widened lh ll).below = m at *
    generalize stored (widened rh rl).top (widened rh rl).below = n at *
    exact shifts lBig lTop rBig rTop _ _
  have above : ((widened lh ll).len + 64).toNat = (widened lh ll).len.toNat + 64 := by
    rw [UInt64.toNat_add, show (64 : UInt64).toNat = 64 from rfl]
    omega
  have under : ((widened rh rl).len + pick (either ((widened lh ll).top < (widened rh rl).top)
        (both ((widened lh ll).top == (widened rh rl).top) ((widened lh ll).below < (widened rh rl).below))) 1 0).toNat =
      (widened rh rl).len.toNat +
        (if stored (widened lh ll).top (widened lh ll).below < stored (widened rh rl).top (widened rh rl).below
          then 1 else 0) := by
    by_cases below : stored (widened lh ll).top (widened lh ll).below < stored (widened rh rl).top (widened rh rl).below
    · rw [less.mpr below, pick_true, ite_eq_left below, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      omega
    · rw [Bool.eq_false_iff.mpr (fun yes => below (less.mp yes)), pick_false, ite_eq_right below, UInt64.toNat_add,
        UInt64.toNat_zero]
      omega
  rw [shifted, compared]
  unfold inverseDepth
  dsimp only
  generalize (widened rh rl).len + pick (either _ _) 1 0 = u at *
  generalize (widened lh ll).len + 64 = v at *
  rw [show k + (widened rh rl).len.toNat + (if stored (widened lh ll).top (widened lh ll).below <
      stored (widened rh rl).top (widened rh rl).below then 1 else 0) = k + u.toNat by omega, ← above]
  exact power small

/-- **The depth of the second token**: it is at least `2^k` exactly if `l * root / 2^64` is. -/
theorem product_exact {lh ll rh rl : UInt64} (l0 : stored lh ll ≠ 0) (r0 : stored rh rl ≠ 0) :
    ∃ d, (productDepth lh ll rh rl ((widened lh ll).len + (widened rh rl).len)).eval = .ok d ∧
      ∀ k < 64, (2 ^ k ≤ d.toNat ↔ 2 ^ (k + 64) ≤ stored lh ll * stored rh rl) := by
  obtain ⟨a1, a128, _, _⟩ := widened_is l0
  obtain ⟨b1, b128, _, _⟩ := widened_is r0
  obtain ⟨lLow, lUp⟩ := widened_range l0
  obtain ⟨rLow, rUp⟩ := widened_range r0
  have len : ((widened lh ll).len + (widened rh rl).len).toNat =
      (widened lh ll).len.toNat + (widened rh rl).len.toNat := by
    rw [UInt64.toNat_add]
    omega
  refine ⟨_, rfl, fun k small => ?_⟩
  change 2 ^ k ≤ (pick ((widened lh ll).len + (widened rh rl).len ≥ 129) 0xFFFFFFFFFFFFFFFF
    (DslArithU128.mulHi64 ll rl + ll * rh + lh * rl)).toNat ↔ _
  by_cases long : 129 ≤ (widened lh ll).len.toNat + (widened rh rl).len.toNat
  · have yes : decide ((widened lh ll).len + (widened rh rl).len ≥ 129) = true := decide_eq_true
      (UInt64.le_iff_toNat_le.mpr (by rw [len]; exact long))
    rw [yes, pick_true]
    have left : 2 ^ k ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by
      have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 18446744073709551615 from rfl]
      omega
    have right : 2 ^ (k + 64) ≤ stored lh ll * stored rh rl := by
      refine Nat.le_trans (Nat.pow_le_pow_right (by decide)
        (show k + 64 ≤ ((widened lh ll).len.toNat - 1) + ((widened rh rl).len.toNat - 1) by omega)) ?_
      rw [Nat.pow_add]
      exact Nat.mul_le_mul lLow rLow
    exact ⟨fun _ => right, fun _ => left⟩
  · have no : decide ((widened lh ll).len + (widened rh rl).len ≥ 129) = false := decide_eq_false
      (fun yes => long (by have := UInt64.le_iff_toNat_le.mp yes; rw [len] at this; exact this))
    rw [no, pick_false]
    have short : stored lh ll * stored rh rl < 2 ^ 128 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt lUp rUp)
        (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have value : (DslArithU128.mulHi64 ll rl + ll * rh + lh * rl).toNat =
        stored lh ll * stored rh rl / 2 ^ 64 := by
      have whole : stored lh ll * stored rh rl =
          lh.toNat * rh.toNat * 2 ^ 128 + (lh.toNat * rl.toNat + ll.toNat * rh.toNat) * 2 ^ 64 +
            ll.toNat * rl.toNat := by
        unfold stored
        rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add]]
        simp only [Nat.add_mul, Nat.mul_add]
        ac_rfl
      have high : lh.toNat * rh.toNat = 0 := by
        rcases Nat.eq_zero_or_pos (lh.toNat * rh.toNat) with none_ | some_
        · exact none_
        · have : 2 ^ 128 ≤ lh.toNat * rh.toNat * 2 ^ 128 := Nat.le_mul_of_pos_left _ some_
          omega
      rw [high, Nat.zero_mul, Nat.zero_add] at whole
      have quot : stored lh ll * stored rh rl / 2 ^ 64 =
          lh.toNat * rl.toNat + ll.toNat * rh.toNat + ll.toNat * rl.toNat / 2 ^ 64 := by
        rw [whole, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.add_comm]
      have bound : stored lh ll * stored rh rl / 2 ^ 64 < 2 ^ 64 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr (by rw [← Nat.pow_add]; exact short)
      rw [quot] at bound ⊢
      simp only [UInt64.toNat_add, UInt64.toNat_mul, DslArithU128.mulHi64_toNat]
      rw [Nat.mod_eq_of_lt (a := ll.toNat * rh.toNat) (by omega), Nat.mod_eq_of_lt (a := lh.toNat * rl.toNat) (by omega),
        Nat.mod_eq_of_lt (a := ll.toNat * rl.toNat / 2 ^ 64 + ll.toNat * rh.toNat) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [value, Nat.le_div_iff_mul_le (Nat.two_pow_pos 64), ← Nat.pow_add]

/-- The two depths of a pool with active liquidity, of which a ratio was taken from its root, are compared exactly. -/
theorem depths_exact {hl ll rh rl : UInt64} {r : Concentrated.Ratio} {v : Concentrated.Depth} {k : Nat} (small : k < 64)
    (liquid : ll ||| hl ≠ 0) (priced : (Concentrated.ratioOfRoot rh rl).eval = .ok r)
    (deeped : (Concentrated.depthOf hl ll rh rl).eval = .ok v) :
    (2 ^ k ≤ v.first.toNat ↔ 2 ^ k * stored rh rl ≤ stored hl ll * 2 ^ 64) ∧
      (2 ^ k ≤ v.second.toNat ↔ 2 ^ (k + 64) ≤ stored hl ll * stored rh rl) := by
  have l0 : stored hl ll ≠ 0 := by
    intro none_
    have low := ll.toNat_lt
    have zero : hl = 0 ∧ ll = 0 := by
      unfold stored at none_
      exact ⟨UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega),
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)⟩
    exact liquid (by rw [zero.1, zero.2]; rfl)
  have root0 : stored rh rl ≠ 0 := by
    intro none_
    have refused := root_refused (hi := rh) (lo := rl) (.inl (by rw [none_]; decide))
    rw [refused] at priced
    cases priced
  obtain ⟨d, product, second⟩ := product_exact l0 root0
  unfold depthOf at deeped
  dsimp only at deeped
  obtain ⟨d', ran, done⟩ := Scalar.eval_ok_bind.mp deeped
  obtain rfl : d = d' := Except.ok.inj (product.symm.trans ran)
  obtain rfl := Except.ok.inj done
  exact ⟨inverse_exact l0 root0 small, second k small⟩

/-- **A Whirlpool's two depths are compared exactly.** For every minimum `2^k` that can be asked: the depth of its first
token passes it iff `l / root >= 2^k`, that of its second iff `l * root >= 2^(k + 64)`, the root with 64 binary places. -/
theorem whirl_depth {n : Nat} {x : Query.Inputs (Fin n)} {pool vaultA vaultB : Fin n} {p : PoolSeen}
    (is : PriceSources.WhirlIs x pool vaultA vaultB p) {k : Nat} (small : k < 64) :
    let l := stored (byteArrayReadU64 (x.acct pool).data 57) (byteArrayReadU64 (x.acct pool).data 49)
    let root := stored (byteArrayReadU64 (x.acct pool).data 73) (byteArrayReadU64 (x.acct pool).data 65)
    (2 ^ k ≤ p.coinDepth.toNat ↔ 2 ^ k * root ≤ l * 2 ^ 64) ∧ (2 ^ k ≤ p.pcDepth.toNat ↔ 2 ^ (k + 64) ≤ l * root) := by
  intro l root
  obtain ⟨r, v, priced, deeped, same⟩ := is.seen
  rw [same]
  exact depths_exact small is.liquidity priced deeped

/-- **A CLMM pool's two depths are compared exactly**, as a Whirlpool's. -/
theorem clmm_depth {n : Nat} {x : Query.Inputs (Fin n)} {pool vaultA vaultB : Fin n} {time : UInt64} {p : PoolSeen}
    (is : PriceSources.ClmmIs x pool vaultA vaultB time p) {k : Nat} (small : k < 64) :
    let l := stored (byteArrayReadU64 (x.acct pool).data 245) (byteArrayReadU64 (x.acct pool).data 237)
    let root := stored (byteArrayReadU64 (x.acct pool).data 261) (byteArrayReadU64 (x.acct pool).data 253)
    (2 ^ k ≤ p.coinDepth.toNat ↔ 2 ^ k * root ≤ l * 2 ^ 64) ∧ (2 ^ k ≤ p.pcDepth.toNat ↔ 2 ^ (k + 64) ≤ l * root) := by
  intro l root
  obtain ⟨r, v, priced, deeped, same⟩ := is.seen
  rw [same]
  exact depths_exact small is.liquidity priced deeped

theorem below_is (ah al bh bl : UInt64) : below ah al bh bl = true ↔ stored ah al < stored bh bl := by
  unfold below stored
  have a := al.toNat_lt
  have b := bl.toNat_lt
  simp only [either_is, both_is, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (less | ⟨same, less⟩)
    · have := UInt64.lt_iff_toNat_lt.mp less
      omega
    · have := UInt64.lt_iff_toNat_lt.mp less
      rw [same]
      omega
  · intro less
    by_cases high : ah < bh
    · exact .inl high
    have : ¬ ah.toNat < bh.toNat := fun h => high (UInt64.lt_iff_toNat_lt.mpr h)
    have same : ah.toNat = bh.toNat := by omega
    exact .inr ⟨UInt64.toNat_inj.mp same, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩

/-- **A DAMM v2 pool that is read has its root strictly inside its own range.** -/
theorem damm_inside {n : Nat} {x : Query.Inputs (Fin n)} {pool vaultA vaultB : Fin n} {p : PoolSeen}
    (is : PriceSources.DammIs x pool vaultA vaultB p) :
    stored (byteArrayReadU64 (x.acct pool).data 432) (byteArrayReadU64 (x.acct pool).data 424) <
      stored (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456) ∧
    stored (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456) <
      stored (byteArrayReadU64 (x.acct pool).data 448) (byteArrayReadU64 (x.acct pool).data 440) :=
  ⟨(below_is ..).mp is.above, (below_is ..).mp is.under⟩

/-- **Its price is one that the program can store**, in every fee mode: the root lies from `2^32` to below `2^96`. -/
theorem damm_root {n : Nat} {x : Query.Inputs (Fin n)} {pool vaultA vaultB : Fin n} {p : PoolSeen}
    (is : PriceSources.DammIs x pool vaultA vaultB p) :
    2 ^ 32 ≤ stored (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456) ∧
      stored (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456) < 2 ^ 96 := by
  obtain ⟨_, _, priced, -⟩ := is.seen
  refine Classical.byContradiction fun out => ?_
  rw [root_refused (by omega)] at priced
  cases priced

/-! ### What can be sold out of one range -/

/-- The leading 64 bits of a value that is not 0, times two to its length, are the value times `2^64` or less, and one
step more in the leading bits is above it. -/
theorem mantissa {hi lo : UInt64} (some_ : stored hi lo ≠ 0) :
    2 ^ 63 ≤ (widened hi lo).top.toNat ∧
      (widened hi lo).top.toNat * 2 ^ (widened hi lo).len.toNat ≤ stored hi lo * 2 ^ 64 ∧
      stored hi lo * 2 ^ 64 < ((widened hi lo).top.toNat + 1) * 2 ^ (widened hi lo).len.toNat := by
  obtain ⟨one, most, value, big⟩ := widened_is some_
  have below := (widened hi lo).below.toNat_lt
  unfold stored at value big
  have shifted : stored hi lo * 2 ^ (128 - (widened hi lo).len.toNat) * 2 ^ (widened hi lo).len.toNat =
      stored hi lo * 2 ^ 64 * 2 ^ 64 := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      show 128 - (widened hi lo).len.toNat + (widened hi lo).len.toNat = 64 + 64 by omega]
  refine ⟨by omega, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos 64)
    rw [Nat.mul_right_comm, ← shifted]
    exact Nat.mul_le_mul_right _ (by unfold stored; omega)
  · refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ 64) ?_
    rw [← shifted, Nat.mul_right_comm ((widened hi lo).top.toNat + 1)]
    exact Nat.mul_lt_mul_of_pos_right (by unfold stored; omega) (Nat.two_pow_pos _)

/-- For one word the leading bits are the whole value. -/
theorem word {x : UInt64} (some_ : x ≠ 0) :
    (widened 0 x).len.toNat ≤ 64 ∧ 2 ^ 63 ≤ (widened 0 x).top.toNat ∧
      (widened 0 x).top.toNat * 2 ^ (widened 0 x).len.toNat = x.toNat * 2 ^ 64 := by
  have value_ : stored 0 x = x.toNat := by
    unfold stored
    rw [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
  have nonzero : stored 0 x ≠ 0 := by
    rw [value_]
    exact fun h => some_ (UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_zero]))
  obtain ⟨one, most, value, _⟩ := widened_is nonzero
  have short : (widened 0 x).len.toNat ≤ 64 := by
    refine Nat.le_of_not_lt fun long => ?_
    have := (widened_range nonzero).1
    rw [value_] at this
    have least : 2 ^ 64 ≤ 2 ^ ((widened 0 x).len.toNat - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := x.toNat_lt
    omega
  have none_ : (widened 0 x).below = 0 := by
    have small : decide ((0 : UInt64) > 0) = false := by decide
    simp only [widened, small, pick_false]
  refine ⟨short, (mantissa nonzero).1, ?_⟩
  unfold stored at value
  rw [none_, UInt64.toNat_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add] at value
  refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 64) ?_
  rw [Nat.mul_right_comm, value, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    show 128 - (widened 0 x).len.toNat + (widened 0 x).len.toNat = 64 + 64 by omega]

/-- The step of `quotient_le` on numbers alone: `a / 2^64 * 2^la` and `b / 2^64 * 2^lb` are two values, `a` and `b`
their leading bits. -/
theorem scaled {a b la lb m n U O k : Nat} (_small : k < 64) (aBig : 2 ^ 63 ≤ a) (bWord : b < 2 ^ 64)
    (aValue : a * 2 ^ la = m * 2 ^ 64) (bValue : b * 2 ^ lb = n * 2 ^ 64)
    (passes : k + (lb + U + (if a < b then 1 else 0)) ≤ la + O) : 2 ^ k * n * 2 ^ U ≤ m * 2 ^ O := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos 64)
  have left : 2 ^ k * n * 2 ^ U * 2 ^ 64 = b * 2 ^ (k + U + lb) := by
    have moved : 2 ^ k * n * 2 ^ U * 2 ^ 64 = n * 2 ^ 64 * (2 ^ k * 2 ^ U) := by
      generalize (2 : Nat) ^ 64 = W
      ac_rfl
    rw [moved, ← bValue, Nat.pow_add 2 (k + U), Nat.pow_add 2 k]
    ac_rfl
  have right : m * 2 ^ O * 2 ^ 64 = a * 2 ^ (la + O) := by
    rw [Nat.mul_right_comm, ← aValue, Nat.pow_add, Nat.mul_assoc]
  rw [left, right]
  by_cases less : a < b
  · rw [ite_eq_left less] at passes
    refine Nat.le_trans (Nat.mul_le_mul_right _ (show b ≤ a * 2 by omega)) ?_
    rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [ite_eq_right less] at passes
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

/-- **The figure is never above the quotient**: if it is at least `2^k`, then `2^k * y * 2^under <= x * 2^over`. -/
theorem quotient_le {x y over under : UInt64} (x0 : x ≠ 0) (y0 : y ≠ 0) (o : over.toNat ≤ 512) (u : under.toNat ≤ 512)
    {k : Nat} (small : k < 64) (passes : 2 ^ k ≤ (quotientDepth x y over under).toNat) :
    2 ^ k * y.toNat * 2 ^ under.toNat ≤ x.toNat * 2 ^ over.toNat := by
  obtain ⟨xShort, xBig, xValue⟩ := word x0
  obtain ⟨yShort, _, yValue⟩ := word y0
  unfold quotientDepth at passes
  dsimp only at passes
  rw [power small] at passes
  have above : ((widened 0 x).len + over).toNat = (widened 0 x).len.toNat + over.toNat := by
    rw [UInt64.toNat_add]
    omega
  have below : ((widened 0 y).len + under + pick (decide ((widened 0 x).top < (widened 0 y).top)) 1 0).toNat =
      (widened 0 y).len.toNat + under.toNat +
        (if (widened 0 x).top.toNat < (widened 0 y).top.toNat then 1 else 0) := by
    by_cases less : (widened 0 x).top < (widened 0 y).top
    · rw [decide_eq_true less, pick_true, ite_eq_left (UInt64.lt_iff_toNat_lt.mp less), UInt64.toNat_add,
        UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      omega
    · rw [decide_eq_false less, pick_false, ite_eq_right (fun h => less (UInt64.lt_iff_toNat_lt.mpr h)),
        UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_zero]
      omega
  rw [above, below] at passes
  have yWord := (widened 0 y).top.toNat_lt
  generalize (widened 0 x).top.toNat = a at *
  generalize (widened 0 x).len.toNat = la at *
  generalize (widened 0 y).top.toNat = b at *
  generalize (widened 0 y).len.toNat = lb at *
  generalize x.toNat = m at *
  generalize y.toNat = n at *
  generalize under.toNat = U at *
  generalize over.toNat = O at *
  exact scaled small xBig (by omega) xValue yValue passes

/-- The difference of two numbers of 128 bits, as the program takes it word by word. -/
theorem difference {ah al bh bl : UInt64} (le : stored bh bl ≤ stored ah al) :
    stored (ah - bh - pick (decide (al < bl)) 1 0) (al - bl) = stored ah al - stored bh bl := by
  have a := al.toNat_lt
  have b := bl.toNat_lt
  have c := ah.toNat_lt
  have d := bh.toNat_lt
  unfold stored at le ⊢
  by_cases borrow : al < bl
  · have := UInt64.lt_iff_toNat_lt.mp borrow
    rw [decide_eq_true borrow, pick_true]
    simp only [UInt64.toNat_sub, show (1 : UInt64).toNat = 1 from rfl]
    omega
  · have : ¬ al.toNat < bl.toNat := fun h => borrow (UInt64.lt_iff_toNat_lt.mpr h)
    rw [decide_eq_false borrow, pick_false]
    simp only [UInt64.toNat_sub, UInt64.toNat_zero]
    omega

/-- The product of two sets of leading bits, its upper word, stays below the product of the values. -/
theorem upper_word {a b la lb x y : Nat} (left : a * 2 ^ la ≤ x * 2 ^ 64) (right : b * 2 ^ lb ≤ y * 2 ^ 64) :
    a * b / 2 ^ 64 * 2 ^ (la + lb) ≤ x * y * 2 ^ 64 := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos 64)
  have part : a * b / 2 ^ 64 * 2 ^ 64 ≤ a * b := Nat.div_mul_le_self _ _
  have whole := Nat.mul_le_mul left right
  calc a * b / 2 ^ 64 * 2 ^ (la + lb) * 2 ^ 64
      = a * b / 2 ^ 64 * 2 ^ 64 * 2 ^ (la + lb) := Nat.mul_right_comm _ _ _
    _ ≤ a * b * 2 ^ (la + lb) := Nat.mul_le_mul_right _ part
    _ = a * 2 ^ la * (b * 2 ^ lb) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ x * 2 ^ 64 * (y * 2 ^ 64) := whole
    _ = x * y * 2 ^ 64 * 2 ^ 64 := by ac_rfl

/-- What `rangeDepths` returns. -/
theorem range_run (lh ll sh sl minh minl maxh maxl : UInt64) :
    (rangeDepths lh ll sh sl minh minl maxh maxl).eval = .ok
      ⟨quotientDepth
          (DslArithU128.mulHi64 (widened lh ll).top
            (widened (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl)).top >>> 1)
          ((DslArithU128.mulHi64 (widened sh sl).top (widened maxh maxl).top >>> 1) + 3)
          ((widened lh ll).len + (widened (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl)).len)
          ((widened sh sl).len + (widened maxh maxl).len),
        quotientDepth
          (DslArithU128.mulHi64 (widened lh ll).top
            (widened (sh - minh - pick (decide (sl < minl)) 1 0) (sl - minl)).top) 1
          ((widened lh ll).len + (widened (sh - minh - pick (decide (sl < minl)) 1 0) (sl - minl)).len) 192⟩ := by
  unfold rangeDepths
  dsimp only
  exact Scalar.eval_ok_bind.mpr ⟨_, DslArithU128.mulHi_eval _ _,
    Scalar.eval_ok_bind.mpr ⟨_, DslArithU128.mulHi_eval _ _,
      Scalar.eval_ok_bind.mpr ⟨_, DslArithU128.mulHi_eval _ _, rfl⟩⟩⟩

/-- **The two figures of a range are never above what can be sold out of it.** With `l` the liquidity and `min < s < max`
the roots: a second figure of at least `2^k` means `l * (s - min) >= 2^(k + 128)`, a first one means
`2^k * s * max <= l * (max - s)`. -/
theorem range_depths {lh ll sh sl minh minl maxh maxl : UInt64} (l0 : stored lh ll ≠ 0)
    (above : stored minh minl < stored sh sl) (under : stored sh sl < stored maxh maxl) :
    ∃ v, (rangeDepths lh ll sh sl minh minl maxh maxl).eval = .ok v ∧ ∀ k < 64,
      (2 ^ k ≤ v.first.toNat →
        2 ^ k * stored sh sl * stored maxh maxl ≤ stored lh ll * (stored maxh maxl - stored sh sl)) ∧
      (2 ^ k ≤ v.second.toNat → 2 ^ (k + 128) ≤ stored lh ll * (stored sh sl - stored minh minl)) := by
  have downIs := difference (Nat.le_of_lt above)
  have upIs := difference (Nat.le_of_lt under)
  have down0 : stored (sh - minh - pick (decide (sl < minl)) 1 0) (sl - minl) ≠ 0 := by
    rw [downIs]
    omega
  have up0 : stored (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl) ≠ 0 := by
    rw [upIs]
    omega
  have s0 : stored sh sl ≠ 0 := by omega
  have m0 : stored maxh maxl ≠ 0 := by omega
  refine ⟨_, range_run .., fun k small => ?_⟩
  obtain ⟨lBig, lLow, _⟩ := mantissa l0
  obtain ⟨dBig, dLow, _⟩ := mantissa down0
  obtain ⟨eBig, eLow, _⟩ := mantissa up0
  obtain ⟨_, _, sUp⟩ := mantissa s0
  obtain ⟨_, _, mUp⟩ := mantissa m0
  rw [downIs] at dLow
  rw [upIs] at eLow
  have lLen := (widened_is l0).2.1
  have dLen := (widened_is down0).2.1
  have eLen := (widened_is up0).2.1
  have sLen := (widened_is s0).2.1
  have mLen := (widened_is m0).2.1
  have sum : ∀ a b : UInt64, a.toNat ≤ 128 → b.toNat ≤ 128 → (a + b).toNat = a.toNat + b.toNat := fun a b x y => by
    rw [UInt64.toNat_add]
    omega
  -- the product of two sets of leading bits keeps a word
  have kept : ∀ a b : UInt64, 2 ^ 63 ≤ a.toNat → 2 ^ 63 ≤ b.toNat → 2 ^ 62 ≤ a.toNat * b.toNat / 2 ^ 64 :=
    fun a b x y => (Nat.le_div_iff_mul_le (Nat.two_pow_pos 64)).mpr
      (Nat.le_trans (by decide : 2 ^ 62 * 2 ^ 64 ≤ 2 ^ 63 * 2 ^ 63) (Nat.mul_le_mul x y))
  refine ⟨fun passes => ?_, fun passes => ?_⟩
  · dsimp only at passes
    generalize hn : DslArithU128.mulHi64 (widened lh ll).top
      (widened (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl)).top = n at passes
    generalize hd : DslArithU128.mulHi64 (widened sh sl).top (widened maxh maxl).top = d at passes
    have nIs : n.toNat = (widened lh ll).top.toNat *
        (widened (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl)).top.toNat / 2 ^ 64 := by
      rw [← hn]
      exact DslArithU128.mulHi64_toNat _ _
    have dIs : d.toNat = (widened sh sl).top.toNat * (widened maxh maxl).top.toNat / 2 ^ 64 := by
      rw [← hd]
      exact DslArithU128.mulHi64_toNat _ _
    have nBig : 2 ^ 62 ≤ n.toNat := nIs ▸ kept _ _ lBig eBig
    have nWord := n.toNat_lt
    have dWord := d.toNat_lt
    have half : (n >>> 1).toNat = n.toNat / 2 := by
      rw [shr_is (by decide)]
      rfl
    have low : ((d >>> 1) + 3).toNat = d.toNat / 2 + 3 := by
      rw [UInt64.toNat_add, shr_is (by decide), show (1 : UInt64).toNat = 1 from rfl,
        show (3 : UInt64).toNat = 3 from rfl]
      omega
    have n0 : n >>> 1 ≠ 0 := fun h => by
      have := congrArg UInt64.toNat h
      rw [half, UInt64.toNat_zero] at this
      omega
    have d0 : (d >>> 1) + 3 ≠ 0 := fun h => by
      have := congrArg UInt64.toNat h
      rw [low, UInt64.toNat_zero] at this
      omega
    have le := quotient_le n0 d0 (by rw [sum _ _ lLen eLen]; omega) (by rw [sum _ _ sLen mLen]; omega) small passes
    rw [sum _ _ lLen eLen, sum _ _ sLen mLen, half, low] at le
    have numerator := upper_word lLow eLow
    rw [← nIs] at numerator
    have sWord := (widened sh sl).top.toNat_lt
    have mWord := (widened maxh maxl).top.toNat_lt
    have denominator : stored sh sl * stored maxh maxl * 2 ^ 64 * 2 ^ 64 ≤
        2 * (d.toNat / 2 + 3) * 2 ^ 64 * 2 ^ ((widened sh sl).len.toNat + (widened maxh maxl).len.toNat) := by
      have product := Nat.mul_le_mul (Nat.le_of_lt sUp) (Nat.le_of_lt mUp)
      have part : (widened sh sl).top.toNat * (widened maxh maxl).top.toNat < (d.toNat + 1) * 2 ^ 64 := by
        rw [dIs]
        exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.two_pow_pos 64)
      have step : ((widened sh sl).top.toNat + 1) * ((widened maxh maxl).top.toNat + 1) ≤
          2 * (d.toNat / 2 + 3) * 2 ^ 64 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      calc stored sh sl * stored maxh maxl * 2 ^ 64 * 2 ^ 64
          = stored sh sl * 2 ^ 64 * (stored maxh maxl * 2 ^ 64) := by ac_rfl
        _ ≤ _ := product
        _ = ((widened sh sl).top.toNat + 1) * ((widened maxh maxl).top.toNat + 1) *
              2 ^ ((widened sh sl).len.toNat + (widened maxh maxl).len.toNat) := by rw [Nat.pow_add]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ step
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ 64 * 2 ^ 64) ?_ (Nat.mul_pos (Nat.two_pow_pos 64) (Nat.two_pow_pos 64))
    calc 2 ^ k * stored sh sl * stored maxh maxl * (2 ^ 64 * 2 ^ 64)
        = 2 ^ k * (stored sh sl * stored maxh maxl * 2 ^ 64 * 2 ^ 64) := by ac_rfl
      _ ≤ 2 ^ k * (2 * (d.toNat / 2 + 3) * 2 ^ 64 *
            2 ^ ((widened sh sl).len.toNat + (widened maxh maxl).len.toNat)) := Nat.mul_le_mul_left _ denominator
      _ = 2 ^ k * (d.toNat / 2 + 3) * 2 ^ ((widened sh sl).len.toNat + (widened maxh maxl).len.toNat) *
            (2 * 2 ^ 64) := by ac_rfl
      _ ≤ n.toNat / 2 * 2 ^ ((widened lh ll).len.toNat +
            (widened (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl)).len.toNat) * (2 * 2 ^ 64) :=
          Nat.mul_le_mul_right _ le
      _ = n.toNat / 2 * 2 * 2 ^ ((widened lh ll).len.toNat +
            (widened (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl)).len.toNat) * 2 ^ 64 := by ac_rfl
      _ ≤ n.toNat * 2 ^ ((widened lh ll).len.toNat +
            (widened (maxh - sh - pick (decide (maxl < sl)) 1 0) (maxl - sl)).len.toNat) * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
      _ ≤ stored lh ll * (stored maxh maxl - stored sh sl) * 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ numerator
      _ = stored lh ll * (stored maxh maxl - stored sh sl) * (2 ^ 64 * 2 ^ 64) := Nat.mul_assoc _ _ _
  · dsimp only at passes
    generalize hn : DslArithU128.mulHi64 (widened lh ll).top
      (widened (sh - minh - pick (decide (sl < minl)) 1 0) (sl - minl)).top = n at passes
    have nIs : n.toNat = (widened lh ll).top.toNat *
        (widened (sh - minh - pick (decide (sl < minl)) 1 0) (sl - minl)).top.toNat / 2 ^ 64 := by
      rw [← hn]
      exact DslArithU128.mulHi64_toNat _ _
    have nBig : 2 ^ 62 ≤ n.toNat := nIs ▸ kept _ _ lBig dBig
    have n0 : n ≠ 0 := fun h => by
      rw [h, UInt64.toNat_zero] at nBig
      omega
    have le := quotient_le n0 (show (1 : UInt64) ≠ 0 by decide) (by rw [sum _ _ lLen dLen]; omega)
      (show (192 : UInt64).toNat ≤ 512 by decide) small passes
    rw [sum _ _ lLen dLen, show (1 : UInt64).toNat = 1 from rfl, show (192 : UInt64).toNat = 192 from rfl,
      Nat.mul_one] at le
    have numerator := upper_word lLow dLow
    rw [← nIs] at numerator
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ 64 * 2 ^ 64) ?_ (Nat.mul_pos (Nat.two_pow_pos 64) (Nat.two_pow_pos 64))
    calc 2 ^ (k + 128) * (2 ^ 64 * 2 ^ 64)
        = 2 ^ k * 2 ^ 192 * 2 ^ 64 := by simp only [← Nat.pow_add]
      _ ≤ n.toNat * 2 ^ ((widened lh ll).len.toNat +
            (widened (sh - minh - pick (decide (sl < minl)) 1 0) (sl - minl)).len.toNat) * 2 ^ 64 :=
          Nat.mul_le_mul_right _ le
      _ ≤ stored lh ll * (stored sh sl - stored minh minl) * 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ numerator
      _ = stored lh ll * (stored sh sl - stored minh minl) * (2 ^ 64 * 2 ^ 64) := Nat.mul_assoc _ _ _

/-- **A DAMM v2 pool of one range that is read has at least one raw unit to sell out on each side**, by what its
liquidity and its range give at the present root, and each depth figure is at most that amount. -/
theorem damm_depth {n : Nat} {x : Query.Inputs (Fin n)} {pool vaultA vaultB : Fin n} {p : PoolSeen}
    (is : PriceSources.DammIs x pool vaultA vaultB p) (ranged : byteArrayRead (x.acct pool).data 484 ≠ 2) :
    let l := stored (byteArrayReadU64 (x.acct pool).data 368) (byteArrayReadU64 (x.acct pool).data 360)
    let s := stored (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456)
    let low := stored (byteArrayReadU64 (x.acct pool).data 432) (byteArrayReadU64 (x.acct pool).data 424)
    let high := stored (byteArrayReadU64 (x.acct pool).data 448) (byteArrayReadU64 (x.acct pool).data 440)
    (∀ k < 64, (2 ^ k ≤ p.coinDepth.toNat → 2 ^ k * s * high ≤ l * (high - s)) ∧
      (2 ^ k ≤ p.pcDepth.toNat → 2 ^ (k + 128) ≤ l * (s - low))) ∧
      s * high ≤ l * (high - s) ∧ 2 ^ 128 ≤ l * (s - low) := by
  intro l s low high
  obtain ⟨r, v, _, deeped, same⟩ := is.seen
  obtain ⟨above, under⟩ := damm_inside is
  have l0 : l ≠ 0 := by
    intro none_
    have := (byteArrayReadU64 (x.acct pool).data 360).toNat_lt
    unfold l stored at none_
    have zero : byteArrayReadU64 (x.acct pool).data 368 = 0 ∧ byteArrayReadU64 (x.acct pool).data 360 = 0 :=
      ⟨UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega),
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)⟩
    exact is.liquidity (by rw [zero.1, zero.2]; rfl)
  obtain ⟨v', ran, bounds⟩ := range_depths l0 above under
  obtain rfl : v = v' := Except.ok.inj (deeped.symm.trans ran)
  have not : (byteArrayRead (x.acct pool).data 484 == 2) = false := beq_eq_false_iff_ne.mpr ranged
  have first : p.coinDepth = v.first := by rw [same, not]; rfl
  have second : p.pcDepth = v.second := by rw [same, not]; rfl
  have all : ∀ k < 64, (2 ^ k ≤ p.coinDepth.toNat → 2 ^ k * s * high ≤ l * (high - s)) ∧
      (2 ^ k ≤ p.pcDepth.toNat → 2 ^ (k + 128) ≤ l * (s - low)) := by
    rw [first, second]
    exact bounds
  have one : ∀ d : UInt64, 0 < d → 2 ^ 0 ≤ d.toNat := fun d h => by
    have := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_zero] at this
    exact this
  have a := (all 0 (by decide)).1 (one _ is.deep.1)
  have b := (all 0 (by decide)).2 (one _ is.deep.2)
  rw [Nat.pow_zero, Nat.one_mul] at a
  exact ⟨all, a, b⟩

/-- **A DLMM pool is priced at the price that its active bin stores**, `price / 2^64`, at least 2: the ratio that the
look takes is that of this number, with the rounding of `bin_is`. -/
theorem dlmm_price {n : Nat} {x : Query.Inputs (Fin n)} {pool binArray : Fin n} {p : PoolSeen}
    (is : PriceSources.DlmmIs x pool binArray p) :
    let price := stored (PriceSources.wordAt x binArray (PriceSources.dlmmHere x pool + 24))
      (PriceSources.wordAt x binArray (PriceSources.dlmmHere x pool + 16))
    2 ≤ price ∧ Is ⟨p.coin, p.pc⟩ price (2 ^ 64) := by
  intro price
  obtain ⟨r, priced, same⟩ := is.seen
  have least : 2 ≤ price := by
    refine Nat.le_of_not_lt fun less => ?_
    have refused := bin_refused (hi := PriceSources.wordAt x binArray (PriceSources.dlmmHere x pool + 24))
      (lo := PriceSources.wordAt x binArray (PriceSources.dlmmHere x pool + 16)) less
    rw [refused] at priced
    cases priced
  obtain ⟨r', ok, ratio, _⟩ := bin_is least
  obtain rfl : r = r' := Except.ok.inj (priced.symm.trans ok)
  refine ⟨least, ?_⟩
  rw [same]
  exact ratio

/-! ### In the look -/

/-- The ratio where the two reserves of a pool stand, with no LP count. -/
def seen (r : Ratio) : PoolSeen := ⟨r.first, r.second, 0, 0, 0, 0, 0, 0⟩

/-- `quote / base` is within `2^-51` of `num / den`, on either side. An exact ratio, such as that of two reserves, is
within it as well. -/
def Within (quote base num den : Nat) : Prop :=
  0 < base ∧ quote * den * (2 ^ 51 - 1) ≤ base * num * 2 ^ 51 ∧ base * num * (2 ^ 51 - 1) ≤ quote * den * 2 ^ 51

theorem within_exact {quote base : Nat} (pos : 0 < base) : Within quote base quote base := by
  refine ⟨pos, ?_, ?_⟩
  all_goals
    rw [Nat.mul_comm base quote]
    exact Nat.mul_le_mul_left _ (by decide)

theorem within_of_down {q p num den : Nat} (h : Down q p num den) : Within q p num den ∧ Within p q den num := by
  obtain ⟨some_, pos, low, up⟩ := h
  have wide : q * den * (2 ^ 51 - 1) ≤ p * num * 2 ^ 51 := Nat.mul_le_mul low (by decide)
  exact ⟨⟨pos, wide, Nat.le_of_lt up⟩, some_, Nat.le_of_lt up, wide⟩

/-- In either order of the tokens the ratio stands for the pool's price: `num / den` for a base that is the first token,
`den / num` for one that is the second. -/
theorem within_of_is {r : Ratio} {num den : Nat} (h : Is r num den) :
    Within (PriceRound.quoteOf (seen r) false).toNat (PriceRound.baseOf (seen r) false).toNat num den ∧
      Within (PriceRound.quoteOf (seen r) true).toNat (PriceRound.baseOf (seen r) true).toNat den num := by
  change Within r.second.toNat r.first.toNat num den ∧ Within r.first.toNat r.second.toNat den num
  by_cases above : den ≤ num
  · exact within_of_down (h.1 above)
  · exact (within_of_down (h.2 (Nat.lt_of_not_le above))).symm

/-- **One pool.** The price of a look lies above the exact `num / den × 10^exp` by at most `1 / (2^51 - 1)` of it, and
below it by less than one millionth and `2^-51` of it. -/
theorem look_pool_near {p : PoolSeen} {flags exp : UInt64} {x : Looked} {num den : Nat}
    (h : (lookPool p flags exp).eval = .ok x) (small : exp.toNat ≤ 19)
    (near : Within (PriceRound.quoteOf p (flags &&& 1 != 0)).toNat (PriceRound.baseOf p (flags &&& 1 != 0)).toNat num den) :
    x.spot.toNat * den * (2 ^ 51 - 1) ≤ num * 10 ^ exp.toNat * 2 ^ 51 ∧
      num * 10 ^ exp.toNat * (2 ^ 51 - 1) ≤ (x.spot.toNat + 1) * den * 2 ^ 51 := by
  have is := (PriceRound.look_pool_is h small).1
  obtain ⟨pos, above, below⟩ := near
  generalize (PriceRound.quoteOf p (flags &&& 1 != 0)).toNat = quote at *
  generalize (PriceRound.baseOf p (flags &&& 1 != 0)).toNat = base at *
  generalize 10 ^ exp.toNat = scale at *
  have low := Nat.div_mul_le_self (quote * scale) base
  have up := Nat.lt_div_mul_add (a := quote * scale) (b := base) pos
  rw [← is] at low up
  generalize x.spot.toNat = spot at *
  have up : quote * scale ≤ (spot + 1) * base := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.le_of_lt up
  constructor
  · refine cancel pos ?_
    calc spot * den * (2 ^ 51 - 1) * base = spot * base * (den * (2 ^ 51 - 1)) := by ac_rfl
      _ ≤ quote * scale * (den * (2 ^ 51 - 1)) := Nat.mul_le_mul_right _ low
      _ = quote * den * (2 ^ 51 - 1) * scale := by ac_rfl
      _ ≤ base * num * 2 ^ 51 * scale := Nat.mul_le_mul_right _ above
      _ = num * scale * 2 ^ 51 * base := by ac_rfl
  · refine cancel pos ?_
    calc num * scale * (2 ^ 51 - 1) * base = base * num * (2 ^ 51 - 1) * scale := by ac_rfl
      _ ≤ quote * den * 2 ^ 51 * scale := Nat.mul_le_mul_right _ below
      _ = quote * scale * (den * 2 ^ 51) := by ac_rfl
      _ ≤ (spot + 1) * base * (den * 2 ^ 51) := Nat.mul_le_mul_right _ up
      _ = (spot + 1) * den * 2 ^ 51 * base := by ac_rfl

/-- **Two pools**, each with stored price or reserves. With `ε = 2^-51` the price is at most the exact product over
`(1 - ε)^2`, and above the product times `(1 - ε)^2`, less one millionth and the hop's price over `1 - ε`. -/
theorem look_hop_near {p q : PoolSeen} {flags exp : UInt64} {x : Looked} {num den hopNum hopDen : Nat}
    (h : (lookHop p q flags exp).eval = .ok x) (small : exp.toNat ≤ 19)
    (near : Within (PriceRound.quoteOf p (flags &&& 1 != 0)).toNat (PriceRound.baseOf p (flags &&& 1 != 0)).toNat num den)
    (hop : Within (PriceRound.quoteOf q (flags &&& 2 != 0)).toNat (PriceRound.baseOf q (flags &&& 2 != 0)).toNat hopNum hopDen) :
    x.spot.toNat * (den * hopDen) * ((2 ^ 51 - 1) * (2 ^ 51 - 1)) ≤ num * hopNum * 10 ^ exp.toNat * (2 ^ 51 * 2 ^ 51) ∧
      num * hopNum * 10 ^ exp.toNat * ((2 ^ 51 - 1) * (2 ^ 51 - 1) * (2 ^ 51 - 1)) ≤
        (x.spot.toNat + 1) * (den * hopDen) * (2 ^ 51 * 2 ^ 51 * (2 ^ 51 - 1)) + hopNum * den * (2 ^ 51 * 2 ^ 51 * 2 ^ 51) := by
  have is := PriceRound.look_hop_is h small
  dsimp only at is
  obtain ⟨_, low, up, _⟩ := is
  obtain ⟨pos, above, below⟩ := near
  obtain ⟨hopPos, hopAbove, hopBelow⟩ := hop
  generalize (PriceRound.quoteOf p (flags &&& 1 != 0)).toNat = quote at *
  generalize (PriceRound.baseOf p (flags &&& 1 != 0)).toNat = base at *
  generalize (PriceRound.quoteOf q (flags &&& 2 != 0)).toNat = usdc at *
  generalize (PriceRound.baseOf q (flags &&& 2 != 0)).toNat = sol at *
  generalize 10 ^ exp.toNat = scale at *
  generalize x.spot.toNat = spot at *
  generalize 2 ^ 51 - 1 = j at *
  generalize 2 ^ 51 = k at *
  have both : 0 < sol * base := Nat.mul_pos hopPos pos
  constructor
  · refine cancel both ?_
    calc spot * (den * hopDen) * (j * j) * (sol * base) = spot * (sol * base) * (den * hopDen * (j * j)) := by ac_rfl
      _ ≤ quote * scale * usdc * (den * hopDen * (j * j)) := Nat.mul_le_mul_right _ low
      _ = quote * den * j * (usdc * hopDen * j) * scale := by ac_rfl
      _ ≤ base * num * k * (sol * hopNum * k) * scale := Nat.mul_le_mul_right _ (Nat.mul_le_mul above hopAbove)
      _ = num * hopNum * scale * (k * k) * (sol * base) := by ac_rfl
  · refine cancel both ?_
    calc num * hopNum * scale * (j * j * j) * (sol * base)
        = base * num * j * (sol * hopNum * j) * (scale * j) := by ac_rfl
      _ ≤ quote * den * k * (usdc * hopDen * k) * (scale * j) := Nat.mul_le_mul_right _ (Nat.mul_le_mul below hopBelow)
      _ = quote * scale * usdc * (den * hopDen * (k * k * j)) := by ac_rfl
      _ ≤ ((spot + 1) * (sol * base) + usdc * base) * (den * hopDen * (k * k * j)) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt up)
      _ = (spot + 1) * (den * hopDen) * (k * k * j) * (sol * base) + usdc * hopDen * j * (base * den * (k * k)) := by
          rw [Nat.add_mul]
          congr 1 <;> ac_rfl
      _ ≤ (spot + 1) * (den * hopDen) * (k * k * j) * (sol * base) + sol * hopNum * k * (base * den * (k * k)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hopAbove) _
      _ = (spot + 1) * (den * hopDen) * (k * k * j) * (sol * base) + hopNum * den * (k * k * k) * (sol * base) := by
          congr 1
          ac_rfl
      _ = ((spot + 1) * (den * hopDen) * (k * k * j) + hopNum * den * (k * k * k)) * (sol * base) :=
          (Nat.add_mul ..).symm

end PerpUpG0004.PriceConcentrated
