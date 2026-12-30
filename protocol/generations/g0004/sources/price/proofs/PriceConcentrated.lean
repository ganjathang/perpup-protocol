-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.Price.Concentrated
import PerpUpG0004.PriceRound

/-!
# The ratio of a pool with concentrated liquidity

For every stored price: which are served, that every other is refused, how far the ratio may lie from the exact price and
on which side.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

namespace PerpUpG0004.PriceConcentrated
open PerpUpG0004.Price PerpUpG0004.Price.Concentrated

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
