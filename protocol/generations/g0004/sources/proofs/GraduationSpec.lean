/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The quantities of a graduation as whole numbers, with the numbers of the policy written out. The
  Wrapper's and the Verifier's computations are each proved to give exactly these.
-/

set_option autoImplicit false

namespace PerpUpG0004.GraduationSpec

/-- The depth risk `D`: 15% of the depth of both venues. -/
def risk (depth : Nat) : Nat := depth * 15 / 100

/-- The ceiling of a market. -/
def ceiling (price depth : Nat) : Nat :=
  min 10000000000000 (min 100000000000000 (risk depth * 4 / 45) * 1000000 / price)

/-- The ceiling a reservation asks for: three quarters, rounded up. -/
def reservation (price depth : Nat) : Nat := (ceiling price depth * 3 + 3) / 4

/-- At the price and depth it was made with, a reservation is inside the graduation's bounds, down to one contract. -/
theorem reservation_fits (price depth : Nat) :
    (ceiling price depth + 1) / 2 ≤ reservation price depth ∧ reservation price depth ≤ ceiling price depth := by
  unfold reservation; omega

/-- The base capacity `C0` of the matcher, from the pool's cash and the depth risk. -/
def base (price depth cash : Nat) : Nat :=
  min 10000000000000 (min cash (risk depth) * 1000000 / (15 * price))

/-- The ceiling of the matcher. -/
def maxOi (price depth cash : Nat) : Nat := min 10000000000000 (base price depth cash * 2)

/-- A pool with capacity has a matcher ceiling. -/
theorem maxOi_pos {price depth cash : Nat} (h : base price depth cash ≠ 0) : maxOi price depth cash ≠ 0 := by
  unfold maxOi; omega

/-- The matcher's ceiling is at least the base capacity. -/
theorem base_le_maxOi (price depth cash : Nat) : base price depth cash ≤ maxOi price depth cash := by
  have h : base price depth cash ≤ 10000000000000 := Nat.min_le_left _ _
  unfold maxOi; omega

/-- A larger cash balance never gives a smaller base capacity. -/
theorem base_mono_cash (price depth : Nat) {a b : Nat} (h : a ≤ b) : base price depth a ≤ base price depth b := by
  have m : min a (risk depth) * 1000000 ≤ min b (risk depth) * 1000000 := Nat.mul_le_mul_right _ (by omega)
  have d := Nat.div_le_div_right (c := 15 * price) m
  unfold base; omega

end PerpUpG0004.GraduationSpec
