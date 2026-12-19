/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors
-/
import PerpUpGen1.Launch.PoolMath

namespace PerpUpGen1.Launch

/-- The nonnegative target numerator can be computed without subtracting two
    wide products: after adding the available-equity product, it is A * E. -/
theorem reserve_complement (a l e q : Nat) (hq : q ≤ e) :
    (e - q) * (a + l) + q * (a + l) = a * e + l * e := by
  rw [← Nat.add_mul, Nat.sub_add_cancel hq, Nat.mul_add]
  rw [Nat.mul_comm e a, Nat.mul_comm e l]

/-- On the non-saturated path, the complement of the freeze ceiling is the
    payable-share floor. This is the exact integer identity used by redeemShares. -/
theorem payable_floor (s den ratio : Nat) (hd : 0 < den) (hr : ratio ≤ den) :
    s - (s * (den - ratio) + (den - 1)) / den = s * ratio / den := by
  let k := s * ratio / den
  let r := s * ratio % den
  have split : den * k + r = s * ratio := Nat.div_add_mod _ _
  have small : r < den := Nat.mod_lt _ hd
  have hk : k ≤ s := Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm den s]
    exact Nat.mul_le_mul_left s hr)
  have carry : den * (s - k) + den * k = s * den := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk, Nat.mul_comm den s]
  have hdiff : s * ratio ≤ s * den := Nat.mul_le_mul_left s hr
  have htarget : s * (den - ratio) + (den - 1) = den * (s - k) + (den - 1 - r) := by
    rw [Nat.mul_sub]
    clear hk
    omega
  rw [htarget, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  change s - (s - k) = k
  exact Nat.sub_sub_self hk

end PerpUpGen1.Launch
