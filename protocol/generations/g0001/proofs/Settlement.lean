-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Std

/-! G-024 and G-013. Lock settlement, redemption and equity in natural numbers.
P is the actual amount withdrawn. The proof assumes lots tile the interval and
the account layer pays each lot once. It makes no progress or CPI claim. -/
namespace PerpUp.Gen1.Settlement

def endpoint (P U x : Nat) := P * x / U
def due (P U a b : Nat) := endpoint P U b - endpoint P U a

theorem ordered (P U : Nat) {a b : Nat} (h : a ≤ b) :
    endpoint P U a ≤ endpoint P U b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left P h)

theorem split (P U : Nat) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    due P U a b + due P U b c = due P U a c := by
  have := ordered P U hab
  have := ordered P U hbc
  unfold due
  omega

def payouts (P U start : Nat) : List Nat → List Nat
  | [] => []
  | size :: more => due P U start (start + size) :: payouts P U (start + size) more

theorem telescope (P U : Nat) (sizes : List Nat) (start : Nat) :
    (payouts P U start sizes).sum = due P U start (start + sizes.sum) := by
  induction sizes generalizing start with
  | nil => simp [payouts, due]
  | cons n rest ih =>
    simp only [payouts, List.sum_cons, ih, ← Nat.add_assoc]
    exact split P U (by omega) (by omega)

theorem sum_permutation {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

theorem conservation (P U : Nat) (sizes paid : List Nat) (positive : U > 0)
    (tiles : sizes.sum = U) (order : paid.Perm (payouts P U 0 sizes)) :
    paid.sum = P := by
  rw [sum_permutation order, telescope, tiles]
  simp [due, endpoint, Nat.mul_div_cancel _ positive]

theorem rounding (P U a b : Nat) (positive : U > 0) (_h : a ≤ b) :
    due P U a b * U < P * (b - a) + U ∧
    P * (b - a) < due P U a b * U + U := by
  have first := Nat.mod_add_div (P * a) U
  have last := Nat.mod_add_div (P * b) U
  have := Nat.mod_lt (P * a) positive
  have := Nat.mod_lt (P * b) positive
  unfold due endpoint
  rw [Nat.mul_comm _ U, Nat.mul_sub, Nat.mul_sub]
  omega

/-! G-013, SPEC 10.4–10.5. When shares leave the pool at the rounded-down
equity price, the equity per remaining share cannot decrease. More precisely,
the entire increase in the cross-multiplied comparison is the discarded
remainder. For Redeem the shares leaving are the burned shares minus the
shares retained as a lock lot; for SettleLocked the whole locked class leaves.
These results assume the specified pre-state and payout formula. They do
not verify the lock calculation, handler execution or token transfers. -/

theorem withdrawal_remainder (E T leaving : Nat) (_positive : 0 < T)
    (available : leaving ≤ T) :
    (E - leaving * E / T) * T =
      E * (T - leaving) + (leaving * E) % T := by
  have fits : leaving * E ≤ T * E := Nat.mul_le_mul_right E available
  have scaled := Nat.mod_add_div (leaving * E) T
  rw [Nat.mul_comm T ((leaving * E) / T)] at scaled
  rw [Nat.mul_comm T E] at fits
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm E leaving]
  omega

theorem redeem_no_dilution (E A L shares lock : Nat) (positive : 0 < A + L)
    (burnable : shares ≤ A) (retained : lock ≤ shares) :
    E * ((A - shares) + (L + lock)) ≤
      (E - (shares - lock) * E / (A + L)) * (A + L) := by
  have supply : (A - shares) + (L + lock) = (A + L) - (shares - lock) := by omega
  rw [supply, withdrawal_remainder E (A + L) (shares - lock) positive (by omega)]
  omega

theorem settle_no_dilution (E A L : Nat) (locked : 0 < L) :
    E * A ≤ (E - L * E / (A + L)) * (A + L) := by
  rw [withdrawal_remainder E (A + L) L (by omega) (by omega)]
  simp

#print axioms redeem_no_dilution
#print axioms settle_no_dilution

end PerpUp.Gen1.Settlement
