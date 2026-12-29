/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a joiner would lose by leaving at once, at unchanged values and with enough free money. Arithmetic of the model alone: no
  statement here is about the program.
-/
import PerpUpG0004.LpModel

set_option autoImplicit false

namespace PerpUpG0004.LpLoss

open PerpUpG0004.LpModel

/-- What the `m` new shares are worth right after a deposit that costs `c`, in a pool that had the equity `E` for `T` shares. -/
def worthAfter (m c T E : Nat) : Nat := m * (E + c) / (T + m)

/-- The cost less what leaving would pay, the exit fee included. -/
def lossOf (m c T E : Nat) : Nat := c - worthAfter m c T E + feeOf (worthAfter m c T E) m (T + m)

section
variable {m c T E : Nat}

/-- **New shares are worth at most what they cost**, if the cost is at least their part of the equity. -/
theorem worth_le_cost (paid : m * E ≤ c * T) : worthAfter m c T E ≤ c := by
  unfold worthAfter
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm T c]
  have : m * c = c * m := Nat.mul_comm m c
  have : (T + m) * c = T * c + m * c := Nat.add_mul T m c
  have : T * c = c * T := Nat.mul_comm T c
  omega

/-- **The figure is at least one unit and at most the cost.** -/
theorem loss_bounds (some' : 0 < T) (cost : 0 < c) (paid : m * E ≤ c * T) : 1 ≤ lossOf m c T E ∧ lossOf m c T E ≤ c := by
  have a := worth_le_cost paid
  have f := fee_le (worthAfter m c T E) m (T + m)
  have g : 0 < worthAfter m c T E → 0 < feeOf (worthAfter m c T E) m (T + m) := fun w => by
    unfold feeOf
    rw [ite_eq_right (by omega)]
    omega
  unfold lossOf
  omega

/-- **Leaving at once pays exactly the cost less the figure**, if the values are those right after the deposit and the whole worth of
    the shares is free: all shares are burned, and their worth less the exit fee is `c - lossOf`. -/
theorem leaving_pays {Q : Nat} (paid : m * E ≤ c * T) (free : m * (E + c) ≤ Q * (T + m)) :
    burnable m (T + m) (E + c) Q = m ∧
      m * (E + c) / (T + m) - feeOf (m * (E + c) / (T + m)) m (T + m) = c - lossOf m c T E := by
  have a := worth_le_cost paid
  have f := fee_le (worthAfter m c T E) m (T + m)
  refine ⟨burnable_full free, ?_⟩
  unfold lossOf
  unfold worthAfter at *
  omega
end

end PerpUpG0004.LpLoss
