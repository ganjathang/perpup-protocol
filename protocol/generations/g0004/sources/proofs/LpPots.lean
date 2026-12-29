/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Statements that the pool accounting on the new Core adds, as far as they are arithmetic or hold in the
  transition model. They say nothing about Core: that a refresh books every loss, and that a payment the
  pool values allow is one Core accepts, is taken from the pinned Core and not proved here.
-/
import PerpUpG0004.LpModel
import PerpUpG0004.Wrapper.LpFees

namespace PerpUpG0004.LpPots
open LeanSVM PerpUpG0004.Wrapper PerpUpG0004.LpModel

/-- **A leaver takes nothing from those who stay.** A payment of at most the leaver's part of the equity
    leaves every remaining share at least the equity it had. -/
theorem leave_no_dilution {E T paid pay : Nat} (inside : paid ≤ T) (fair : pay * T ≤ paid * E) :
    E * (T - paid) ≤ (E - pay) * T := by
  have le : pay * T ≤ E * T := Nat.le_trans fair (by rw [Nat.mul_comm E]; exact Nat.mul_le_mul_right _ inside)
  rw [Nat.mul_sub, Nat.sub_mul]
  rw [Nat.mul_comm E paid]
  omega

/-- The payment the program computes is such a payment. -/
theorem payment_fair (E T paid : Nat) : (paid * E / T) * T ≤ paid * E := Nat.div_mul_le_self _ _

/-- **A joiner lowers nobody's share, whatever of the unpaid gain finally arrives.** `base` is the equity,
    the whole unpaid gain `R` and the buffer, and a joiner pays for `minted` shares at least their part of
    it, rounded up (`LpModel.cost_bounds`). Whether `U ≤ R` of the gain is paid in the end, a share of
    those who stayed is worth at least what it would have been worth without the joiner. -/
theorem deposit_no_dilution {E R B T minted cost U : Nat} (paid : minted * (E + R + B) ≤ cost * T) (part : U ≤ R) :
    (E + U + B) * (T + minted) ≤ (E + cost + U + B) * T := by
  have le : minted * (E + U + B) ≤ cost * T :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) paid
  have split : E + cost + U + B = E + U + B + cost := by omega
  rw [split, Nat.mul_add (E + U + B) T minted, Nat.add_mul (E + U + B) cost T, Nat.mul_comm (E + U + B) minted]
  omega

/-- **A payment within the pool's free money leaves the reserve and the margin.** The reserve `K` is 3.33 times
    the value of the position (`LpModel.reserve_exact`). Core asks that the equity still covers the initial margin; that
    it then accepts the withdrawal is Core's statement and not proved here. -/
theorem reserve_passes_core {F E I K pay : Nat} (within : pay ≤ available F E I K) (some : 0 < pay) :
    K ≤ E - pay ∧ I ≤ E - pay ∧ pay ≤ F := by
  unfold available at within
  omega

/-- **The pots are split the same whatever else is there.** A settlement gives the treasury its part of the
    reward pot alone: neither the pool's capital, nor the buffer, nor a donation to any escrow moves it. The
    pool receives its part of the reward and the whole buffer that has been released. -/
theorem pots_split (s : State) (given : Nat) :
    (LpModel.settleFees s).feeEscrow - s.feeEscrow = s.income - lpPart s.income s.carry
      ∧ (LpModel.settleFees { s with free := s.free + given }).held = (LpModel.settleFees s).held
      ∧ (LpModel.settleFees { s with free := s.free + given }).feeEscrow = (LpModel.settleFees s).feeEscrow
      ∧ (LpModel.settleFees s).free = s.free + lpPart s.income s.carry + s.returned := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [LpModel.settleFees]
  omega

/-- **The traders keep their protection.** Before the market is resolved the program takes nothing out of
    the buffer pot, and afterwards all of it. -/
theorem buffer_after_resolution (status buffer : UInt64) :
    (status ≠ 2 → bufferDue status buffer = 0) ∧ bufferDue 2 buffer = buffer := by
  unfold bufferDue
  refine ⟨fun h => ?_, by simp⟩
  simp [h]

end PerpUpG0004.LpPots
