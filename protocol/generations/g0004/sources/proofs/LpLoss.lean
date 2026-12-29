/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a joiner would lose by leaving at once, at unchanged values and with enough free money. `leaving_pays` is arithmetic of the
  model. `leaving_exact` is the same about the program's formulas for a deposit and for a redemption; that a run applies them to the
  values it reads is said in LpDepositValue.lean and LpRedeemValue.lean.
-/
import PerpUpG0004.LpModel

set_option autoImplicit false

namespace PerpUpG0004.LpLoss

open PerpUpG0004.Wrapper PerpUpG0004.LpModel

/-- **Leaving at once pays exactly the cost less the figure**, if the values are those right after the deposit, mark and look
    included, the equity fits 64 bits and the whole worth of the shares at the mark is free: all shares are burned, and their
    worth less the exit fee, out of the equity less the loss `L` up to the look, is `c - lossOf`. -/
theorem leaving_pays {m c T E L Q : Nat} (paid : m * E ≤ c * T) (fits : E + c < 2 ^ 64) (free : m * (E + c) ≤ Q * (T + m)) :
    burnable m (T + m) (E + c) Q = m ∧
      m * (E + c - L) / (T + m) - feeOf (m * (E + c - L) / (T + m)) m (T + m) = c - lossOf m c T E L := by
  have a := worth_le_cost L paid
  have f := fee_le (worthAfter m c T E L) m (T + m)
  have w : worthAfter m c T E L = m * (E + c - L) / (T + m) := by
    unfold worthAfter; rw [Nat.min_eq_left (by omega)]
  refine ⟨burnable_full free, ?_⟩
  unfold lossOf
  rw [w] at a f ⊢
  omega

/-- **The program's formulas agree on it.** `m` shares were bought for `c` in a pool with the equity `E` for `T` shares. If the pool
    then has the equity `E + c` for `T + m` shares, less `L` at the look, and `Q` is free, enough for the whole worth of the `m` shares, the formulas of a
    redemption burn all of them and pay the cost less `exitLoss`, which is what the buyer signed a limit for. -/
theorem leaving_exact {m c T E L Q : UInt64} (some' : 0 < T.toNat) (shares : T.toNat + m.toNat < 2 ^ 64)
    (fits : E.toNat + c.toNat < 2 ^ 64) (paid : m.toNat * E.toNat ≤ c.toNat * T.toNat) (inside : Q ≤ E + c)
    (free : m.toNat * (E.toNat + c.toNat) ≤ Q.toNat * (T.toNat + m.toNat)) :
    burnedShares m (T + m) (E + c) Q = m ∧
      (shareOf m (less (E + c) L) (T + m) - exitFee (shareOf m (less (E + c) L) (T + m)) m (T + m)).toNat
        = c.toNat - (exitLoss m c T E L).toNat := by
  have t : (T + m).toNat = T.toNat + m.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt shares]
  have e : (E + c).toNat = E.toNat + c.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have w : (less (E + c) L).toNat = E.toNat + c.toNat - L.toNat := by rw [less_exact, e]
  obtain ⟨a, b⟩ := leaving_pays (L := L.toNat) paid fits free
  have gross := share_exact m (less (E + c) L) (T + m) (by omega) (by omega)
  have fee := fee_exact (shareOf m (less (E + c) L) (T + m)) m (T + m)
  refine ⟨UInt64.toNat_inj.mp ?_, ?_⟩
  · rw [burned_exact _ _ _ _ (UInt64.le_iff_toNat_le.mp inside), t, e, a]
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [fee]; exact fee_le _ _ _)), fee, gross, t, w, b,
      loss_exact m c T E L some' shares paid]

end PerpUpG0004.LpLoss
