/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Closing a market: what the holder of the last shares is paid, and that the unpaid counter still covers the last locked
  lot of an epoch. Both are statements about the amounts the program orders when an instruction succeeds. Neither says
  that an instruction will succeed, or that Core or the Token program carry an order out.
-/
import PerpUpG0003.LpExits
import PerpUpG0003.LpCohort

namespace PerpUpG0003.LpClosure

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpCohort PerpUpG0003.Wrapper

/-- **The last holder is paid all of it.** If the shares that a successful `redeemResolved` burns are all the shares of
    the pool, the amount it orders is the whole of `E`, the capital and locked margin of the pool's portfolio, not a
    rounded part of it, no share is left in the mint afterwards, and `E` is at most the capital. -/
theorem last_holder {s w z t : SvmState} {program data : UInt64} {a : UInt64 → UInt64} (r : Redeemed s w z t program data a)
    (all : s.readU64 (data + 1) = poolShares w a) :
    worth w a (s.readU64 (data + 1)) = poolEquity w a ∧ z.readU64 (a 2 + 88 + mintSupply) = 0 ∧
      poolEquity w a ≤ w.readU64 (a 4 + 88 + Pfl.capital) := by
  have q := r.exactly
  have whole : worth w a (s.readU64 (data + 1)) = poolEquity w a := by
    apply UInt64.toNat_inj.mp
    rw [q.2.2, all, Nat.mul_div_cancel_left _ q.2.1]
  have supply : poolShares w a = w.readU64 (a 2 + 88 + mintSupply) := by
    unfold poolShares
    rw [r.unlocked]
    exact UInt64.add_zero _
  refine ⟨whole, ?_, whole ▸ r.funded⟩
  have b := r.burned
  rw [all, supply] at b
  have n := congrArg UInt64.toNat b
  rw [UInt64.toNat_add] at n
  apply UInt64.toNat_inj.mp
  change _ = 0
  have l1 := (z.readU64 (a 2 + 88 + mintSupply)).toNat_lt
  have l2 := (w.readU64 (a 2 + 88 + mintSupply)).toNat_lt
  omega

/-- **The unpaid counter still covers any lot that was not collected.** `start` is the state right after a settlement,
    with `settledUnpaid` at what was unpaid before, `before`, plus the recorded payment `Q` (`settle_locked`); `lots` were
    collected since and `x` is another range of the same epoch. Then the counter is at least the amount that `x` is due, so
    the counter's check in `collectLocked` cannot refuse it. -/
theorem lot_still_covered {before : Nat} {total quote : UInt64} {program_ pool_ : UInt64} {s t : SvmState}
    {l : List LpModel.Lot} {lots : List (UInt64 × UInt64)} {x : UInt64 × UInt64} (tiles : LpModel.Tiles l total.toNat)
    (another : Among ((x :: lots).map fun y => ⟨0, y.1.toNat, y.2.toNat⟩) l)
    (settled : (s.readU64 (pool_ + 88 + Pool.settledUnpaid)).toNat = before + quote.toNat)
    (collected : Collections program_ pool_ s t (lots.map fun y => lotPayment y.1 y.2 total quote)) :
    before + (lotPayment x.1 x.2 total quote).toNat ≤ (t.readU64 (pool_ + 88 + Pool.settledUnpaid)).toNat := by
  have sum := unpaid_total collected
  have bound := cohort_orders (quote := quote) tiles another
  simp only [List.map_cons, List.sum_cons] at bound
  rw [List.map_map] at sum
  have same : (lots.map (UInt64.toNat ∘ fun y => lotPayment y.1 y.2 total quote)) =
      lots.map (fun y => (lotPayment y.1 y.2 total quote).toNat) := rfl
  rw [same] at sum
  omega

end PerpUpG0003.LpClosure
