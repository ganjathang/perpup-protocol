/-
  SPDX-License-Identifier: Apache-2.0
  Witnesses and negative controls for the Launch proofs. Every fact here is kernel-checked (`decide` evaluates
  in the kernel; no `native_decide`).

  Witness: a concrete instance where all premises of a theorem hold together (non-vacuity).
  Negative control: a concrete instance of a specification's conclusion, plus the same instance with one output
  perturbed, which the specification rejects (the specification is neither trivially true nor trivially false).

  Not witnessed here (see README): a concrete successful run of `handleSell`, `buyCore`, `handleClaim`,
  `handleGraduate` or of `entrypoint`; their premises include a run through token CPIs, which is not evaluated
  in the kernel. The positive instances of `Sell.Outcome` and `BuyLink.Outcome` below show that those
  conclusions are satisfiable, not that a run exists.
-/
import PerpUpCurveFirst.LaunchProofs.Solvency
import PerpUpCurveFirst.LaunchProofs.Claim
import PerpUpCurveFirst.LaunchProofs.StateMachine
import PerpUpCurveFirst.LaunchProofs.Dispatch

namespace PerpUpCurveFirst.LaunchProofs.Sanity

open LeanSVM LeanSVM.Verify PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms
open PerpUpCurveFirst.LaunchProofs.Arith PerpUpCurveFirst.LaunchProofs.Solvency
open PerpUpCurveFirst.LaunchProofs.Claim

/-! ### Arithmetic -/

/-- Witness for `buy_reserve_le_target` and `sellOutput_le_exact`. -/
theorem arith_premises : (0 : Nat) < 500000000 ∧ (1000 : Nat) ≠ 5000 := by decide

/-- Arithmetic premise witness for `roundTrip_noProfit` and `roundTrip_noProfit_of_cases` (supply 1, reserve 0,
    opening virtual pool). This tuple does not satisfy `Solvency.Inv` and is not claimed reachable. -/
theorem roundTrip_premises : 0 < (1 : Nat) ∧ buySpend 10095000 0 = 10000000 ∧ buyOutput 10000000 9500000000 2000000000000 = 2103049421 ∧
    0 < (10000000 : Nat) ∧ (2103049421 : Nat) < 2000000000000 := by decide

/-- Negative control for `buyFee_ceil`: a fee one atom lower than `buyFee` violates the lower bound. -/
theorem buyFee_negative : buyFee 10000000 = 95000 ∧ ¬ (10000000 * 95 ≤ (buyFee 10000000 - 1) * 10000) := by decide

/-- Negative control for `sellOutput_le_exact`: one more atom than the formula exceeds the exact amount. -/
theorem sellOutput_negative : sellOutput 1000 5000 1000000 9501000000 1999999995000 = 4 ∧
    ¬ ((4 + 1) * (1999999995000 + 1000) ≤ 1000 * 9501000000) := by decide

/-- Negative control for `sellFee_spec`: without the cap, a one-atom output would net zero. -/
theorem sellFee_negative : sellFee 1 = 0 ∧ sellNet 1 = 1 ∧ sellNominalFee 1 = 1 := by decide

/-! ### Solvency -/

/-- Witnesses for `inv_buy` and `inv_sell` premises, and a negative control for `Inv`: a curve whose virtual
    quote does not equal opening quote plus reserve violates the invariant. -/
theorem inv_premises_and_negative : Inv opened ∧ buyOutput (buySpend 10095000 0) 9500000000 2000000000000 < 2000000000000 ∧
    Inv (buyStep opened 10095000) ∧
    (2103049421 : Nat) ≤ (buyStep opened 10095000).supply ∧
    ¬ Inv { buyStep opened 10095000 with vq := (buyStep opened 10095000).vq + 1 } := by
  refine ⟨inv_opened, by decide, inv_buy inv_opened (by decide), by decide, ?_⟩
  unfold Solvency.Inv; decide

/-- A full round of the invariant: buy, partial sale, external burn, last sale; the reserve ends at zero. -/
theorem inv_full_round : let c1 := buyStep opened 10095000
    let c2 := sellStep c1 1000000000
    let c3 := externalBurn c2 3049421
    let c4 := sellStep c3 c3.supply
    c4.reserve = 0 ∧ c4.supply = 0 := by decide

/-- Witness for `sellAll_covered`: a sequence of sales from a reachable state pays out exactly the reserve. -/
theorem sellAll_witness : (sellAll (buyStep opened 10095000) [1000000000, 0, 1103049421]).2 = 10000000 := by decide

/-! ### Claim -/

/-- Witnesses for `claimBurn_le_exact` (`amount ≠ supply`) and `claim_ratio_monotone` (`amount ≤ supply`), and a
    negative control: one more Vault share than `claimBurn` exceeds the exact pro-rata share. -/
theorem claim_premises_and_negative : (3 : Nat) ≠ 7 ∧ (3 : Nat) ≤ 7 ∧ claimBurn 3 7 1000 = 428 ∧ ¬ ((428 + 1) * 7 ≤ 3 * 1000) := by decide

/-- Witness for `claimAll_covered`: three dust holders claiming in sequence redeem exactly the receipt. -/
theorem claimAll_witness : (claimAll (3, 2) [1, 1, 1]).2 = 2 ∧ (claimAll (3, 2) [1, 1, 1]).1 = (0, 0) := by decide

/-! ### Concrete states -/

/-- A state with the given 64-bit and 8-bit memory cells, starting from the empty state with a stack pointer at the
    top of the stack region. -/
def mkState (w64 : List (UInt64 × UInt64)) (w8 : List (UInt64 × UInt8)) : SvmState :=
  let s0 : SvmState := { SvmState.empty with stackSp := 0x200001000 }
  let s1 := w64.foldl (fun s (a, v) => s.writeU64 a v) s0
  w8.foldl (fun s (a, v) => s.writeU8 a v) s1

/-! #### Sell -/

abbrev arrS : UInt64 := 0x200000E00
abbrev dataS : UInt64 := 0x400100000
abbrev curveS : UInt64 := 0x400000000
abbrev mintS : UInt64 := 0x400010000
abbrev escrowS : UInt64 := 0x400020000
abbrev sellerS : UInt64 := 0x400030000

/-- Entry state of a sale of 1,000 of 5,000 shares (reserve 1,000,000, vq 9,501,000,000). -/
def sellPre : SvmState := mkState
  [(arrS, sellerS), (arrS + 8, curveS), (arrS + 16, mintS), (arrS + 40, escrowS),
   (dataS + 1, 1000), (dataS + 9, 0),
   (curveS + 88 + 128, 1000000), (curveS + 88 + 112, 9501000000), (curveS + 88 + 120, 1999999995000),
   (mintS + 88 + 36, 5000), (escrowS + 88 + 64, 1000000)]
  [(sellerS + 1, 1), (curveS + 88 + 8, 0), (dataS + 17, 0)]

/-- The final state `handleSell_spec` describes: output 4, net 3. -/
def sellPost (reserve : UInt64) : SvmState := mkState
  [(arrS, sellerS), (arrS + 8, curveS), (arrS + 16, mintS), (arrS + 40, escrowS),
   (dataS + 1, 1000), (dataS + 9, 0),
   (curveS + 88 + 128, reserve), (curveS + 88 + 112, 9501000000 - 4), (curveS + 88 + 120, 1999999995000 + 1000),
   (mintS + 88 + 36, 5000 - 1000), (escrowS + 88 + 64, 1000000 - 4)]
  [(sellerS + 1, 1), (curveS + 88 + 8, 0), (dataS + 17, 0)]

/-- Negative control for `Sell.Outcome`: it holds for the correct final state and fails when the reserve is off by
    one atom. -/
theorem sell_outcome_control : Sell.Outcome sellPre (sellPost (1000000 - 4)) arrS dataS ∧
    ¬ Sell.Outcome sellPre (sellPost (1000000 - 3)) arrS dataS := by
  unfold Sell.Outcome Sell.view; decide

/-- Witness that `Sell.Layout` and `StackOk` hold together on this entry state. -/
theorem sell_layout_witness : StackOk sellPre ∧ Sell.Layout sellPre arrS dataS := by
  refine ⟨by unfold StackOk; decide, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first | (unfold InInput; decide) | (unfold spansDisjoint; decide)

/-! #### Buy -/

/-- Entry state of a purchase of 10,095,000 atoms on the opened curve. -/
def buyPre : SvmState := mkState
  [(arrS, sellerS), (arrS + 8, curveS), (arrS + 16, mintS), (arrS + 40, escrowS),
   (dataS + 1, 10095000), (dataS + 9, 0),
   (curveS + 88 + 128, 0), (curveS + 88 + 112, 9500000000), (curveS + 88 + 120, 2000000000000),
   (mintS + 88 + 36, 0), (escrowS + 88 + 64, 0)]
  [(sellerS + 1, 1), (curveS + 88 + 8, 0)]

def buyPost (vs : UInt64) : SvmState := mkState
  [(arrS, sellerS), (arrS + 8, curveS), (arrS + 16, mintS), (arrS + 40, escrowS),
   (dataS + 1, 10095000), (dataS + 9, 0),
   (curveS + 88 + 128, 10000000), (curveS + 88 + 112, 9510000000), (curveS + 88 + 120, vs),
   (mintS + 88 + 36, 2103049421), (escrowS + 88 + 64, 10000000)]
  [(sellerS + 1, 1), (curveS + 88 + 8, 0)]

/-- Negative control for `BuyLink.Outcome`: it holds for the correct final state and output and fails when the
    virtual shares are off by one. -/
theorem buy_outcome_control : BuyLink.Outcome buyPre (buyPost (2000000000000 - 2103049421)) arrS dataS 2103049421 ∧
    ¬ BuyLink.Outcome buyPre (buyPost (2000000000000 - 2103049420)) arrS dataS 2103049421 := by
  unfold BuyLink.Outcome BuyLink.view; decide

/-! #### Reopen: a concrete successful run -/

abbrev programR : UInt64 := 0x400050000
abbrev curveR : UInt64 := 0x400000000

/-- Entry state of a Reopen: curve Frozen at unix time 1,000, clock at 1,600. The curve account is writable,
    owned by `programR` (whose key bytes are zero, as are the curve's owner bytes), 288 bytes, with the magic. -/
def reopenPre : SvmState :=
  { mkState [(arrS, curveR), (curveR + 80, 288), (curveR + 88, CURVE_MAGIC), (curveR + 88 + 136, 1000)]
      [(curveR + 2, 1), (curveR + 88 + 8, PHASE_FROZEN)] with unixTimestamp := 1600 }

/-- `true` exactly for a successful step. -/
def stepOk {α : Type} : SvmStep α → Bool
  | .ok _ _ => true
  | .err _ _ => false

/-- The concrete Reopen run succeeds, evaluated by the kernel. -/
theorem reopen_run_ok : stepOk ((launch% handleReopen) arrS programR reopenPre) = true := by decide +kernel

/-- **Witness for `handleReopen_spec`.** Its premises hold together: the stack and layout hypotheses, and a
    successful run of `handleReopen`. -/
theorem reopen_witness : StackOk reopenPre ∧ InInput (AccountView.dataPtr (reopenPre.readU64 (arrS + 0))) 288 ∧
    ∃ t, (launch% handleReopen) arrS programR reopenPre = .ok () t := by
  refine ⟨by unfold StackOk; decide, by unfold InInput; decide, ?_⟩
  have h := reopen_run_ok
  revert h
  cases (launch% handleReopen) arrS programR reopenPre with
  | ok u t => intro _; exact ⟨t, rfl⟩
  | err c t => intro h; simp [stepOk] at h

/-- Negative control for `handleReopen_spec`: one second earlier its conclusion
    `frozenAt + 600 ≤ unix_timestamp` fails, so the specification rules out a successful run there. -/
theorem reopen_too_early :
    ∀ t, (launch% handleReopen) arrS programR { reopenPre with unixTimestamp := 1599 } ≠ .ok () t := by
  intro t h
  obtain ⟨-, -, hle, -⟩ := StateMachine.handleReopen_spec
    (c := AccountView.dataPtr (({ reopenPre with unixTimestamp := 1599 } : SvmState).readU64 (arrS + 0)))
    (by unfold StackOk; decide) rfl (by unfold InInput; decide +kernel) h
  revert hle
  decide +kernel

/-- The same refusal, evaluated directly by the kernel on the program. -/
theorem reopen_too_early_run :
    stepOk ((launch% handleReopen) arrS programR { reopenPre with unixTimestamp := 1599 }) = false := by
  decide +kernel

/-! #### Dispatcher -/

/-- An input with no accounts and the one data byte 2 (an unassigned opcode). -/
def op2Input : SvmState := mkState [(0x400000000, 0), (0x400000008, 1)] [(0x400000010, 2)]

/-- Witness for `Dispatch.entrypoint_rejects`: its premises hold together on this input. -/
theorem rejects_premises :
    Input.skipAccounts (0x400000000 + 8) (op2Input.readU64 0x400000000) op2Input = .ok (0x400000000 + 8) op2Input ∧
    ¬ Dispatch.AcceptedOp (op2Input.readU8 (0x400000000 + 8 + 8 + 0)) (op2Input.readU64 0x400000000) := by
  refine ⟨?_, ?_⟩
  · have h0 : op2Input.readU64 0x400000000 = 0 := by decide
    rw [h0]; unfold Input.skipAccounts; rfl
  · unfold Dispatch.AcceptedOp; decide

/-- The dispatcher refuses opcode 2 on this input (no handler exists for it). -/
theorem op2_refused : ∀ t, entrypoint 0x400000000 op2Input ≠ .ok () t :=
  Dispatch.entrypoint_rejects rejects_premises.1 rejects_premises.2

end PerpUpCurveFirst.LaunchProofs.Sanity
