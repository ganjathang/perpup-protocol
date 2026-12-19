/-
  SPDX-License-Identifier: Apache-2.0
  The two expensive non-vacuity witnesses of the fee-splitter source-semantics theorems: kernel evaluations
  (`decide +kernel`, no `native_decide`) of the real `FeeSplitter.crank` and `FeeSplitter.payOut` on the concrete
  transaction of FeeSplitterSanity.lean. No build compiles this module by default: only `build.sh --run-witness`.
  Its cost is unknown (a run was stopped after 36 CPU minutes and about 10 GB on 17 December), so these witnesses
  are NOT machine-checked in any receipt; proof coverage lists the file as excluded with that reason. The module
  ends with the audit that requires these witnesses.
-/
import PerpUpCurveFirst.FeeSplitterAudit

namespace PerpUpCurveFirst.FeeSplitterSanity

open LeanSVM LeanSVM.Verify Percolator
open PerpUpCurveFirst.FeeSplitter

set_option maxHeartbeats 0 in
/-- Kernel evaluation of the real `crank` on the concrete transaction (minutes; no heartbeat limit). -/
theorem crank_runs : checkRun (FeeSplitter.crank ACC_MEM_LO start) = true := by decide +kernel

/-- The premise of S2 holds: `crank` on the concrete transaction succeeds (`crank_runs`, a kernel evaluation). -/
theorem witness_crank_clears_reward : ∃ t, FeeSplitter.crank ACC_MEM_LO start = .ok () t ∧ runFacts t = true :=
  exists_of_checkRun crank_runs

set_option maxHeartbeats 0 in
theorem payOut_runs : checkRun payOutRun = true := by decide +kernel

/-- The premise of S1 holds: `payOut` on the concrete accounts succeeds. -/
theorem witness_payOut_spec : ∃ t,
    payOut (ptr 0) (ptr 1) (ptr 2) (ptr 3) (ptr 4) (ptr 5) (ptr 6) (ptr 7) (ptr 8) (ptr 9) (ptr 10) fee bump start =
      .ok () t ∧ runFacts t = true :=
  exists_of_checkRun payOut_runs

#audit_fee_splitter_full

end PerpUpCurveFirst.FeeSplitterSanity
