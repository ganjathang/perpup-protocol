/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `finalize` has checked, for the whole instruction from the loader's state.
-/
import PerpUpG0004.LoaderCurveJoined
import PerpUpG0004.FinalizeChecked

set_option autoImplicit false

namespace PerpUpG0004.Loader.Curve

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve
open PerpUpG0004.HandoverMoney (nth)

variable {x : Instr}

/-- **An accepted `FinalizeHandoverV1`, from the loader's state.** The run was the one of `finalize`, account `i` of its list has
    the key that the instruction gives at position `i`, and before it called another program it has found what `Final` says: the
    share mint of the curve counts the recorded supply, the pool that the curve names is its only mint authority, nobody can
    freeze its accounts, and escrow and vault hold what the handover recorded. -/
theorem finalize_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 31) : ∃ s arr count, finalize arr x.dataAt x.programAt count s = .ok () t ∧
      (∀ i : UInt64, i.toNat < 17 → readPubkey s (nth s arr i + 8) = x.key i.toNat) ∧ FinalizeChecked.Final s arr := by
  cases accepted_ready b h with
  | @finalizing s arr count _ run tail p =>
    have least := tail.least
    exact ⟨s, arr, count, run, fun i l => (tail.handed.shows b i (by omega)).key,
      FinalizeChecked.finalize_checked p.input (by omega) (by have := p.room; omega) run⟩
  | opening o | buying o | selling o | reopening o | sweeping o | resetting o | handing o => exact (o.other op (by decide)).elim

end PerpUpG0004.Loader.Curve
