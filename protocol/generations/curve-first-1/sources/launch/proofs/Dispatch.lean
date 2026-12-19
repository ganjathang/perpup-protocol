/-
  SPDX-License-Identifier: Apache-2.0
  The dispatcher, level (S): statements about `entrypoint` of Launch.lean (the function the compiled program is
  built from: `build-launch.sh` compiles `PerpUpCurveFirst.Launch.entrypoint`) under lean-svm 3a065765 source
  semantics. Not about the compiled ELF. No layout assumption is needed for the opcode statements.

  The intermediate values below (`after`, the account-array pointer, the state after collecting accounts) are
  determined by the entry state through stated equations; none is chosen freely.
-/
import PerpUpCurveFirst.LaunchProofs.Common

set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000

namespace PerpUpCurveFirst.LaunchProofs.Dispatch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms

instance skipAccounts_pure (c r : Ptr) : PureOp (Input.skipAccounts c r) := ⟨PureM.skipAccounts c r⟩

/-- The opcode byte and account count `entrypoint` dispatches on, for the instruction-data position `after`
    that `Input.skipAccounts` returns from the entry state. -/
def AcceptedOp (op : UInt8) (n : UInt64) : Prop :=
  op = 0 ∨ (op = 1 ∧ (n = 9 ∨ n = 12)) ∨ op = 3 ∨ op = 5 ∨ op = 6 ∨ (op = 7 ∧ (n = 20 ∨ n = 22))

theorem entrypoint_flat {input : Ptr} {s t : SvmState} (run : entrypoint input s = .ok () t) :
    ∃ after, Input.skipAccounts (input + 8) (s.readU64 input) s = .ok after s ∧
      1 ≤ (s.readU64 after).toNat ∧
      let op := s.readU8 (after + 8 + 0)
      let n := s.readU64 input
      let d := after + 8
      let len := s.readU64 after
      let pid := after + 8 + s.readU64 after
      (op = 0 ∧ (launch% runOpen) n (input + 8) d len pid s = .ok () t) ∨
      (op = 1 ∧ n = 9 ∧ (launch% runBuy) n (input + 8) d len pid s = .ok () t) ∨
      (op = 1 ∧ n = 12 ∧ (launch% runBuyWithEvidence) n (input + 8) d len pid s = .ok () t) ∨
      (op = 3 ∧ (launch% runSell) n (input + 8) d len pid s = .ok () t) ∨
      (op = 5 ∧ (launch% runReopen) n (input + 8) d len pid s = .ok () t) ∨
      (op = 6 ∧ (launch% runGraduate) n (input + 8) d len pid s = .ok () t) ∨
      (op = 7 ∧ n = 20 ∧ (launch% runClaim) n (input + 8) d len pid s = .ok () t) ∨
      (op = 7 ∧ n = 22 ∧ (launch% runClaimWithLegs) n (input + 8) d len pid s = .ok () t) := by
  unfold entrypoint at run
  simp only [Input.parseIxOnly, Input.numAccounts, Input.firstAccount, bind_ok_iff, rawLoadU64_ok_iff,
    pure_ok_iff, exists_pure_ok, fail_ok_iff, and_assoc, exists_eq_left, exists_and_left, exists_const,
    ite_ok_iff, rawLoadU8_ok_iff, loadU8, require_ok_iff] at run
  obtain ⟨_, _, ⟨after, hskip, rfl, rfl⟩, hlen, run⟩ := run
  refine ⟨after, hskip, ?_, ?_⟩
  · simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hlen; exact hlen
  · simp only [Bool.and_eq_true, beq_iff_eq] at run
    rcases run with ⟨h, r⟩ | ⟨-, ⟨h, r⟩ | ⟨-, ⟨h, r⟩ | ⟨-, ⟨h, r⟩ | ⟨-, ⟨h, r⟩ | ⟨-, ⟨h, r⟩ | ⟨-, ⟨h, r⟩ |
      ⟨-, ⟨h, r⟩ | ⟨-, hf⟩⟩⟩⟩⟩⟩⟩⟩
    · exact Or.inl ⟨h, r⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2, r⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2, r⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, r⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, r⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, r⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2, r⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h.2, r⟩))))))
    · exact hf.elim

/-- **Opcode set (S).** Every successful run of `entrypoint` dispatched an accepted opcode: 0 Open, 1 Buy with
    9 or 12 accounts, 3 Sell, 5 Reopen, 6 Graduate, 7 Claim with 20 or 22 accounts. The opcode and the account
    count are the bytes `entrypoint` reads in the entry state. -/
theorem entrypoint_accepts_only {input : Ptr} {s t : SvmState} (run : entrypoint input s = .ok () t) :
    ∃ after, Input.skipAccounts (input + 8) (s.readU64 input) s = .ok after s ∧
      AcceptedOp (s.readU8 (after + 8 + 0)) (s.readU64 input) := by
  obtain ⟨after, hskip, -, r⟩ := entrypoint_flat run
  refine ⟨after, hskip, ?_⟩
  unfold AcceptedOp
  rcases r with ⟨h, -⟩ | ⟨h, hn, -⟩ | ⟨h, hn, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hn, -⟩ | ⟨h, hn, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, Or.inl hn⟩)
  · exact Or.inr (Or.inl ⟨h, Or.inr hn⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inl hn⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inr hn⟩))))

/-- **Other alternatives cannot succeed (S).** If the opcode byte and account count (at the position the entry
    state determines) are not one of the accepted alternatives, `entrypoint` does not succeed. This says nothing
    about behaviour inside the accepted handlers, does not assert that accepted alternatives succeed, and says
    nothing about loader-level immutability. -/
theorem entrypoint_rejects {input : Ptr} {s : SvmState} {after : Ptr}
    (hskip : Input.skipAccounts (input + 8) (s.readU64 input) s = .ok after s)
    (hop : ¬ AcceptedOp (s.readU8 (after + 8 + 0)) (s.readU64 input)) :
    ∀ t, entrypoint input s ≠ .ok () t := by
  intro t run
  obtain ⟨after', hskip', hacc⟩ := entrypoint_accepts_only run
  rw [hskip] at hskip'
  cases hskip'
  exact hop hacc

/-- **Sell routing (S).** A successful `entrypoint` run with opcode 3 had exactly 9 accounts and 18 data bytes,
    collected the accounts into a 224-byte stack array at `s.stackSp - 224`, and then ran `handleSell` on that
    array from the state `collect9` produced. With `Sell.handleSell_spec` this composes the Sell specification
    with the dispatcher. -/
theorem entrypoint_sell {input : Ptr} {s t : SvmState} {after : Ptr}
    (hskip : Input.skipAccounts (input + 8) (s.readU64 input) s = .ok after s)
    (hop : s.readU8 (after + 8 + 0) = 3) (run : entrypoint input s = .ok () t) :
    s.readU64 input = 9 ∧ s.readU64 after = 18 ∧
    ∃ s1, (launch% collect9) (input + 8) (s.stackSp - 224) { s with stackSp := s.stackSp - 224 } = .ok () s1 ∧
      (launch% handleSell) (s.stackSp - 224) (after + 8) (after + 8 + s.readU64 after) s1 = .ok () t := by
  obtain ⟨after', hskip', -, r⟩ := entrypoint_flat run
  rw [hskip] at hskip'
  cases hskip'
  have h3 : ∀ k : UInt8, k ≠ 3 → s.readU8 (after + 8 + 0) ≠ k := fun k hk h => hk (h ▸ hop)
  rcases r with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, r⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    try exact absurd h (h3 _ (by decide))
  launch_unfold runSell at r
  launch_flatten at r
  simp only [stackAlloc_ok_iff, Bool.and_eq_true, beq_iff_eq] at r
  obtain ⟨⟨hn, hl⟩, _, _, ⟨rfl, rfl⟩, _, s1, hcol, hrun⟩ := r
  have hA : ((224 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 224 := by decide
  rw [hA] at hcol hrun
  exact ⟨hn, hl, s1, by cases ‹Unit›; exact hcol, hrun⟩

end PerpUpCurveFirst.LaunchProofs.Dispatch
