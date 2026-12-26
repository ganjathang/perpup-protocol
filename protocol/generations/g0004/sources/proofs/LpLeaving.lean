/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  One statement for the instructions that pass by the locked shares: `SettleFees`, `ClaimFees`, `CollectLpRequest`,
  `CancelLpRequest`, `RedeemResolved` and `RecoverOrphan`. An accepted run of any of them leaves the pool's locked shares, epoch
  and unpaid amount as they were, closes at most a request and a lot without shares, and changes besides the pool and these only
  the accounts that its orders name as writable. The history takes all six as one kind of step.
-/
import PerpUpG0004.LpTerminal

set_option autoImplicit false

namespace PerpUpG0004.LpLeaving

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (IsPool tokenProgram)
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths)
open PerpUpG0004.LpPassing (Passes Shut Receipt sentTo sent_among)

/-- An account of the Wrapper that is no record and no lot with shares: a request, or a lot that is empty. -/
def Idle (s : SvmState) (x program : UInt64) : Prop := readPubkey s (x + 40) = readPubkey s program ∧
  (s.readU64 (x + 88) = requestMagic ∨
    s.readU64 (x + 80) = lotSize ∧ s.readU64 (x + 88) = lotMagic ∧ s.readU64 (x + 88 + Lot.lock) = 0)

/-- An accepted run of one of the instructions, with the premises of its theorem. The numbers are the count of its accounts and
    the position of the pool. The lists are the positions of the accounts that it closes or leaves as a receipt, of accounts that
    belong to the pool and to other programs, and of all those that an order may write. -/
inductive Accepted (room : UInt64 → Nat) (s t : SvmState) (arr program : UInt64) :
    Nat → UInt64 → List UInt64 → List UInt64 → List UInt64 → Prop where
  /-- `SettleFees`: market, portfolio, fee escrow and vault may be written. -/
  | fees : settleFeesAlone arr program s = .ok () t → KeyApart s arr 1 [2, 4, 6] → KeyApart s arr 2 [1, 4, 6] →
      Accepted room s t arr program 10 0 [] [1, 2, 4, 6] [1, 2, 4, 6]
  /-- `ClaimFees`: fee escrow and quote account of the treasury. -/
  | claim : claimFees arr program s = .ok () t → Accepted room s t arr program 5 0 [] [1] [1, 3]
  /-- `CollectLpRequest`: for each part that is owed, an escrow and the user's account. -/
  | collect : collectRequest arr program s = .ok () t → Accepted room s t arr program 10 1 [2] [3, 4] (sentTo s arr)
  /-- `CancelLpRequest`: the escrow of what the request holds and the user's account. The run closes the request or leaves it as a
      receipt, and closes the reserved lot. Without a lot `count` is not twelve and the list repeats the request in the place
      of the lot, as the entry of the program writes it. -/
  | cancel {count : UInt64} : cancelLpRequest arr program count s = .ok () t →
      (count ≠ 12 → role s arr 11 = role s arr 5) → KeyApart s arr 5 [7, 8] →
      Accepted room s t arr program 12 1 [5, 11] [7] [7, 8]
  /-- `RedeemResolved`: share mint, market, portfolio, fee escrow, vault, the holder's shares and the destination. -/
  | terminal {data : UInt64} : redeemResolved arr data program s = .ok () t → KeyApart s arr 3 [4, 7, 9] →
      KeyApart s arr 4 [3, 7, 9] → Accepted room s t arr program 16 1 [] [2, 3, 4, 7, 9] [2, 3, 4, 7, 9, 14, 15]
  /-- `RecoverOrphan`: market, portfolio, fee escrow and vault. -/
  | orphan : recoverOrphan arr program s = .ok () t → KeyApart s arr 2 [3, 6, 8] → KeyApart s arr 3 [2, 6, 8] →
      Accepted room s t arr program 13 0 [] [2, 3, 6, 8] [2, 3, 6, 8]

/-- What the history needs to know of such a run. -/
structure Leaving (s t : SvmState) (arr program : UInt64) (n : Nat) (p : UInt64) (own bound js : List UInt64) : Prop where
  place : p.toNat < n
  pool : IsPool s (role s arr p) program
  idle : ∀ j ∈ own, j.toNat < n ∧ Idle s (role s arr j) program ∧ (Shut t (role s arr j) ∨ Receipt t (role s arr j))
  /-- What an order may write is one of the accounts `bound`, by its key, or an account of the Token program. -/
  named : ∀ j ∈ js, j.toNat < n ∧
    ((∃ k ∈ bound, k.toNat < n ∧ nameOf s arr j = nameOf s arr k) ∨ readPubkey s (role s arr j + 40) = tokenProgram)
  passes : Passes s t arr n p own js

/-- The positions `bound` are written themselves. -/
theorem named_bound {s : SvmState} {arr : UInt64} {n : Nat} {bound : List UInt64} (l : ∀ j ∈ bound, j.toNat < n) {j : UInt64}
    (m : j ∈ bound) : j.toNat < n ∧ ((∃ k ∈ bound, k.toNat < n ∧ nameOf s arr j = nameOf s arr k) ∨
      readPubkey s (role s arr j + 40) = tokenProgram) := ⟨l j m, .inl ⟨j, m, l j m, rfl⟩⟩

/-- **Each of these instructions writes to the pool, to what it closes and to accounts that its orders name, and to nothing
    else.** Which of the accounts `js` a cancellation writes depends on the run: `js'` are those. -/
theorem accepted_leaves {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} {n : Nat} {p : UInt64}
    {own bound js : List UInt64} (h : Accepted room s t arr program n p own bound js) (i : Input s arr n) (mine : Near s program)
    (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr n) (lens : Lengths room s arr n) (kp : KeyApart s arr p js) :
    ∃ js', (∀ j ∈ js', j ∈ js) ∧ Leaving s t arr program n p own bound js' := by
  have small {n : Nat} {js : List UInt64} (h : js.all (fun j => decide (j.toNat < n)) = true) := LpTerminal.small h
  have none {Q : UInt64 → Prop} : ∀ j ∈ ([] : List UInt64), Q j := fun _ m => absurd m List.not_mem_nil
  have less : 4096 ≤ s.stackSp.toNat := by omega
  cases h with
  | fees run km kf =>
    obtain ⟨a, b⟩ := LpPassing.fees_pass i mine less run spaced lens kp km kf
    exact ⟨_, fun _ m => m, by decide, a, none, fun j m => named_bound (small rfl) m, b⟩
  | claim run =>
    obtain ⟨a, d, b⟩ := LpPassing.claim_pass i mine less run spaced lens kp
    refine ⟨_, fun _ m => m, by decide, a, none, fun j m => ?_, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact named_bound (small rfl) (.head _)
    · exact ⟨by decide, .inr d⟩
  | collect run =>
    obtain ⟨a, r, c, d, b⟩ := LpPassing.collect_pass i mine less run spaced lens kp
    refine ⟨_, fun _ m => m, by decide, a, fun j m => ?_, fun j m => ?_, b⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨by decide, ⟨r.owner, .inl r.mark⟩, .inl fun y l => c y (l.imp id fun l => ⟨l.1, by omega⟩)⟩
    · exact (d j m).elim (fun m => named_bound (small rfl) m) fun e => ⟨sent_among m, .inr e⟩
  | cancel run alone kr =>
    obtain ⟨a, r, c, l, js, d, b⟩ := LpCancelled.cancel_pass i mine less run spaced lens alone kp kr
    have request : Idle s (role s arr 5) program := ⟨r.owner, .inl r.mark⟩
    refine ⟨js, fun j m => ?_, by decide, a, fun j m => ?_, fun j m => ?_, b⟩
    · rcases d j m with rfl | ⟨rfl, -⟩ <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨by decide, request, c⟩
      · rcases l with e | ⟨q, z⟩
        · rw [e]; exact ⟨by decide, request, c⟩
        · exact ⟨by decide, ⟨q.owner, .inr ⟨q.size, q.mark, q.empty⟩⟩, .inl z⟩
    · rcases d j m with rfl | ⟨rfl, e⟩
      · exact named_bound (small rfl) (.head _)
      · exact ⟨by decide, .inr e⟩
  | terminal run km kf =>
    obtain ⟨a, d, e, b⟩ := LpTerminal.terminal_pass i stack run spaced lens kp km kf
    have five {j : UInt64} (m : j ∈ [(2 : UInt64), 3, 4, 7, 9]) := named_bound (s := s) (arr := arr) (n := 16) (small rfl) m
    refine ⟨_, fun _ m => m, by decide, a, none, fun j m => ?_, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact five (by simp)
    · exact five (by simp)
    · exact five (by simp)
    · exact five (by simp)
    · exact five (by simp)
    · exact ⟨by decide, .inr d⟩
    · refine ⟨by decide, e.symm.imp (fun ⟨k, m, q⟩ => ?_) id⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      refine ⟨k, ?_, ?_, q⟩ <;> rcases m with rfl | rfl | rfl | rfl <;> simp
  | orphan run km kf =>
    obtain ⟨a, b⟩ := LpTerminal.orphan_pass i mine stack run spaced lens kp km kf
    exact ⟨_, fun _ m => m, by decide, a, none, fun j m => named_bound (small rfl) m, b⟩

end PerpUpG0004.LpLeaving
