/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  One statement for the instructions that pass by the locked shares: `SettleFees`, `ClaimFees`, `CollectLpRequest`,
  `CancelLpRequest`, `RedeemResolved`, `RecoverOrphan`, `RequestDeposit`, `RequestRedeem`, and `ExecuteLpRequest` for a request to
  deposit. An accepted run of any of them leaves the pool's locked shares, epoch and unpaid amount as they were, creates or closes
  at most a request and a lot without shares, and changes besides the pool and these only the accounts that its orders name as
  writable. The history takes all nine as one kind of step.
-/
import PerpUpG0004.LpKeys

set_option autoImplicit false

namespace PerpUpG0004.LpLeaving

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (IsPool tokenProgram)
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Slots Harmless Plain)
open PerpUpG0004.LpPassing (Passes Shut Receipt Purse sentTo sent_among)
open PerpUpG0004.LpAsked (Unused Lotless Zeroes)
open PerpUpG0004.LpKeys (Bound Person)

/-- An account of the Wrapper that is no record and no lot with shares: a request, or a lot that is empty. -/
def Idle (s : SvmState) (x program : UInt64) : Prop := readPubkey s (x + 40) = readPubkey s program ∧
  (s.readU64 (x + 88) = requestMagic ∨
    s.readU64 (x + 80) = lotSize ∧ s.readU64 (x + 88) = lotMagic ∧ s.readU64 (x + 88 + Lot.lock) = 0)

/-- A lot that is reserved for a request: its mark is there, and it holds no share. -/
def Reserved (t : SvmState) (x : UInt64) : Prop := t.readU64 (x + 88) = lotMagic ∧ t.readU64 (x + 88 + Lot.lock) = 0

/-- An accepted run of one of the instructions, with the premises of its theorem. The numbers are the count of its accounts and
    the position of the pool. The lists are the positions of the accounts that it creates, closes or leaves as a receipt, of
    accounts that belong to the pool and to other programs or that pay, and of all others that an order may write. -/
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
  /-- `RequestDeposit`: the user, the deposit escrow and the user's quote account. The run creates the request. -/
  | deposit {data : UInt64} : requestDeposit arr data program s = .ok () t → KeyApart s arr 1 [4] →
      Accepted room s t arr program 11 1 [4] [0, 3] [0, 3, 5]
  /-- `RequestRedeem`: the user, the share escrow and the user's share account. The run creates the request and the lot. If the
      request excludes a lot, the list repeats the request in the place of the lot, as the entry of the program writes it. If not,
      the word of the lot's shares is zero because the System program creates it so (`Zeroes`). -/
  | redeem {data : UInt64} : requestRedeem arr data program s = .ok () t → KeyApart s arr 1 [4, 10] →
      (Lotless s data → role s arr 10 = role s arr 4) →
      (¬ Lotless s data → KeyApart s arr 10 [0, 3, 4, 5] ∧ Zeroes room s arr program 11 9 10) →
      Accepted room s t arr program 11 1 [4, 10] [0, 3] [0, 3, 5]

  /-- `ExecuteLpRequest` for a request to deposit: share mint, market, portfolio, fee escrow, vault, the owner's quote and share
      accounts and the two escrows. The run closes the request or leaves it as a receipt. A request to deposit has no lot, and the
      list repeats the request in the place of the lot, as the entry of the program writes it. -/
  | execute {count : UInt64} : executeLpRequest arr program count s = .ok () t →
      s.readU8 (role s arr 14 + 88 + Req.kind) = 0 → (count ≠ 21 → role s arr 20 = role s arr 14) →
      KeyApart s arr 3 [4, 7, 9] → KeyApart s arr 4 [3, 7, 9] → KeyApart s arr 14 [1, 2, 3, 4, 7, 9, 16, 17, 18, 19] →
      Accepted room s t arr program 21 1 [14] [2, 3, 4, 7, 9, 18, 19] [2, 3, 4, 7, 9, 16, 17, 18, 19]

/-- One of the accounts `bound`, by its key, or an account of the Token program whose authority is the treasury, a signer or the
    user of a request. -/
def Written (s : SvmState) (arr program : UInt64) (n : Nat) (bound : List UInt64) (j : UInt64) : Prop :=
  (∃ k ∈ bound, k.toNat < n ∧ nameOf s arr j = nameOf s arr k) ∨ ∃ o, Person s arr program n o ∧ Purse s (role s arr j) o

/-- What the history needs to know of such a run. -/
structure Leaving (s t : SvmState) (arr program : UInt64) (n : Nat) (p : UInt64) (own bound js : List UInt64) : Prop where
  place : p.toNat < n
  pool : IsPool s (role s arr p) program
  /-- What is closed was a request or an empty lot, and what is created was unused. What is there afterwards is a request or a lot
      without shares. -/
  idle : ∀ j ∈ own, j.toNat < n ∧ (Idle s (role s arr j) program ∨ Unused s (role s arr j)) ∧
    (Shut t (role s arr j) ∨ Receipt t (role s arr j) ∨ Reserved t (role s arr j))
  /-- The key of each of the accounts `bound` is one that the pool records, that of the vault, or that of a signer. -/
  known : ∀ j ∈ bound, Bound s arr p j
  /-- What an order may write is one of the accounts `bound`, by its key, or an account of the Token program whose authority is the
      treasury, a signer or the user of a request. -/
  named : ∀ j ∈ js, j.toNat < n ∧ Written s arr program n bound j
  passes : Passes s t arr n p own js
  /-- A lot that the run creates is none of the accounts that an order may write. -/
  marks : ∀ k ∈ own, t.readU64 (role s arr k + 88) = lotMagic → ∀ j ∈ js, role s arr j ≠ role s arr k

/-- An account that is closed has no first word. -/
theorem shut_first {t : SvmState} {x : UInt64} (a : Account x) (h : Shut t x) : t.readU64 (x + 88) ≠ lotMagic := fun e => by
  have big := a.2
  have e88 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have z : t.readU64 (x + 88) = 0 := (read64_same (s := { t with mem := fun _ => 0 }) (by omega) fun y l r =>
    h y (.inr ⟨by omega, by omega⟩)).trans (by simp [SvmState.readU64, SvmState.readU32])
  rw [z] at e
  exact absurd e (by decide)

/-- Nor is one that is closed or left as a receipt a lot. -/
theorem gone_first {t : SvmState} {x : UInt64} (a : Account x) (h : Shut t x ∨ Receipt t x) : t.readU64 (x + 88) ≠ lotMagic := by
  rcases h with h | h
  · exact shut_first a h
  · rw [show t.readU64 (x + 88) = requestMagic from h]; decide

/-- **The run itself makes none of the accounts that an order may write a lot or an epoch record.** One that is none at the entry is
    none at the exit, if no call makes it one (`Harmless`). -/
theorem Leaving.plain {s t : SvmState} {arr program : UInt64} {n : Nat} {p : UInt64} {own bound js : List UInt64}
    (l : Leaving s t arr program n p own bound js) {U : Pubkey} {j : UInt64} (m : j ∈ js)
    (fair : Harmless U (Slots s arr n) s (role s arr j)) (h : Plain U s (role s arr j)) : Plain U t (role s arr j) :=
  l.passes.plain U j (l.named j m).1 (fun k mk e => l.marks k mk e j m) fair h

/-- The positions `bound` are written themselves. -/
theorem named_bound {s : SvmState} {arr program : UInt64} {n : Nat} {bound : List UInt64} (l : ∀ j ∈ bound, j.toNat < n)
    {j : UInt64} (m : j ∈ bound) : j.toNat < n ∧ Written s arr program n bound j := ⟨l j m, .inl ⟨j, m, l j m, rfl⟩⟩

/-- What a request may write besides: the user, who signs, the escrow, and a token account of the user. -/
theorem asked {s : SvmState} {arr program : UInt64} (g : s.readU8 (role s arr 0 + 1) ≠ 0)
    (d : Purse s (role s arr 5) (nameOf s arr 0)) (j : UInt64) (m : j ∈ [(0 : UInt64), 3, 5]) :
    j.toNat < 11 ∧ Written s arr program 11 [0, 3] j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨by decide, .inl ⟨0, by simp, by decide, rfl⟩⟩
  · exact ⟨by decide, .inl ⟨3, by simp, by decide, rfl⟩⟩
  · exact ⟨by decide, .inr ⟨_, .signs (j := 0) (by decide) g, d⟩⟩

/-- **Each of these instructions writes to the pool, to what it creates or closes and to accounts that its orders name, and to
    nothing else.** A cancellation and the execution of a deposit write only some of the accounts `js`: what they may write is among
    `js'`. Which account is created, closed or left as a receipt is not kept apart here: `LpAsked.deposit_asked`,
    `LpAsked.redeem_asked`, `LpPassing.collect_pass`, `LpCancelled.cancel_pass` and `LpDeposited.deposit_passes` say it for each. -/
theorem accepted_leaves {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} {n : Nat} {p : UInt64}
    {own bound js : List UInt64} (h : Accepted room s t arr program n p own bound js) (i : Input s arr n) (mine : Near s program)
    (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr n) (lens : Lengths room s arr n) (kp : KeyApart s arr p js) :
    ∃ js', (∀ j ∈ js', j ∈ js) ∧ Leaving s t arr program n p own bound js' := by
  have small {n : Nat} {js : List UInt64} (h : js.all (fun j => decide (j.toNat < n)) = true) := LpTerminal.small h
  have none {Q : UInt64 → Prop} : ∀ j ∈ ([] : List UInt64), Q j := fun _ m => absurd m List.not_mem_nil
  have one {j : UInt64} {js : List UInt64} (l : j.toNat < n) (h : Shut t (role s arr j) ∨ Receipt t (role s arr j)) :
      ∀ k ∈ [j], t.readU64 (role s arr k + 88) = lotMagic → ∀ i ∈ js, role s arr i ≠ role s arr k := fun k m e => by
    obtain rfl := List.mem_singleton.mp m
    exact absurd e (gone_first (i.acc k l) h)
  have less : 4096 ≤ s.stackSp.toNat := by omega
  cases h with
  | fees run km kf =>
    obtain ⟨a, b⟩ := LpPassing.fees_pass i mine less run spaced lens kp km kf
    exact ⟨_, fun _ m => m, by decide, a, none, LpKeys.fees_bound i less run, fun j m => named_bound (small rfl) m, b, none⟩
  | claim run =>
    obtain ⟨a, d, b⟩ := LpPassing.claim_pass i mine less run spaced lens kp
    refine ⟨_, fun _ m => m, by decide, a, none, LpKeys.claim_bound i less run, fun j m => ?_, b, none⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact named_bound (small rfl) (.head _)
    · exact ⟨by decide, .inr ⟨_, .inl rfl, d⟩⟩
  | collect run =>
    obtain ⟨a, r, c, d, b⟩ := LpPassing.collect_pass i mine less run spaced lens kp
    obtain ⟨g, known⟩ := LpKeys.collect_bound i less run
    refine ⟨_, fun _ m => m, by decide, a, fun j m => ?_, known, fun j m => ?_, b,
      one (by decide) (.inl fun y l => c y (l.imp id fun l => ⟨l.1, by omega⟩))⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨by decide, .inl ⟨r.owner, .inl r.mark⟩, .inl fun y l => c y (l.imp id fun l => ⟨l.1, by omega⟩)⟩
    · exact (d j m).elim (fun m => named_bound (small rfl) m) fun e =>
        ⟨sent_among m, .inr ⟨_, .signs (j := 0) (by decide) g, e⟩⟩
  | cancel run alone kr =>
    obtain ⟨a, r, c, l, js, d, b⟩ := LpCancelled.cancel_pass i mine less run spaced lens alone kp kr
    have request : Idle s (role s arr 5) program := ⟨r.owner, .inl r.mark⟩
    obtain ⟨user, known⟩ := LpKeys.cancel_bound i less run
    refine ⟨js, fun j m => ?_, by decide, a, fun j m => ?_, known, fun j m => ?_, b, fun k m e => ?_⟩
    · rcases d j m with rfl | ⟨rfl, -⟩ <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨by decide, .inl request, c.imp id .inl⟩
      · rcases l with e | ⟨q, z⟩
        · rw [e]; exact ⟨by decide, .inl request, c.imp id .inl⟩
        · exact ⟨by decide, .inl ⟨q.owner, .inr ⟨q.size, q.mark, q.empty⟩⟩, .inl z⟩
    · rcases d j m with rfl | ⟨rfl, e⟩
      · exact named_bound (small rfl) (.head _)
      · exact ⟨by decide, .inr ⟨_, .inr ⟨5, by decide, .inr ⟨r.owner, r.mark, user⟩⟩, e⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact absurd e (gone_first (i.acc 5 (by decide)) c)
      · refine absurd e ?_
        rcases l with q | ⟨-, z⟩
        · rw [q]; exact gone_first (i.acc 5 (by decide)) c
        · exact shut_first (i.acc 11 (by decide)) z
  | terminal run km kf =>
    obtain ⟨a, d, e, b⟩ := LpTerminal.terminal_pass i stack run spaced lens kp km kf
    have five {j : UInt64} (m : j ∈ [(2 : UInt64), 3, 4, 7, 9]) :=
      named_bound (s := s) (arr := arr) (program := program) (n := 16) (small rfl) m
    obtain ⟨g, known⟩ := LpKeys.terminal_bound i less run
    have holder : Person s arr program 16 (nameOf s arr 0) := .signs (j := 0) (by decide) g
    refine ⟨_, fun _ m => m, by decide, a, none, known, fun j m => ?_, b, none⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact five (by simp)
    · exact five (by simp)
    · exact five (by simp)
    · exact five (by simp)
    · exact five (by simp)
    · exact ⟨by decide, .inr ⟨_, holder, d⟩⟩
    · refine ⟨by decide, e.symm.imp (fun ⟨k, m, q⟩ => ?_) fun q => ⟨_, holder, q⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      refine ⟨k, ?_, ?_, q⟩ <;> rcases m with rfl | rfl | rfl | rfl <;> simp
  | orphan run km kf =>
    obtain ⟨a, b⟩ := LpTerminal.orphan_pass i mine stack run spaced lens kp km kf
    exact ⟨_, fun _ m => m, by decide, a, none, LpKeys.orphan_bound i less run, fun j m => named_bound (small rfl) m, b, none⟩
  | deposit run kq =>
    obtain ⟨a, d, free, mark, -, b⟩ := LpAsked.deposit_asked i mine less run spaced lens kp kq
    obtain ⟨g, known⟩ := LpKeys.deposit_bound i less run
    refine ⟨_, fun _ m => m, by decide, a, fun j m => ?_, known, asked g d, b, one (by decide) (.inr mark)⟩
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by decide, .inr free, .inr (.inl mark)⟩
  | @redeem data run kq alone lot =>
    obtain ⟨a, d, free, mark, -, made, b⟩ := LpAsked.redeem_asked i mine less run spaced lens kp kq alone lot
    obtain ⟨g, known⟩ := LpKeys.redeem_bound i less run
    refine ⟨_, fun _ m => m, by decide, a, fun j m => ?_, known, asked g d, b, fun k m e j mj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨by decide, .inr free, .inr (.inl mark)⟩
      · rcases made with e | ⟨q, z⟩
        · rw [e]; exact ⟨by decide, .inr free, .inr (.inl mark)⟩
        · exact ⟨by decide, .inr q, .inr (.inr z)⟩
    · have request : t.readU64 (role s arr 4 + 88) ≠ lotMagic := gone_first (i.acc 4 (by decide)) (.inr mark)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m mj
      rcases m with rfl | rfl
      · exact absurd e request
      · by_cases no : Lotless s data
        · rw [alone no] at e; exact absurd e request
        · refine fun z => (lot no).1 j ?_ (congrArg (fun a => readPubkey s (a + 8)) z).symm
          rcases mj with rfl | rfl | rfl <;> simp
  | execute run kind alone km kf kr =>
    obtain ⟨a, r, c, b⟩ := LpDeposited.deposit_passes i mine stack run kind spaced lens alone kp km kf kr
    obtain ⟨owner, known⟩ := LpKeys.execute_bound i less mine run
    refine ⟨LpDeposited.written s arr, fun j m => LpDeposited.written_among m, by decide, a, fun j m => ?_, known,
      fun j m => ?_, b, one (by decide) c⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨by decide, .inl ⟨r.owner, .inl r.mark⟩, c.imp id .inl⟩
    · rcases LpDeposited.written_of m with m | ⟨q, e | ⟨k, m, e⟩⟩
      · exact named_bound (small rfl) m
      · exact ⟨by rcases q with rfl | rfl <;> decide, .inr ⟨_, owner, e⟩⟩
      · refine ⟨by rcases q with rfl | rfl <;> decide, .inl ⟨k, ?_, ?_, e⟩⟩ <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl | rfl | rfl <;> simp

end PerpUpG0004.LpLeaving
