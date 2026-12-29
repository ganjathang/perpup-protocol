/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `ExecuteLpRequest` for a request to redeem leaves alone, whichever way it ends: at a price or without one, with a
  redemption or with the return of the shares. It is the statement that the other instructions have (`LpPassing.Passes`). A run that
  returns the shares without a price writes the pool, the request, the share escrow and the owner's share account, and no other
  account; and it writes the last two only if it sends the shares (`returned_passes`, with no account `js` for the fee
  settlement).
-/
import PerpUpG0004.LpRequested
import PerpUpG0004.LpStored
import PerpUpG0004.LpPassing

set_option autoImplicit false

namespace PerpUpG0004.LpRedeemPass

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (Usable)
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpFigures (Calm)
open PerpUpG0004.LpRedeemed (askedFor paidTo)
open PerpUpG0004.LpStored (word_kept)
open PerpUpG0004.LpPassing (Passes Shut Receipt)
open PerpUpG0004.CallFrame (Spaced)

/-- An account that an execution of a redemption may name in an order: one of the pool or of Core, or a token account of which the
    program has found that the user of the request owns it. -/
def Paid (s : SvmState) (arr j : UInt64) : Prop :=
  j ∈ [(2 : UInt64), 3, 4, 7, 9, 17, 18] ∨ (j = 15 ∨ j = 16) ∧ ∃ m, Usable s (role s arr j) m (readPubkey s (role s arr 14 + 8))

/-- What such an execution leaves: the request is closed or a receipt, and the run has written the pool, the request and the accounts
    `js` alone. -/
structure Ends (s t : SvmState) (arr : UInt64) (js : List UInt64) : Prop where
  payees : ∀ j ∈ js, Paid s arr j
  request : Shut t (role s arr 13) ∨ Receipt t (role s arr 13)
  passes : Passes s t arr 19 1 [13] js

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} {js : List UInt64}

theorem kept_calm {q : UInt64} (h : LpPassing.Kept q) : Calm q ∧ (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat) := by
  unfold LpPassing.Kept at h
  unfold Calm
  omega

theorem shut_of {x : UInt64} (h : LpRedeemSteps.ClosedRequest t x) : Shut t x := fun y l => h y (l.imp id fun l => ⟨l.1, by omega⟩)

/-- A request whose first bytes stay has the mark still. -/
theorem receipt_of {x : UInt64} (a : Account x) (mark : s.readU64 (x + 88) = requestMagic)
    (h : ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (x + 88 + q) = s.readU8
      (x + 88 + q)) : Receipt t x := by
  have w := word_kept (s := s) (t := t) (o := 0) a (by decide) fun q _ l => by
    have l' : q.toNat < 8 := by simpa using l
    exact h q (by omega) (fun e => by subst e; exact absurd l' (by decide)) (.inl (by omega))
  rw [UInt64.add_zero] at w
  exact w.trans mark

/-- **A run that returns the shares.** `js` are the accounts that a part of the run before the return may have written. The balances of
    all others stay, and those of share escrow and share account too if the shares stay owed. -/
theorem returned_passes {owed : UInt64} {calm : UInt64 → Prop} (i : Input s arr 19) (spaced : Spaced room s arr 19)
    (mark : s.readU64 (role s arr 13 + 88) = requestMagic) (most : ∀ q, Calm q → calm q)
    (few : ∀ j ∈ js, j ∈ [(3 : UInt64), 4, 7, 9]) (r : LpReturned.Returned room s t arr owed calm js) :
    Ends s t arr (if owed = askedFor s arr then js else js ++ [16, 18]) where
  payees := fun j m => by
    have z (m : j ∈ js) : Paid s arr j := .inl (by
      have := few j m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with rfl | rfl | rfl | rfl <;> decide)
    split at m
    · exact z m
    · rename_i sent
      rcases List.mem_append.mp m with m | m
      · exact z m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · exact .inr ⟨.inr rfl, _, r.usable sent⟩
        · exact .inl (by decide)
  request := by
    by_cases z : owed = 0
    · exact .inl (shut_of (r.closed z))
    · exact .inr (receipt_of (i.acc 13 (by decide)) mark (r.receipt z).2.2.2)
  passes := ⟨r.head, fun q k => by
      obtain ⟨c, o⟩ := kept_calm k
      exact r.words q (most q c) (by omega) (by omega),
    fun x l a b c => by
      refine r.spares _ (i.acc x l) (fun j lj => spaced j x lj l) (fun e => a (by unfold nameOf; rw [e]))
        (fun e => b 13 (by simp) (by unfold nameOf; rw [e])) (fun _ j m => c j ?_) fun sent _ j m => c j ?_
      · split
        · exact m
        · exact List.mem_append_left _ m
      · rw [ite_eq_right sent]; exact List.mem_append_right _ m⟩

/-- **A run that redeems.** -/
theorem executed_passes {g : LpExecuted.Plan} (i : Input s arr 19) (spaced : Spaced room s arr 19)
    (mark : s.readU64 (role s arr 13 + 88) = requestMagic) (x : LpExecuted.Executed room s t arr g) :
    Ends s t arr ([2, 3, 4, 7, 9, 18, paidTo g.out.owed g.out.pay] ++ if LpExecuted.backOf s arr g = 0 then [] else [16]) where
  payees := fun j m => by
    rcases List.mem_append.mp m with m | m
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try exact .inl (by decide)
      unfold paidTo
      split
      · exact .inl (by decide)
      · rename_i z; exact .inr ⟨.inl rfl, _, x.usable z⟩
    · split at m
      · exact absurd m List.not_mem_nil
      · rename_i z
        obtain rfl := List.mem_singleton.mp m
        refine .inr ⟨.inr rfl, _, x.usableLeft fun e => z ?_⟩
        unfold LpExecuted.backOf
        rw [e, UInt64.sub_self]
  request := by
    by_cases z : g.out.owed = 0 ∧ g.out.left = 0
    · exact .inl (shut_of (x.closed z))
    · exact .inr (receipt_of (i.acc 13 (by decide)) mark (x.receipt z).2.2.2)
  passes := ⟨x.head, fun q k => by
      obtain ⟨c, o⟩ := kept_calm k
      exact x.words q c o,
    fun y l a b c => by
      refine x.spares _ (i.acc y l) (fun j lj => spaced j y lj l) (fun _ j m => ?_) fun back _ => c 16 ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact a
        · exact c 2 (by simp)
        · exact c 3 (by simp)
        · exact c 4 (by simp)
        · exact c 7 (by simp)
        · exact c 9 (by simp)
        · exact b 13 (by simp)
        · exact c 18 (by simp)
        · exact c _ (by simp)
      · rw [ite_eq_right back]; simp⟩

/-- **`ExecuteLpRequest` for a request to redeem** ends the request at position 13: it is closed or a receipt. The run writes the pool,
    this request and the accounts `js`. -/
theorem redemption_passes (h : LpRequested.Accepted room s t arr program) :
    LpRequestSteps.Checked s arr program ∧ ∃ js, Ends s t arr js := by
  have go := h.run
  have i := h.entry.input
  have spaced := h.entry.spaced
  rw [LpRequestSteps.request_split] at go
  obtain ⟨⟨way, r, clock, priced⟩, e, opened, -⟩ := bind_ok.mp go
  cases priced with
  | false =>
    obtain ⟨c, owed, -, r⟩ := h.unpriced ⟨way, r, clock, e, opened⟩
    exact ⟨c, _, returned_passes i spaced c.request.mark (fun q a => a.1) (fun j m => absurd m List.not_mem_nil) r⟩
  | true =>
    obtain ⟨c, g, _, _, _, _, _, _, -, -, -, -, ⟨-, -, r⟩ | ⟨-, -, -, x⟩⟩ := h.at_price ⟨way, r, clock, e, opened⟩
    · exact ⟨c, _, returned_passes i spaced c.request.mark (fun q a => a) (fun j m => m) r⟩
    · exact ⟨c, _, executed_passes i spaced c.request.mark x⟩
end

end PerpUpG0004.LpRedeemPass
