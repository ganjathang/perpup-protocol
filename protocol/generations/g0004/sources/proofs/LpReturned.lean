/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the return of the shares of a request to redeem leaves in the pool, the request and all other accounts.
  Nothing is assumed about what the Token program writes. The program does not read the balances again after the transfer, so
  nothing is said about them beyond the order.
-/
import PerpUpG0004.LpExecuteSteps

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpReturned

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpAccounts (role)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Same)

/-- What an accepted return leaves, from `s` to `t`, with `owed` of the shares still owed. The words of the pool are kept at the
    offsets that satisfy `calm`, and `js` are the positions that an earlier part of the run may have written. -/
structure Returned (room : UInt64 → Nat) (s t : SvmState) (arr owed : UInt64) (calm : UInt64 → Prop) (js : List UInt64) :
    Prop where
  /-- The shares stay owed as a whole or not at all, and they are sent only if the owner's share account could take them. -/
  whole : owed = 0 ∨ owed = askedFor s arr
  usable : owed ≠ askedFor s arr → Usable s (role s arr 17) (readPubkey s (role s arr 2 + 8))
    (readPubkey s (role s arr 15 + 8))
  pending : (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat + (askedFor s arr).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat
  owes : (t.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat + owed.toNat
  /-- Every other word of the first 4,104 bytes of the pool that is `calm`. -/
  words : ∀ q : UInt64, calm q → (q.toNat + 8 ≤ 568 ∨ 576 ≤ q.toNat) → (q.toNat + 8 ≤ 584 ∨ 592 ≤ q.toNat) →
    t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)
  /-- The request is closed if nothing stays owed. Otherwise it is a receipt for the shares, and the rest of it is as it was. -/
  closed : owed = 0 → ClosedRequest t (role s arr 14)
  receipt : owed ≠ 0 → t.readU8 (role s arr 14 + 88 + Req.state) = 3 ∧ t.readU64 (role s arr 14 + 88 + Req.owedQuote) = 0 ∧
    t.readU64 (role s arr 14 + 88 + Req.owedShares) = owed ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (role s arr 14 + 88 + q) = s.readU8
      (role s arr 14 + 88 + q)
  /-- Every account beside the 20 that is not the pool or the request keeps the bytes `Inside` it. If the instruction
      names it, its key must be none of the listed ones; the two token accounts are among them only if shares are sent. -/
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 20 → Beside room (role s arr i) x) →
    x ≠ role s arr 1 → x ≠ role s arr 14 →
    (Roles s arr x → ∀ j ∈ js, readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) →
    (owed ≠ askedFor s arr → Roles s arr x → ∀ j ∈ [(17 : UInt64), 19],
      readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) → Same x s t
  /-- The pool keeps its owner and its length. -/
  head : Heading (role s arr 1) s t

section
variable {room : UInt64 → Nat} {s t d y : SvmState} {arr owed : UInt64}

/-- **What a return leaves.** The key of the owner's share account matters only if shares are sent. -/
theorem returned_of (h : Returning s t arr owed d y) (housed : Housed room (Roles s arr) s)
    (wait : s.readU8 (role s arr 14 + 88 + Req.state) = 0) (n1 : role s arr 14 ≠ role s arr 1)
    (k17 : owed ≠ askedFor s arr → KeyApart s arr 17 [1, 14]) (k19 : KeyApart s arr 19 [1, 14]) :
    Returned room s t arr owed (fun q => q.toNat ≤ 4096) [] := by
  have mine (j : UInt64) (l : j.toNat < 20) : Roles s arr (role s arr j) := ⟨j, l, rfl⟩
  have a (j : UInt64) (l : j.toNat < 20) : Account (role s arr j) := housed.accounts _ (mine j l)
  have p1 := a 1 (by decide); have p14 := a 14 (by decide)
  have r := h.noted
  obtain ⟨housedD, names⟩ := noted_housed r housed
  have go : askedFor s arr - owed ≠ 0 → owed ≠ askedFor s arr := fun n e => n (by rw [e, UInt64.sub_self])
  -- the transfer
  have l3 := h.handed.lets room (Roles s arr) housedD (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨mine 19 (by decide), mine 2 (by decide), mine 17 (by decide), mine 1 (by decide)⟩)
  have move {z : UInt64} (az : Account z) (bz : ∀ j : UInt64, j.toNat < 20 → Beside room (role s arr j) z)
      (kz : owed ≠ askedFor s arr → Roles s arr z → ∀ j ∈ [(17 : UInt64), 19],
        readPubkey s (z + 8) ≠ readPubkey s (role s arr j + 8)) : Same z d y :=
    l3.spares z az (by rintro _ ⟨i, l, rfl⟩; exact bz i l) fun m => by
      rintro _ ⟨some', rfl | rfl⟩
      · rw [names z m, names _ (mine 19 (by decide))]; exact kz (go some') m 19 (by simp)
      · rw [names z m, names _ (mine 17 (by decide))]; exact kz (go some') m 17 (by simp)
  have besideOf (j : UInt64) (l : j.toNat < 20) : ∀ k : UInt64, k.toNat < 20 → Beside room (role s arr k) (role s arr j) :=
    fun k l' => housed.beside _ _ (mine k l') (mine j l)
  have keyed {j : UInt64} (m : j ∈ [(1 : UInt64), 14]) : owed ≠ askedFor s arr →
      Roles s arr (role s arr j) → ∀ k ∈ [(17 : UInt64), 19], readPubkey s (role s arr j + 8) ≠ readPubkey s (role s arr k + 8) :=
        by
    intro e _ k mk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mk
    rcases mk with rfl | rfl
    · exact (k17 e j m).symm
    · exact (k19 j m).symm
  -- the closing
  have shut {z : UInt64} (b : ∀ j : UInt64, j.toNat < 20 → Beside room (role s arr j) z)
      (q2 : y.readU8 (role s arr 14 + 88 + Req.state) = 0 → z ≠ role s arr 14) : Same z y t :=
    h.closed.same (b 14 (by decide)).1 (b 15 (by decide)).1 q2
  have pool : Same (role s arr 1) d t := (move p1 (besideOf 1 (by decide)) (keyed (by simp))).trans
    (shut (besideOf 1 (by decide)) fun _ => n1.symm)
  have req : Same (role s arr 14) d y := move p14 (besideOf 14 (by decide)) (keyed (by simp))
  have word (q : UInt64) (l : q.toNat ≤ 4096) := pool.word p1 (o := q) l
  have waits := UInt64.le_iff_toNat_le.mp h.waits
  refine ⟨h.whole, h.usable, ?_, ?_, fun q l g1 g2 => ?_, fun z => h.closed.request_ ?_,
    fun z => ?_, fun x ax bx x1 x14 _ keys => ?_, fun b l g n => (heading_of pool b l g n).trans
      (noted_header r (fun j l' => (besideOf 1 (by decide) j l').1) b l g)⟩
  · rw [word _ (by decide), r.pending, UInt64.toNat_sub_of_le _ _ h.waits]; omega
  · rw [word _ (by decide), r.owesShares, UInt64.toNat_add, Nat.mod_eq_of_lt h.owedFits]
  · by_cases e : q = Pool.owedQuote
    · subst e
      rw [word _ (by decide), r.owesQuote, UInt64.add_zero]
    · have n576 : (Pool.owedQuote).toNat = 576 := rfl
      have : q.toNat ≠ 576 := fun h => e (UInt64.toNat_inj.mp h)
      exact (word q l).trans (r.words q l (by omega))
  · rw [LpAccounts.byte_at req p14 (by decide), r.kept ⟨rfl, z⟩ _ (by decide)]; exact wait
  · obtain ⟨e1, e2, e3, e4⟩ := r.receipt fun n => z n.2
    have back : Same (role s arr 14) d t := req.trans (shut (besideOf 14 (by decide)) fun e => by
      rw [LpAccounts.byte_at req p14 (by decide), e1] at e; exact absurd e (by decide))
    exact ⟨(LpAccounts.byte_at back p14 (by decide)).trans e1, (back.word p14 (by decide)).trans e2,
      (back.word p14 (by decide)).trans e3, fun q l n m => (LpAccounts.byte_at back p14 l).trans (e4 q l n m)⟩
  · exact ((noted_same r (fun j l => (bx j l).1) x1 x14).trans (move ax bx keys)).trans (shut bx fun _ => x14)
end

end PerpUpG0004.LpReturned
