/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the return of the shares of a request to redeem leaves in the pool, the request, the reserved lot and all other accounts.
  Nothing is assumed about what the Token program writes. The program does not read the balances again after the transfer, so
  nothing is said about them beyond the order.
-/
import PerpUpG0004.LpExecuteSteps

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpReturned

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Same Harmless Plain)

/-- What an accepted return leaves, from `s` to `t`, with `owed` of the shares still owed. The words of the pool are kept at the
    offsets that satisfy `calm`, and `js` are the positions that an earlier part of the run may have written. -/
structure Returned (room : UInt64 → Nat) (s t : SvmState) (arr owed : UInt64) (calm : UInt64 → Prop) (js : List UInt64) :
    Prop where
  /-- The shares stay owed as a whole or not at all, and they are sent only if the owner's share account could take them. -/
  whole : owed = 0 ∨ owed = s.readU64 (role s arr 14 + 88 + Req.amount)
  usable : owed ≠ s.readU64 (role s arr 14 + 88 + Req.amount) → Usable s (role s arr 17) (readPubkey s (role s arr 2 + 8))
    (readPubkey s (role s arr 15 + 8))
  pending : (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat + (s.readU64 (role s arr 14 + 88 + Req.amount)).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat
  owes : (t.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat + owed.toNat
  /-- Every other word of the first 4,104 bytes of the pool that is `calm`, the locked shares and the epoch among them. -/
  words : ∀ q : UInt64, calm q → (q.toNat + 8 ≤ 568 ∨ 576 ≤ q.toNat) → (q.toNat + 8 ≤ 584 ∨ 592 ≤ q.toNat) →
    t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)
  /-- The request is closed if nothing stays owed. Otherwise it is a receipt for the shares, and the rest of it is as it was. -/
  closed : owed = 0 → ClosedRequest t (role s arr 14)
  receipt : owed ≠ 0 → t.readU8 (role s arr 14 + 88 + Req.state) = 3 ∧ t.readU64 (role s arr 14 + 88 + Req.owedQuote) = 0 ∧
    t.readU64 (role s arr 14 + 88 + Req.owedShares) = owed ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (role s arr 14 + 88 + q) = s.readU8
      (role s arr 14 + 88 + q)
  /-- A lot of its own is closed in both cases. -/
  lot : role s arr 20 ≠ role s arr 14 → Closed t (role s arr 20)
  /-- Every account beside the 21 that is not the pool, the request or the lot keeps the bytes `Inside` it. If the instruction
      names it, its key must be none of the listed ones; the two token accounts are among them only if shares are sent. -/
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) x) →
    x ≠ role s arr 1 → x ≠ role s arr 14 → x ≠ role s arr 20 →
    (Roles s arr x → ∀ j ∈ js, readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) →
    (owed ≠ s.readU64 (role s arr 14 + 88 + Req.amount) → Roles s arr x → ∀ j ∈ [(17 : UInt64), 19],
      readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) → Same x s t
  /-- The pool keeps its owner and its length. -/
  head : Heading (role s arr 1) s t
  /-- The program itself makes no account but the request and the lot a lot or an epoch record: if no call does (`Harmless`), an
      account that is none in `s` is none in `t`. -/
  plain : ∀ (U : Pubkey) (x : UInt64), Roles s arr x → x ≠ role s arr 14 → x ≠ role s arr 20 → Harmless U (Roles s arr) s x →
    Plain U s x → Plain U t x

/-! ### The words that the program writes -/

/-- The words of `restoredAs`, one by one. -/
structure Restored (s u : SvmState) (pool request owed shares : UInt64) : Prop where
  far : ∀ y : UInt64, (y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) → (y.toNat < request.toNat + 88 ∨
    request.toNat + 10328 ≤ y.toNat) → u.mem y = s.mem y
  pending : u.readU64 (pool + 88 + Pool.pendingRedeemShares) = s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares
  owes : u.readU64 (pool + 88 + Pool.owedShares) = s.readU64 (pool + 88 + Pool.owedShares) + owed
  words : ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 568 ∨ 576 ≤ q.toNat) → (q.toNat + 8 ≤ 584 ∨ 592 ≤ q.toNat) →
    u.readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q)
  kept : owed = 0 → ∀ q : UInt64, q.toNat ≤ 4096 → u.readU8 (request + 88 + q) = s.readU8 (request + 88 + q)
  receipt : owed ≠ 0 → u.readU8 (request + 88 + Req.state) = 3 ∧ u.readU64 (request + 88 + Req.owedQuote) = 0 ∧
    u.readU64 (request + 88 + Req.owedShares) = owed ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → u.readU8 (request + 88 + q) = s.readU8
      (request + 88 + q)

theorem restored_of (s : SvmState) {pool request owed shares : UInt64} (ap : Account pool) (ar : Account request)
    (d : Aside pool request) (n : request ≠ pool) : Restored s (restoredAs s pool request owed shares) pool request owed shares :=
      by
  have n568 : (Pool.pendingRedeemShares).toNat = 568 := rfl
  have n576 : (Pool.owedQuote).toNat = 576 := rfl
  have n584 : (Pool.owedShares).toNat = 584 := rfl
  have n11 : (Req.state).toNat = 11 := rfl
  have n184 : (Req.owedQuote).toNat = 184 := rfl
  have n192 : (Req.owedShares).toNat = 192 := rfl
  have er := field_at ar (o := Req.state) (by decide)
  unfold restoredAs
  dsimp only
  generalize ec : ((s.writeU64 (pool + 88 + Pool.owedQuote) (s.readU64 (pool + 88 + Pool.owedQuote))).writeU64
    (pool + 88 + Pool.owedShares) (s.readU64 (pool + 88 + Pool.owedShares) + owed)).writeU64
      (pool + 88 + Pool.pendingRedeemShares) (s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares) = c
  have farC (y : UInt64) (h : y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) : c.mem y = s.mem y := by
    subst ec
    rw [write_far _ ap (by decide) h, write_far _ ap (by decide) h, write_far _ ap (by decide) h]
  have pendC : c.readU64 (pool + 88 + Pool.pendingRedeemShares) = s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares := by
    subst ec; exact SvmState.readU64_writeU64_same ..
  have owesC : c.readU64 (pool + 88 + Pool.owedShares) = s.readU64 (pool + 88 + Pool.owedShares) + owed := by
    subst ec
    rw [other_word _ ap (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  have wordC (q : UInt64) (l : q.toNat ≤ 4096) (h2 : q.toNat + 8 ≤ 568 ∨ 576 ≤ q.toNat) (h3 : q.toNat + 8 ≤ 584 ∨
      592 ≤ q.toNat) : c.readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q) := by
    subst ec
    rw [other_word _ ap (by decide) l (by omega), other_word _ ap (by decide) l (by omega)]
    by_cases e : q = Pool.owedQuote
    · subst e; exact SvmState.readU64_writeU64_same ..
    · have : q.toNat ≠ 576 := fun h => e (UInt64.toNat_inj.mp h)
      rw [other_word _ ap (by decide) l (by omega)]
  have reqC (q : UInt64) (l : q.toNat ≤ 4096) : c.readU8 (request + 88 + q) = s.readU8 (request + 88 + q) :=
    LpCollected.byte_at (s := s) (fun y h => farC y (inside_far d n h)) ar l
  clear ec
  generalize eu : (if owed = 0 then c else ((c.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64
    (request + 88 + Req.owedQuote) 0).writeU64 (request + 88 + Req.owedShares) owed) = u
  have farU (y : UInt64) (h : y.toNat < request.toNat + 88 ∨ request.toNat + 10328 ≤ y.toNat) : u.mem y = c.mem y := by
    subst eu
    split
    · rfl
    · rw [write_far _ ar (by decide) h, write_far _ ar (by decide) h]
      exact (wrote8 c).mem y (by omega)
  have poolU : Same pool c u := fun y h => farU y (inside_far (aside_symm d) (Ne.symm n) h)
  have wordU (q : UInt64) (l : q.toNat ≤ 4096) := poolU.word ap (o := q) l
  refine ⟨fun y h1 h2 => (farU y h2).trans (farC y h1), (wordU _ (by decide)).trans pendC, (wordU _ (by decide)).trans owesC,
    fun q l h2 h3 => (wordU q l).trans (wordC q l h2 h3), fun z q l => ?_, fun z => ?_⟩
  · rw [← eu, ite_eq_left z, reqC q l]
  · rw [← eu, ite_eq_right z]
    refine ⟨?_, ?_, SvmState.readU64_writeU64_same .., fun q l h1 h2 => ?_⟩
    · rw [other_byte ar (by decide) (by decide) (by decide), other_byte ar (by decide) (by decide) (by decide)]
      simp [SvmState.writeU8, SvmState.readU8]
    · rw [other_word _ ar (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    · rw [other_byte ar (by decide) l (by omega), other_byte ar (by decide) l (by omega), beside_byte ar (by decide) l h1, reqC q l]

/-! ### From the stages to the books -/

section
variable {room : UInt64 → Nat} {s t d y : SvmState} {arr owed : UInt64}

/-- **What a return leaves.** The key of the owner's share account matters only if shares are sent. -/
theorem returned_of (i : Input s arr 21) (h : Returning s t arr owed d y) (housed : Housed room (Roles s arr) s)
    (wait : s.readU8 (role s arr 14 + 88 + Req.state) = 0)
    (n1 : role s arr 14 ≠ role s arr 1) (n2 : role s arr 20 ≠ role s arr 1)
    (k17 : owed ≠ s.readU64 (role s arr 14 + 88 + Req.amount) → KeyApart s arr 17 [1, 14]) (k19 : KeyApart s arr 19 [1, 14]) :
    Returned room s t arr owed (fun q => q.toNat ≤ 4096) [] := by
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := i.acc j l
  have p1 := a 1 (by decide); have p14 := a 14 (by decide)
  have r := restored_of s (owed := owed) (shares := s.readU64 (role s arr 14 + 88 + Req.amount)) p1 p14
    (i.apart 1 14 (by decide) (by decide)) n1
  have hn := h.noted
  generalize restoredAs s (role s arr 1) (role s arr 14) owed (s.readU64 (role s arr 14 + 88 + Req.amount)) = u at r hn
  have sameD {x : UInt64} (ax : Account x) : Same x u d := fun b mb => hn b (by have := ax.1; have := mb.1; omega)
  -- the header of every account of the instruction
  have hd {z : UInt64} (m : Roles s arr z) (b : UInt64) (l : z.toNat ≤ b.toNat) (g : b.toNat < z.toNat + 88) : d.mem b = s.mem b :=
    by
    have az := housed.accounts z m
    have off (j : UInt64) (l' : j.toNat < 21) : b.toNat < (role s arr j).toNat + 88 ∨ (role s arr j).toNat + 10328 ≤ b.toNat := by
      rcases (housed.beside _ z ⟨j, l', rfl⟩ m).1 with q | q | q
      · rw [q]; omega
      · omega
      · omega
    exact (hn b (by have := az.1; omega)).trans (r.far b (off 1 (by decide)) (off 14 (by decide)))
  have housedD : Housed room (Roles s arr) d := housed.moved h.setting fun z m => by
    have big := (housed.accounts z m).2
    have e80 : (z + 80).toNat = z.toNat + 80 := plus (by simp; omega)
    exact read64_same (by omega) fun b l g => hd m b (by omega) (by omega)
  have names {z : UInt64} (m : Roles s arr z) : readPubkey d (z + 8) = readPubkey s (z + 8) :=
    address_same (housed.accounts z m) fun b g => hd m b (by have := g.1; omega) (by have := g.2; omega)
  have sub {z : UInt64} (m : Handed s arr z) : Roles s arr z := by
    simp only [Handed, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩
  -- the transfer
  have move {z : UInt64} (az : Account z) (bz : ∀ j : UInt64, j.toNat < 21 → Beside room (role s arr j) z)
      (kz : owed ≠ s.readU64 (role s arr 14 + 88 + Req.amount) → Roles s arr z → ∀ j ∈ [(17 : UInt64), 19],
        readPubkey s (z + 8) ≠ readPubkey s (role s arr j + 8)) : Same z d y := by
    by_cases e : owed = s.readU64 (role s arr 14 + 88 + Req.amount)
    · rw [h.still e]; exact Same.refl _ _
    refine h.frames room z (fun x m => housedD.sized x (sub m)) az (fun x m => ?_) fun m x w => ?_
    · obtain ⟨j, l, rfl⟩ := sub m; exact bz j l
    · rcases w with rfl | rfl
      · rw [names (sub m), names ⟨19, by decide, rfl⟩]; exact kz e (sub m) 19 (by simp)
      · rw [names (sub m), names ⟨17, by decide, rfl⟩]; exact kz e (sub m) 17 (by simp)
  have besideOf (j : UInt64) (l : j.toNat < 21) : ∀ k : UInt64, k.toNat < 21 → Beside room (role s arr k) (role s arr j) :=
    fun k l' => housed.beside _ _ ⟨k, l', rfl⟩ ⟨j, l, rfl⟩
  have keyed {j : UInt64} (m : j ∈ [(1 : UInt64), 14]) : owed ≠ s.readU64 (role s arr 14 + 88 + Req.amount) →
      Roles s arr (role s arr j) → ∀ k ∈ [(17 : UInt64), 19], readPubkey s (role s arr j + 8) ≠ readPubkey s (role s arr k + 8) :=
        by
    intro e _ k mk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mk
    rcases mk with rfl | rfl
    · exact (k17 e j m).symm
    · exact (k19 j m).symm
  -- the closing
  have shut {z : UInt64} (b : ∀ j : UInt64, j.toNat < 21 → Beside room (role s arr j) z) (q1 : role s arr 20 ≠ role s arr 14 →
      z ≠ role s arr 20) (q2 : y.readU8 (role s arr 14 + 88 + Req.state) = 0 → z ≠ role s arr 14) : Same z y t :=
    h.closed.same (b 20 (by decide)).1 (b 14 (by decide)).1 (b 15 (by decide)).1 q1 q2
  have pool : Same (role s arr 1) u t := ((sameD p1).trans (move p1 (besideOf 1 (by decide)) (keyed (by simp)))).trans
    (shut (besideOf 1 (by decide)) (fun _ => n2.symm) fun _ => n1.symm)
  have req : Same (role s arr 14) u y := (sameD p14).trans (move p14 (besideOf 14 (by decide)) (keyed (by simp)))
  have word (q : UInt64) (l : q.toNat ≤ 4096) := pool.word p1 (o := q) l
  have waits := UInt64.le_iff_toNat_le.mp h.waits
  refine ⟨h.whole, h.usable, ?_, ?_, fun q l g1 g2 => (word q l).trans (r.words q l g1 g2), fun z => h.closed.request_ ?_,
    fun z => ?_, h.closed.lot, fun x ax bx x1 x14 x20 _ keys => ?_, fun b l g n => (heading_of pool b l g n).trans (r.far b ?_ ?_),
    fun U x m x14 x20 fair p => ?_⟩
  · rw [word _ (by decide), r.pending, UInt64.toNat_sub_of_le _ _ h.waits]; omega
  · rw [word _ (by decide), r.owes, UInt64.toNat_add, Nat.mod_eq_of_lt h.owedFits]
  · rw [LpCollected.byte_at req p14 (by decide), r.kept z _ (by decide)]; exact wait
  · obtain ⟨e1, e2, e3, e4⟩ := r.receipt z
    have back : Same (role s arr 14) u t := req.trans (shut (besideOf 14 (by decide)) Ne.symm fun e => by
      rw [LpCollected.byte_at req p14 (by decide), e1] at e; exact absurd e (by decide))
    exact ⟨(LpCollected.byte_at back p14 (by decide)).trans e1, (back.word p14 (by decide)).trans e2,
      (back.word p14 (by decide)).trans e3, fun q l n m => (LpCollected.byte_at back p14 l).trans (e4 q l n m)⟩
  · have k0 : Same x s u := fun b mb => r.far b (inside_far (bx 1 (by decide)).1 x1 mb) (inside_far (bx 14 (by decide)).1 x14 mb)
    exact ((k0.trans (sameD ax)).trans (move ax bx keys)).trans (shut bx (fun _ => x20) fun _ => x14)
  · omega
  · rcases (besideOf 1 (by decide) 14 (by decide)).1 with q | q | q
    · exact absurd q n1
    · omega
    · omega
  · have ax := housed.accounts x m
    have p0 : Plain U u x := by
      by_cases e : x = role s arr 1
      · subst e
        have w := r.words 0 (by decide) (.inl (by decide)) (.inl (by decide))
        rw [UInt64.add_zero] at w
        have off (b : UInt64) (g : b.toNat < (role s arr 1).toNat + 88) (l : (role s arr 1).toNat ≤ b.toNat) :
            u.mem b = s.mem b := r.far b (.inl g) (by
          rcases (besideOf 1 (by decide) 14 (by decide)).1 with q | q | q
          · exact absurd q n1
          · omega
          · omega)
        have big := p1.2
        have e40 : (role s arr 1 + 40).toNat = (role s arr 1).toNat + 40 := plus (by simp; omega)
        have e80 : (role s arr 1 + 80).toNat = (role s arr 1).toNat + 80 := plus (by simp; omega)
        exact p.words (key_same (by omega) fun b l g => off b (by omega) (by omega))
          (read64_same (by omega) fun b l g => off b (by omega) (by omega)) w
      · exact p.same ax fun b mb => r.far b (inside_far (housed.beside _ x ⟨1, by decide, rfl⟩ m).1 e mb)
          (inside_far (housed.beside _ x ⟨14, by decide, rfl⟩ m).1 x14 mb)
    have names : CallFrame.Names (Roles s arr) s d := fun y my => by
      have ay := housed.accounts y my
      have big := ay.2
      have a1 := (housed.beside _ y ⟨1, by decide, rfl⟩ my).1
      have a14 := (housed.beside _ y ⟨14, by decide, rfl⟩ my).1
      have e8 : (y + 8).toNat = y.toNat + 8 := plus (by simp; omega)
      refine ((sameD ay).key ay (by decide)).trans (key_same (by omega) fun b l g => r.far b ?_ ?_)
      · rcases a1 with q | q | q
        · rw [q]; omega
        · omega
        · omega
      · rcases a14 with q | q | q
        · rw [q]; omega
        · omega
        · omega
    exact ((h.steady _ (fun _ m => sub m) room housedD).2.2.2 U x m (fair.of h.setting names) (p0.same ax (sameD ax))).same ax
      (shut (fun j l => housed.beside _ x ⟨j, l, rfl⟩ m) (fun _ => x20) fun _ => x14)
end

end PerpUpG0004.LpReturned
