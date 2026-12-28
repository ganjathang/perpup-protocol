/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The three steps of a history that move the ledger of LpLedger.lean: the settlement, the collection and the execution of a
  redemption. After each of them the stored accounts follow the ledger's next state.
-/
import PerpUpG0004.LpHistorySteps

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram Closed Usable)
open PerpUpG0004.LpCollected (role unpaid Covered)
open PerpUpG0004.LpLedger (Ledger Inv Move)
open PerpUpG0004.LpBank
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Same Beside Slots Harmless Plain)
open PerpUpG0004.LpRedeemed (Heading heading_of)
open PerpUpG0004.LpFeesSettled (write_far field_at)

/-! ### Each step moves the ledger -/

section
variable {W P E : Pubkey} {B C : Bank} {L : Ledger} {room : UInt64 → Nat} {s t : SvmState} {arr data program count : UInt64}

/-- The unpaid amount at the entry is covered by the balance of the release escrow, in the terms of the instructions. -/
theorem covered_at (f : Follows W P E B L) {x y : UInt64} (p : image s x = B P) (e : image s y = B E) : Covered s x y := by
  have a := f.pool; have b := f.till; have c := f.covered
  rw [← p] at a
  rw [← e] at b c
  rw [till_amount b, ← f.unpaid, ← p, pool_word a (by decide)] at c
  exact c

/-- What a settlement leaves alone, for any pool: the header and the recorded keys of the pool, and every account of the
    instruction that has none of the listed keys. -/
theorem settling_passes (h : Settling W P B C room s t arr data program) : Heading (role s arr 1) s t ∧
    (∀ o : UInt64, o.toNat + 8 ≤ 432 → t.readU64 (role s arr 1 + 88 + o) = s.readU64 (role s arr 1 + 88 + o)) ∧
    ∀ i : UInt64, i.toNat < 17 → (∀ j ∈ [(1 : UInt64), 15], nameOf s arr i ≠ nameOf s arr j) →
      (∀ j ∈ [(0 : UInt64), 3, 4, 7, 9, 14], nameOf s arr i ≠ nameOf s arr j) →
      image t (role s arr i) = image s (role s arr i) := by
  have ac (j : UInt64) (l : j.toNat < 17) : Account (role s arr j) := h.run.input.acc j l
  have p1 := ac 1 (by decide)
  have lay := h.run.layout
  obtain ⟨-, -, -, -, words⟩ := LpCohortSettled.settling_books h.run
  obtain ⟨g, -, -, -, k⟩ := h.run.outcome
  have hp := k.spares _ p1 (fun j l => lay.spaced j 1 l (by decide)) fun _ => lay.pool
  refine ⟨Heading.trans (fun b l r _ => ?_) (heading_of hp), fun o l => ?_, fun j lj a b => ?_⟩
  · unfold LpCohortSettled.settledAs
    rw [write_far _ p1 (by decide) (.inl (by omega)), write_far _ p1 (by decide) (.inl (by omega)),
      write_far _ p1 (by decide) (.inl (by omega))]
    exact LpCohortSettled.afterFees_far s g p1 (.inl (by omega))
  · exact words o ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega)
  · refine image_same (LpCohortSettled.settling_keeps_other h.run (ac j lj) (fun i' l' => lay.spaced i' j l' lj)
      (fun q => a 1 (by simp) (by unfold nameOf; rw [q])) fun _ j' mj => ?_) (ac j lj)
    by_cases q : j' = 15
    · subst q; exact a 15 (by simp)
    · exact b j' (drop_last mj q)

/-- **A settlement moves the ledger by a settlement** of the payment that its record holds. -/
theorem settling_follows (ne : W ≠ tokenProgram) (f : Follows W P E B L) (h : Settling W P B C room s t arr data program) :
    ∃ M, Move L M ∧ Follows W P E C M := by
  have i := h.run.input
  have ac (j : UInt64) (l : j.toNat < 17) : Account (role s arr j) := i.acc j l
  have p1 := ac 1 (by decide)
  obtain ⟨g, eg, c, -, k⟩ := h.run.outcome
  obtain ⟨head, keys, pass⟩ := settling_passes h
  have books := LpCohortSettled.settling_books h.run
  dsimp only at books
  obtain ⟨written, none', next, more, words⟩ := books
  have atP : image s (role s arr 1) = B P := by rw [← h.pool]; exact h.loaded 1 (by decide)
  have nowP : C P = image t (role s arr 1) := by rw [← h.pool]; exact h.stores.given 1 (by decide)
  have mine := f.pool
  rw [← atP] at mine
  have esc : nameOf s arr 14 = E := c.settler.escrow.trans (pool_escrow mine)
  have atE : image s (role s arr 14) = B E := by rw [← esc]; exact h.loaded 14 (by decide)
  have nowE : C E = image t (role s arr 14) := by rw [← esc]; exact h.stores.given 14 (by decide)
  have nowR := h.stores.given 15 (by decide)
  have wordP {o : UInt64} (l : o.toNat + 8 ≤ 640) := pool_word (o := o) mine l
  have pool : PoolOf W E (image t (role s arr 1)) := pool_kept mine p1 head keys
  have wordT {o : UInt64} (l : o.toNat + 8 ≤ 640) := pool_word (o := o) pool l
  have till0 := f.till
  rw [← atE] at till0
  have mv : Moved W (fun k => k = P ∨ k = nameOf s arr 15) B C := by
    have z := moved_of (W := W) (own := [1, 15]) (js := [0, 3, 4, 7, 9, 14]) h.loaded h.stores (by simp <;> decide)
      pass (fun j mj => ?_) h.still
    · exact fun k x => z k fun ⟨j, mj, e⟩ => x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
        rcases mj with rfl | rfl
        · exact .inl (e.trans h.pool)
        · exact .inr e)
    · by_cases q : j = 14
      · subst q; exact token_unmarked ne till0.owner
      · exact h.clear j (drop_last mj q)
  have place := LpAddress.settled_place h.run
  rw [h.id, show readPubkey s (role s arr 1 + 8) = P from h.pool] at place
  have empty : (B (nameOf s arr 15)).size = 0 := by rw [← h.loaded 15 (by decide)]; exact c.absent_.1
  have made := h.made
  have big : epochEndSize.toNat = 32 := rfl
  have wordR {o : UInt64} (l : o.toNat + 8 ≤ 32) : (image t (role s arr 15)).word o = t.readU64 (role s arr 15 + 88 + o) :=
    image_word made.2 (by omega) (by omega)
  have cover := (LpCohortSettled.settling_keeps_covered h.run h.fits (covered_at f atP atE)).2
  have positive : 0 < L.locked := by
    rw [← f.locked, ← atP, wordP (by decide)]
    exact Nat.pos_of_ne_zero fun z => c.some_ (UInt64.toNat_inj.mp z)
  refine ⟨_, Move.settle L _ positive, settle_follows (n := s.readU64 (role s arr 1 + 88 + Pool.lockEpoch))
    (paid := LpCohortSettled.setAside t (role s arr)) (R := nameOf s arr 15) f mv ?_ place empty ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [← atP, wordP (by decide)]
  · rw [nowP]; exact pool
  · rw [nowP, wordT (by decide)]; exact none'
  · rw [nowP, wordT (by decide)]; exact next
  · rw [nowP, wordT (by decide), ← atP, wordP (by decide)]; exact more
  · rw [nowR]
    exact ⟨made.1, made.2, (image_mark made.2 (by decide)).trans written.magic, (wordR (by decide)).trans written.epoch_⟩
  · rw [nowR, wordR (by decide), ← atP, wordP (by decide)]; exact written.shares_
  · rw [nowR, wordR (by decide)]; exact written.payment_
  · rw [nowE]; exact h.till
  · rw [nowP, wordT (by decide), nowE, till_amount h.till]; exact cover

/-- What a collection finds: the pool and its release escrow where the ledger has them, and different accounts where the books need
    them. Its amount is the part that the lot has in the record. -/
theorem collecting_base (ne : W ≠ tokenProgram) (f : Follows W P E B L) (h : Collecting W P B C room s t arr program) :
    image s (role s arr 1) = B P ∧ nameOf s arr 4 = E ∧ image s (role s arr 4) = B E ∧ KeyApart s arr 1 [4, 5] ∧
      role s arr 2 ≠ role s arr 4 ∧
      partOf (B (nameOf s arr 2)) (B (nameOf s arr 3)) = (LpCollected.dueOf s (role s arr 2) (role s arr 3)).toNat := by
  obtain ⟨c, -⟩ := (LpCollected.collect_orders h.input h.own h.stack).2 () t h.run
  have atP : image s (role s arr 1) = B P := by rw [← h.pool]; exact h.loaded 1 (by decide)
  have mine := f.pool
  rw [← atP] at mine
  have esc : nameOf s arr 4 = E := c.escrow.trans (pool_escrow mine)
  have atE : image s (role s arr 4) = B E := by rw [← esc]; exact h.loaded 4 (by decide)
  have till0 := f.till
  rw [← atE] at till0
  have lotOwn : (image s (role s arr 2)).owner = W := c.lot.1.trans h.id
  have nl : lotSize.toNat = 104 := rfl
  have nr : epochEndSize.toNat = 32 := rfl
  have wordL {o : UInt64} (l : o.toNat + 8 ≤ 104) : (image s (role s arr 2)).word o = s.readU64 (role s arr 2 + 88 + o) :=
    image_word c.lot.2.1 (by omega) (by omega)
  have wordR {o : UInt64} (l : o.toNat + 8 ≤ 32) : (image s (role s arr 3)).word o = s.readU64 (role s arr 3 + 88 + o) :=
    image_word c.record.2.1 (by omega) (by omega)
  refine ⟨atP, esc, atE, fun j m => names_differ h.loaded (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> decide) ?_,
    fun e => ne (lotOwn.symm.trans ((congrArg (fun x => (image s x).owner) e).trans till0.owner)), ?_⟩
  · rw [mine.owner]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [till0.owner]; exact ne
    · exact fun e => ne (e.trans c.dest.1)
  · rw [← h.loaded 2 (by decide), ← h.loaded 3 (by decide), LpCollected.due_exact c rfl]
    unfold partOf
    rw [wordL (by decide), wordL (by decide), wordR (by decide), wordR (by decide)]

/-- What a collection leaves alone, for any pool whose key is not that of the escrow or the destination. -/
theorem collecting_passes (h : Collecting W P B C room s t arr program) (keys : KeyApart s arr 1 [4, 5]) :
    Heading (role s arr 1) s t ∧
    (∀ o : UInt64, o.toNat + 8 ≤ 608 → t.readU64 (role s arr 1 + 88 + o) = s.readU64 (role s arr 1 + 88 + o)) ∧
    ∀ i : UInt64, i.toNat < 8 → (∀ j ∈ [(1 : UInt64), 2], nameOf s arr i ≠ nameOf s arr j) →
      (∀ j ∈ [(4 : UInt64), 5], nameOf s arr i ≠ nameOf s arr j) → image t (role s arr i) = image s (role s arr i) := by
  have i := h.input
  have ac (j : UInt64) (l : j.toNat < 8) : Account (role s arr j) := i.acc j l
  have p1 := ac 1 (by decide)
  obtain ⟨c, spares, -⟩ := (LpCollected.collect_orders i h.own h.stack).2 () t h.run
  have hp := spares room h.lens _ p1 (fun j l => h.spaced j 1 l (by decide)) (fun e => by
    have x := c.lot.2.1
    rw [← e, c.pool.2.1] at x
    exact absurd x (by decide)) fun _ y m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact keys 4 (by decide)
      · exact keys 5 (by decide)
  have low := LpCollected.lowered_wrote s (due := LpCollected.dueOf s (role s arr 2) (role s arr 3)) p1
  refine ⟨Heading.trans (fun b l r _ => low.mem b (.inl (by omega))) (heading_of hp), fun o l => ?_, fun j lj a b => ?_⟩
  · have e := field_at p1 (o := o) (by omega)
    have := p1.2
    exact (hp.word p1 (by omega)).trans (low.r64 (by omega) (by omega))
  · refine image_same (LpCollected.collect_keeps_other i h.own h.stack h.run h.lens (ac j lj)
      (fun i' l' => h.spaced i' j l' lj) (fun q => a 1 (by simp) (by unfold nameOf; rw [q]))
      (fun q => a 2 (by simp) (by unfold nameOf; rw [q])) fun _ y m => ?_) (ac j lj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact b 4 (by simp)
    · exact b 5 (by simp)

/-- **A collection moves the ledger by a collection** of the lot at position 2. -/
theorem collecting_follows (ne : W ≠ tokenProgram) (v : Inv L) (f : Follows W P E B L)
    (h : Collecting W P B C room s t arr program) : ∃ M, Move L M ∧ Follows W P E C M := by
  have i := h.input
  have ac (j : UInt64) (l : j.toNat < 8) : Account (role s arr j) := i.acc j l
  have p1 := ac 1 (by decide)
  obtain ⟨c, -⟩ := (LpCollected.collect_orders i h.own h.stack).2 () t h.run
  obtain ⟨atP, esc, atE, keys, two, part⟩ := collecting_base ne f h
  obtain ⟨head, far, pass⟩ := collecting_passes h keys
  have nowP : C P = image t (role s arr 1) := by rw [← h.pool]; exact h.stores.given 1 (by decide)
  have mine := f.pool
  rw [← atP] at mine
  have nowE : C E = image t (role s arr 4) := by rw [← esc]; exact h.stores.given 4 (by decide)
  have till0 := f.till
  rw [← atE] at till0
  have lotOwn : (image s (role s arr 2)).owner = W := c.lot.1.trans h.id
  have books := LpCollected.collect_keeps_covered i h.own h.stack h.run h.spaced h.lens keys two
  dsimp only at books
  have pool : PoolOf W E (image t (role s arr 1)) :=
    pool_kept mine p1 head fun o l => far o (by omega)
  have wordP {o : UInt64} (l : o.toNat + 8 ≤ 640) := pool_word (o := o) mine l
  have wordT {o : UInt64} (l : o.toNat + 8 ≤ 640) := pool_word (o := o) pool l
  have nl : lotSize.toNat = 104 := rfl
  have nr : epochEndSize.toNat = 32 := rfl
  have wordL {o : UInt64} (l : o.toNat + 8 ≤ 104) : (image s (role s arr 2)).word o = s.readU64 (role s arr 2 + 88 + o) :=
    image_word c.lot.2.1 (by omega) (by omega)
  have wordR {o : UInt64} (l : o.toNat + 8 ≤ 32) : (image s (role s arr 3)).word o = s.readU64 (role s arr 3 + 88 + o) :=
    image_word c.record.2.1 (by omega) (by omega)
  have atK := h.loaded 2 (by decide)
  have atR := h.loaded 3 (by decide)
  have lot : Live W P (image s (role s arr 2)) := ⟨lotOwn, c.lot.2.1, (image_mark c.lot.2.1 (by decide)).trans c.lot.2.2.1,
    (image_name c.lot.2.1 (by decide) (by decide)).trans (c.lot.2.2.2.2.1.symm.trans h.pool),
    by rw [wordL (by decide)]; exact c.lot.2.2.2.1⟩
  have rec' : Record W (s.readU64 (role s arr 2 + 88 + Lot.epoch)) (image s (role s arr 3)) :=
    ⟨c.record.1.trans h.id, c.record.2.1, (image_mark c.record.2.1 (by decide)).trans c.record.2.2.1,
      by rw [wordR (by decide)]; exact c.record.2.2.2⟩
  have place := LpAddress.collect_place i h.own h.stack h.run
  rw [h.id, show readPubkey s (role s arr 1 + 8) = P from h.pool] at place
  have gone : ¬ Marked W (C (nameOf s arr 2)) := by
    rw [h.stores.given 2 (by decide)]
    exact empty_unmarked (image_empty (shut_size (ac 2 (by decide)) fun y l => c.closed y (.inr ⟨l.1, by omega⟩))).2
  have mv : Moved W (fun k => k = P ∨ k = nameOf s arr 2) B C := by
    have z := moved_of (W := W) (own := [1, 2]) (js := [4, 5]) h.loaded h.stores (by simp <;> decide)
      pass (fun j mj => ?_) h.still
    · exact fun k x => z k fun ⟨j, mj, e⟩ => x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
        rcases mj with rfl | rfl
        · exact .inl (e.trans h.pool)
        · exact .inr e)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl
      · exact token_unmarked ne till0.owner
      · exact token_unmarked ne c.dest.1
  refine collect_follows (K := nameOf s arr 2) (R := nameOf s arr 3) v f mv (atK ▸ lot) ?_ ?_ gone
    (nowP ▸ pool) ?_ ?_ ?_ (nowE ▸ h.till) ?_
  · rw [← atK, wordL (by decide)]; exact place
  · rw [← atK, ← atR, wordL (by decide)]; exact rec'
  · rw [nowP, ← atP, wordT (by decide), wordP (by decide)]; exact far _ (by decide)
  · rw [nowP, ← atP, wordT (by decide), wordP (by decide)]; exact far _ (by decide)
  · rw [part, nowP, ← atP, wordT (by decide), wordP (by decide)]; exact books.1
  · rw [nowP, wordT (by decide), nowE, till_amount h.till]
    exact (books.2 (covered_at f atP atE)).2

/-- What a redemption is given besides the pool, the request and the lot is not the release escrow: the accounts of the pool and of
    Core, by their keys, and a token account that the program has found to be the owner's. -/
theorem redeeming_other (far : Distinct P E) (f : Follows W P E B L) (h : Redeeming W P E B C room s t arr program count) :
    (∀ j ∈ [(2 : UInt64), 3, 4, 7, 9, 18, 19], E ≠ nameOf s arr j) ∧ ∀ (j : UInt64) (m : Pubkey), j.toNat < 21 →
      Usable s (role s arr j) m (readPubkey s (role s arr 15 + 8)) → E ≠ nameOf s arr j := by
  have e := h.run.entry
  obtain ⟨owner, known⟩ := LpKeys.execute_bound e.input (by have := e.stack; omega) e.own h.run.run
  have mine := f.pool
  rw [← h.pool, ← h.loaded 1 (by decide)] at mine
  exact ⟨fun j m => bound_other far h.mute mine (LpTerminal.small rfl j m) (known j m),
    fun j m l u => purse_other h.loaded f.till l (.of u) (person_other far h.mute owner)⟩

/-- What the execution of a redemption touches, whichever branch it took: the pool, the request, account 14, the lot, account 20,
    and the accounts `js` that its orders name. -/
structure Touches (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) (js : List UInt64) : Prop where
  /-- Each is an account of the pool or of Core, or a token account that the program has found to be the owner's. -/
  payees : ∀ j ∈ js, j ∈ [(2 : UInt64), 3, 4, 7, 9, 18, 19] ∨
    j ∈ [(16 : UInt64), 17] ∧ ∃ m, Usable s (role s arr j) m (readPubkey s (role s arr 15 + 8))
  head : Heading (role s arr 1) s t
  words : ∀ q : UInt64, LpCohortSettled.Calm q → (q.toNat + 8 ≤ 504 ∨ 512 ≤ q.toNat) →
    (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat) → t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)
  request : LpRedeemSteps.ClosedRequest t (role s arr 14) ∨
    ∀ q : UInt64, q.toNat < 8 → t.readU8 (role s arr 14 + 88 + q) = s.readU8 (role s arr 14 + 88 + q)
  /-- A lot of its own is closed, or keeps its header and all of its data but start, shares and epoch. -/
  lot : role s arr 20 = role s arr 14 ∨ Closed t (role s arr 20) ∨ Heading (role s arr 20) s t ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat < 16 ∨ 24 ≤ q.toNat) → (q.toNat < 88 ∨ 104 ≤ q.toNat) →
      t.readU8 (role s arr 20 + 88 + q) = s.readU8 (role s arr 20 + 88 + q)
  same : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) x) →
    (∃ i : UInt64, i.toNat < 21 ∧ x = role s arr i) →
    (∀ j ∈ [(1 : UInt64), 14, 20], readPubkey s (x + 8) ≠ nameOf s arr j) →
    (∀ j ∈ js, readPubkey s (x + 8) ≠ nameOf s arr j) → Same x s t
  /-- The program itself makes no account but the request and the lot a lot or an epoch record. -/
  plain : ∀ (U : Pubkey) (x : UInt64), Slots s arr 21 x → x ≠ role s arr 14 → x ≠ role s arr 20 → Harmless U (Slots s arr 21) s x →
    Plain U s x → Plain U t x

/-- The ending in which nothing is redeemed. -/
theorem returned_touches {owed : UInt64} {calm : UInt64 → Prop} {js : List UInt64}
    (most : ∀ q, LpCohortSettled.Calm q → calm q) (few : ∀ j ∈ js, j ∈ [(3 : UInt64), 4, 7, 9])
    (r : LpReturned.Returned room s t arr owed calm js) :
    Touches room s t arr (if owed = s.readU64 (role s arr 14 + 88 + Req.amount) then js else js ++ [17, 19]) where
  payees := fun j m => by
    have z (m : j ∈ js) : j ∈ [(2 : UInt64), 3, 4, 7, 9, 18, 19] := by
      have := few j m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with rfl | rfl | rfl | rfl <;> decide
    split at m
    · exact .inl (z m)
    · rename_i sent
      rcases List.mem_append.mp m with m | m
      · exact .inl (z m)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · exact .inr ⟨by decide, _, r.usable sent⟩
        · exact .inl (by decide)
  head := r.head
  words := fun o a b d => r.words o (most o a) (by omega) (by omega)
  request := by
    by_cases z : owed = 0
    · exact .inl (r.closed z)
    · exact .inr fun q l => (r.receipt z).2.2.2 q (by omega) (fun e => by subst e; exact absurd l (by decide)) (.inl (by omega))
  lot := by
    by_cases z : role s arr 20 = role s arr 14
    · exact .inl z
    · exact .inr (.inl (r.lot z))
  same := fun x a b g own others => by
    refine r.spares x a b (fun e => own 1 (by decide) (by rw [e]; rfl)) (fun e => own 14 (by decide) (by rw [e]; rfl))
      (fun e => own 20 (by decide) (by rw [e]; rfl)) (fun _ j m => others j ?_) fun sent _ j m => others j ?_
    · split
      · exact m
      · exact List.mem_append_left _ m
    · rw [ite_eq_right sent]; exact List.mem_append_right _ m
  plain := r.plain

/-- The ending in which shares are redeemed. -/
theorem executed_touches {g : LpExecuted.Plan} (x : LpExecuted.Executed room s t arr g) :
    Touches room s t arr [2, 3, 4, 7, 9, 19, LpRedeemed.paidTo g.out.owed g.out.pay] where
  payees := fun j m => by
    have pays : LpRedeemed.paidTo g.out.owed g.out.pay = 18 ∨
        LpRedeemed.paidTo g.out.owed g.out.pay = 16 ∧ g.out.owed ≠ g.out.pay := by
      unfold LpRedeemed.paidTo
      split
      · exact .inl rfl
      · rename_i z; exact .inr ⟨rfl, z⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try exact .inl (by decide)
    rcases pays with e | ⟨e, z⟩ <;> rw [e]
    · exact .inl (by decide)
    · exact .inr ⟨by decide, _, x.usable z⟩
  head := x.heads.1
  words := fun o a b d => x.words o a b (by omega)
  request := by
    by_cases z : g.out.owed = 0
    · exact .inl (x.closed z)
    · exact .inr fun q l => (x.receipt z).2.2.2 q (by omega) (fun e => by subst e; exact absurd l (by decide)) (.inl (by omega))
  lot := by
    by_cases z : role s arr 20 = role s arr 14
    · exact .inl z
    by_cases e : LpExecuted.lockOf s arr g = 0
    · exact .inr (.inl (x.empty e z))
    · exact .inr (.inr ⟨x.heads.2 e, (x.lot e).2.2.2⟩)
  same := fun y a b given own others => x.spares y a b fun _ j m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact own 1 (by simp)
    · exact others 2 (by simp)
    · exact others 3 (by simp)
    · exact others 4 (by simp)
    · exact others 7 (by simp)
    · exact others 9 (by simp)
    · exact own 14 (by simp)
    · exact others 19 (by simp)
    · exact own 20 (by simp)
    · exact others _ (by simp)
  plain := x.plain

/-- Every accepted execution of a redemption ends in one of the two ways. -/
theorem accepted_touches (h : LpRequested.Accepted room s t arr program count) :
    LpRequestSteps.Checked s arr program count ∧ ∃ js, Touches room s t arr js := by
  have go := h.run
  rw [LpRequestSteps.request_split] at go
  obtain ⟨⟨way, r, clock, priced⟩, e, opened, -⟩ := bind_ok.mp go
  cases priced with
  | false =>
    obtain ⟨c, owed, -, r⟩ := h.unpriced ⟨way, r, clock, e, opened⟩
    exact ⟨c, _, returned_touches (fun q a => a.1) (fun j m => absurd m List.not_mem_nil) r⟩
  | true =>
    obtain ⟨c, g, _, _, _, _, _, -, -, -, -, ⟨-, -, r⟩ | ⟨-, -, -, x⟩⟩ := h.at_price ⟨way, r, clock, e, opened⟩
    · exact ⟨c, _, returned_touches (fun q a => a) (fun j m => m) r⟩
    · exact ⟨c, _, executed_touches x⟩

/-- What the orders name is among the nine positions of the instruction's premises, none of it has a mark at the entry, and an
    account with none of the listed keys is as it was. This is for any pool. -/
theorem Touches.apart (ne : W ≠ tokenProgram) (h : Redeeming W P E B C room s t arr program count) {js : List UInt64}
    (x : Touches room s t arr js) : (∀ j ∈ js, j ∈ [(2 : UInt64), 3, 4, 7, 9, 16, 17, 18, 19]) ∧ Unmarked W s s arr js ∧
    ∀ i : UInt64, i.toNat < 21 → (∀ j ∈ [(1 : UInt64), 14, 20], nameOf s arr i ≠ nameOf s arr j) →
      (∀ j ∈ js, nameOf s arr i ≠ nameOf s arr j) → image t (role s arr i) = image s (role s arr i) := by
  refine ⟨fun j m => ?_, fun j m => ?_, fun i li a b => ?_⟩
  · rcases x.payees j m with q | ⟨q, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at q ⊢
      rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at q ⊢
      rcases q with rfl | rfl <;> decide
  · rcases x.payees j m with q | ⟨-, _, u⟩
    · exact h.clear j q
    · exact token_unmarked ne u.1
  · have a' := h.run.entry.input.acc i li
    exact image_same (x.same _ a' (fun i' l' => h.run.entry.spaced i' i l' li) ⟨i, li, rfl⟩ a b) a'

/-- The request ends closed or as a receipt, so it is no lot and no epoch record. -/
theorem Touches.asked {js : List UInt64} (x : Touches room s t arr js) (h : Redeeming W P E B C room s t arr program count)
    (c : LpRequestSteps.Checked s arr program count) : ¬ Marked W (image t (role s arr 14)) := by
  have a : Account (role s arr 14) := h.run.entry.input.acc 14 (by decide)
  rcases x.request with z | z
  · exact empty_unmarked (image_empty (shut_size a fun y l => z y (.inr ⟨l.1, by omega⟩))).2
  · refine request_unmarked ?_
    have w := word_kept (o := 0) a (by decide) fun q _ l => z q (by simpa using l)
    rw [UInt64.add_zero] at w
    exact w.trans c.request.mark

/-- **An execution makes none of the accounts that its orders name a lot or an epoch record.** The request is none at the end, a
    reserved lot is one at the entry already, and for the others it is `Touches.plain`. -/
theorem Touches.still (ne : W ≠ tokenProgram) (h : Redeeming W P E B C room s t arr program count)
    (c : LpRequestSteps.Checked s arr program count) {js : List UInt64} (x : Touches room s t arr js) : Still W s t arr js :=
  fun j m no => by
  obtain ⟨inside, clear, -⟩ := x.apart ne h
  by_cases a : role s arr j = role s arr 14
  · rw [a]; exact x.asked h c
  by_cases b : role s arr j = role s arr 20
  · by_cases q : s.readU8 (role s arr 14 + 88 + Req.kind) = 1 ∧ (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 4 = 0
    · have r := (c.lotted q.1 q.2).2
      exact absurd ⟨r.owner.trans h.id, .inl ((image_mark r.size (by decide)).trans r.mark)⟩ (b ▸ no)
    · exact absurd (b.trans (h.run.entry.alone (by rw [c.plain q]; decide))) a
  · obtain ⟨_, named, run⟩ := LpFair.request_guarded h.run
    obtain ⟨-, _, y⟩ := accepted_touches run
    exact plain_unmarked.mp (y.plain W _ ⟨j, LpTerminal.small rfl j (inside j m), rfl⟩ a b
      (LpTargets.harmless_of_fair (h.fair j (inside j m)) named) (plain_unmarked.mpr no))

/-- What a redemption says of the pool, whichever branch it took: the accounts at 1, 14 and 20 before and after it, when no lot
    gets shares. -/
theorem redeeming_quiet (ne : W ≠ tokenProgram) (f : Follows W P E B L) (h : Redeeming W P E B C room s t arr program count)
    (c : LpRequestSteps.Checked s arr program count) {js : List UInt64}
    (inside : ∀ j ∈ js, j ∈ [(2 : UInt64), 3, 4, 7, 9, 16, 17, 18, 19]) (clear : Unmarked W s s arr js)
    (still : Still W s t arr js) (apart : ∀ j ∈ js, E ≠ nameOf s arr j)
    (hd : Heading (role s arr 1) s t)
    (words : ∀ q : UInt64, LpCohortSettled.Calm q → (q.toNat + 8 ≤ 504 ∨ 512 ≤ q.toNat) →
      (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat) → t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q))
    (request : LpRedeemSteps.ClosedRequest t (role s arr 14) ∨
      ∀ q : UInt64, q.toNat < 8 → t.readU8 (role s arr 14 + 88 + q) = s.readU8 (role s arr 14 + 88 + q))
    (same : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) x) →
      (∃ i : UInt64, i.toNat < 21 ∧ x = role s arr i) →
      (∀ j ∈ [(1 : UInt64), 14, 20], readPubkey s (x + 8) ≠ nameOf s arr j) →
      (∀ j ∈ js, readPubkey s (x + 8) ≠ nameOf s arr j) → Same x s t) :
    image s (role s arr 1) = B P ∧ C P = image t (role s arr 1) ∧ PoolOf W E (image s (role s arr 1)) ∧
      PoolOf W E (image t (role s arr 1)) ∧ Moved W (fun k => ∃ j ∈ [(1 : UInt64), 14, 20], k = nameOf s arr j) B C ∧
      C E = B E ∧ (role s arr 20 = role s arr 14 ∨
        LpRequestSteps.IsReserved s (role s arr 20) (role s arr 1) (role s arr 14 + 88) program) ∧
      ∀ k, (∃ j ∈ [(1 : UInt64), 14, 20], k = nameOf s arr j) → (∀ n, ¬ Record W n (B k)) ∧ ¬ Live W P (B k) ∧
        (k ≠ nameOf s arr 20 ∨ role s arr 20 = role s arr 14 → ¬ Marked W (C k)) := by
  have i := h.run.entry.input
  have ac (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := i.acc j l
  have p1 := ac 1 (by decide)
  have small : ∀ j ∈ js, j.toNat < 21 := fun j m => by
    have := inside j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have atP : image s (role s arr 1) = B P := by rw [← h.pool]; exact h.loaded 1 (by decide)
  have nowP : C P = image t (role s arr 1) := by rw [← h.pool]; exact h.stores.given 1 (by decide)
  have mine := f.pool
  rw [← atP] at mine
  have pool : PoolOf W E (image t (role s arr 1)) :=
    pool_kept mine p1 hd fun o l => words o ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega)
  have pass (j : UInt64) (lj : j.toNat < 21) (a : ∀ i ∈ [(1 : UInt64), 14, 20], nameOf s arr j ≠ nameOf s arr i)
      (b : ∀ i ∈ js, nameOf s arr j ≠ nameOf s arr i) : image t (role s arr j) = image s (role s arr j) :=
    image_same (same _ (ac j lj) (fun i' l' => h.run.entry.spaced i' j l' lj) ⟨j, lj, rfl⟩ a b) (ac j lj)
  have lotted : role s arr 20 = role s arr 14 ∨
      LpRequestSteps.IsReserved s (role s arr 20) (role s arr 1) (role s arr 14 + 88) program := by
    by_cases q : s.readU8 (role s arr 14 + 88 + Req.kind) = 1 ∧ (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 4 = 0
    · exact .inr (c.lotted q.1 q.2).2
    · exact .inl (h.run.entry.alone (by rw [c.plain q]; decide))
  have asks : ¬ Marked W (image s (role s arr 14)) := request_unmarked c.request.mark
  have asked : ¬ Marked W (image t (role s arr 14)) := by
    rcases request with z | z
    · exact empty_unmarked (image_empty (shut_size (ac 14 (by decide)) fun y l => z y (.inr ⟨l.1, by omega⟩))).2
    · refine request_unmarked ?_
      have w := word_kept (o := 0) (ac 14 (by decide)) (by decide) fun q _ l => z q (by simpa using l)
      rw [UInt64.add_zero] at w
      exact w.trans c.request.mark
  have away (j : UInt64) (lj : j.toNat < 21) (o : (image s (role s arr j)).owner = W) : E ≠ nameOf s arr j := fun e => by
    have x := f.till.owner
    rw [e, ← h.loaded j lj, o] at x
    exact ne x
  have own14 : (image s (role s arr 14)).owner = W := c.request.owner.trans h.id
  have own20 : (image s (role s arr 20)).owner = W := by
    rcases lotted with e | e
    · rw [e]; exact own14
    · exact e.owner.trans h.id
  refine ⟨atP, nowP, mine, pool, moved_of h.loaded h.stores small pass clear still, ?_, lotted, ?_⟩
  · refine kept_of h.loaded h.stores (own := [1, 14, 20]) (js := js) pass (fun j m => ?_) apart
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact away 1 (by decide) mine.owner
    · exact away 14 (by decide) own14
    · exact away 20 (by decide) own20
  · rintro k ⟨j, m, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · rw [← h.loaded 1 (by decide), h.stores.given 1 (by decide)]
      exact ⟨fun n r => mine.unmarked r.marked, fun l => mine.unmarked l.marked, fun _ => pool.unmarked⟩
    · rw [← h.loaded 14 (by decide), h.stores.given 14 (by decide)]
      exact ⟨fun n r => asks r.marked, fun l => asks l.marked, fun _ => asked⟩
    · rw [← h.loaded 20 (by decide), h.stores.given 20 (by decide)]
      rcases lotted with e | e
      · rw [e]; exact ⟨fun n r => asks r.marked, fun l => asks l.marked, fun _ => asked⟩
      · refine ⟨fun n r => absurd (e.size.symm.trans r.size) (by decide), fun l => l.holds ?_, fun q => ?_⟩
        · exact (image_word e.size (by decide) (by decide)).trans e.empty
        · rcases q with q | q
          · exact absurd rfl q
          · rw [q]; exact asked

/-- The same for what an ending `Touches`: the accounts that its orders name are not the release escrow (`redeeming_other`), and
    none of them has a mark. -/
theorem touched_quiet (ne : W ≠ tokenProgram) (far : Distinct P E) (f : Follows W P E B L)
    (h : Redeeming W P E B C room s t arr program count) (c : LpRequestSteps.Checked s arr program count) {js : List UInt64}
    (x : Touches room s t arr js) :
    image s (role s arr 1) = B P ∧ C P = image t (role s arr 1) ∧ PoolOf W E (image s (role s arr 1)) ∧
      PoolOf W E (image t (role s arr 1)) ∧ Moved W (fun k => ∃ j ∈ [(1 : UInt64), 14, 20], k = nameOf s arr j) B C ∧
      C E = B E ∧ (role s arr 20 = role s arr 14 ∨
        LpRequestSteps.IsReserved s (role s arr 20) (role s arr 1) (role s arr 14 + 88) program) ∧
      ∀ k, (∃ j ∈ [(1 : UInt64), 14, 20], k = nameOf s arr j) → (∀ n, ¬ Record W n (B k)) ∧ ¬ Live W P (B k) ∧
        (k ≠ nameOf s arr 20 ∨ role s arr 20 = role s arr 14 → ¬ Marked W (C k)) := by
  obtain ⟨inside, clear, -⟩ := x.apart ne h
  obtain ⟨other, owners⟩ := redeeming_other far f h
  exact redeeming_quiet ne f h c inside clear (x.still ne h c) (fun j m => (x.payees j m).elim (other j) fun ⟨_, m', u⟩ =>
    owners j m' (LpTerminal.small rfl j (inside j m)) u) x.head x.words x.request x.same

/-- **A redemption moves the ledger by a lock**, or leaves it: if shares stay behind, they are locked in the lot at position 20
    from the pool's count on, for the pool's epoch; in every other outcome no lot gets shares. -/
theorem redeeming_follows (ne : W ≠ tokenProgram) (far : Distinct P E) (f : Follows W P E B L)
    (h : Redeeming W P E B C room s t arr program count) : ∃ M, Move L M ∧ Follows W P E C M := by
  have ac (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := h.run.entry.input.acc j l
  have wordOf {x : SvmState} (p : PoolOf W E (image x (role s arr 1))) {o : UInt64} (l : o.toNat + 8 ≤ 640) :=
    pool_word (o := o) p l
  /- The ending in which nothing is redeemed. -/
  have back {owed : UInt64} {calm : UInt64 → Prop} {js : List UInt64} (c : LpRequestSteps.Checked s arr program count)
      (most : ∀ q, LpCohortSettled.Calm q → calm q) (few : ∀ j ∈ js, j ∈ [(3 : UInt64), 4, 7, 9])
      (r : LpReturned.Returned room s t arr owed calm js) : ∃ M, Move L M ∧ Follows W P E C M := by
    obtain ⟨atP, nowP, mine, pool, mv, till, lotted, x⟩ := touched_quiet ne far f h c (returned_touches most few r)
    have w {o : UInt64} (a : LpCohortSettled.Calm o) (l : o.toNat + 8 ≤ 640) (z : o.toNat + 8 ≤ 568 ∨ 592 ≤ o.toNat) :
        (C P).word o = (B P).word o := by
      rw [nowP, ← atP, wordOf pool l, wordOf mine l]; exact r.words o (most o a) (by omega) (by omega)
    have no (k : Pubkey) (xk : ∃ j ∈ [(1 : UInt64), 14, 20], k = nameOf s arr j) : ¬ Marked W (C k) := by
      by_cases e : k = nameOf s arr 20
      · rcases Classical.em (role s arr 20 = role s arr 14) with z | z
        · exact (x k xk).2.2 (.inr z)
        · rw [e, h.stores.given 20 (by decide)]
          exact empty_unmarked (image_empty (shut_size (ac 20 (by decide)) fun y l => r.lot z y (.inr ⟨l.1, by omega⟩))).2
      · exact (x k xk).2.2 (.inl e)
    exact ⟨L, .same L, quiet_follows f (mv.quiet (nowP ▸ pool)
      (w (by unfold LpCohortSettled.Calm; decide) (by decide) (by decide))
      (w (by unfold LpCohortSettled.Calm; decide) (by decide) (by decide))
      (w (by unfold LpCohortSettled.Calm; decide) (by decide) (by decide)) (till ▸ f.till)
      (by rw [till]; exact UInt64.le_refl _)
      fun k xk => ⟨fun n => ⟨(x k xk).1 n, fun z => no k xk z.marked⟩, (x k xk).2.1, fun z => no k xk z.marked⟩)⟩
  have go := h.run.run
  rw [LpRequestSteps.request_split] at go
  obtain ⟨⟨way, r, clock, priced⟩, e, opened, -⟩ := bind_ok.mp go
  cases priced with
  | false =>
    obtain ⟨c, owed, -, r⟩ := h.run.unpriced ⟨way, r, clock, e, opened⟩
    exact back c (fun q a => a.1) (fun j m => absurd m List.not_mem_nil) r
  | true =>
    obtain ⟨c, g, _, _, _, _, _, -, -, -, -, ⟨-, -, r⟩ | ⟨-, -, worth, x⟩⟩ :=
      h.run.at_price ⟨way, r, clock, e, opened⟩
    · exact back c (fun q a => a) (fun j m => m) r
    obtain ⟨atP, nowP, mine, pool, mv, till, lotted, own⟩ := touched_quiet ne far f h c (executed_touches x)
    have w {o : UInt64} (a : LpCohortSettled.Calm o) (l : o.toNat + 8 ≤ 640) (y : o.toNat + 8 ≤ 504 ∨ 512 ≤ o.toNat)
        (z : o.toNat + 8 ≤ 568 ∨ 592 ≤ o.toNat) : (C P).word o = (B P).word o := by
      rw [nowP, ← atP, wordOf pool l, wordOf mine l]; exact x.words o a y (by omega)
    have epoch := w (o := Pool.lockEpoch) (by unfold LpCohortSettled.Calm; decide) (by decide) (by decide) (by decide)
    have unpaid := w (o := Pool.settledUnpaid) (by unfold LpCohortSettled.Calm; decide) (by decide) (by decide) (by decide)
    have more : ((C P).word Pool.lockedShares).toNat = ((B P).word Pool.lockedShares).toNat +
        (LpExecuted.lockOf s arr g).toNat := by
      rw [nowP, ← atP, wordOf pool (by decide), wordOf mine (by decide)]; exact x.locked
    by_cases some' : LpExecuted.lockOf s arr g = 0
    · have no (k : Pubkey) (xk : ∃ j ∈ [(1 : UInt64), 14, 20], k = nameOf s arr j) : ¬ Marked W (C k) := by
        by_cases e : k = nameOf s arr 20
        · rcases Classical.em (role s arr 20 = role s arr 14) with z | z
          · exact (own k xk).2.2 (.inr z)
          · rw [e, h.stores.given 20 (by decide)]
            exact empty_unmarked (image_empty (shut_size (ac 20 (by decide)) fun y l =>
              x.empty some' z y (.inr ⟨l.1, by omega⟩))).2
        · exact (own k xk).2.2 (.inl e)
      refine ⟨L, .same L, quiet_follows f (mv.quiet (nowP ▸ pool) (UInt64.toNat_inj.mp ?_) epoch unpaid (till ▸ f.till)
        (by rw [till]; exact UInt64.le_refl _)
        fun k xk => ⟨fun n => ⟨(own k xk).1 n, fun z => no k xk z.marked⟩, (own k xk).2.1, fun z => no k xk z.marked⟩)⟩
      rw [more, some']; rfl
    · have kind : s.readU8 (role s arr 14 + 88 + Req.kind) = 1 := by
        have a := c.request.kind; have b := h.run.entry.redeems
        apply UInt8.toNat_inj.mp
        have a' := UInt8.le_iff_toNat_le.mp a
        have b' : (s.readU8 (role s arr 14 + 88 + Req.kind)).toNat ≠ 0 := fun z => b (UInt8.toNat_inj.mp z)
        have o1 : (1 : UInt8).toNat = 1 := rfl
        omega
      have r := (c.lotted kind (worth.decided.locks some')).2
      have lotApart : role s arr 20 ≠ role s arr 14 := fun e => by
        have z := r.mark
        rw [e, c.request.mark] at z
        exact absurd z (by decide)
      obtain ⟨n1, n2, n3, n4⟩ := x.lot some'
      have p20 := ac 20 (by decide)
      obtain ⟨o', z'⟩ := heading_kept p20 (x.heads.2 some')
      have size : (image t (role s arr 20)).size = lotSize := z'.trans r.size
      have ls : lotSize.toNat = 104 := rfl
      have word {o : UInt64} (l : o.toNat + 8 ≤ 104) : (image t (role s arr 20)).word o = t.readU64 (role s arr 20 + 88 + o) :=
        image_word size (by omega) (by omega)
      have old {o : UInt64} (l : o.toNat + 8 ≤ 16 ∨ 24 ≤ o.toNat ∧ o.toNat + 8 ≤ 88) :
          (image t (role s arr 20)).word o = (image s (role s arr 20)).word o := by
        rw [word (by omega), image_word r.size (by omega) (by omega)]
        exact word_kept p20 (by omega) fun q a b => n4 q (by omega) (by omega) (by omega)
      have live : Live W P (image t (role s arr 20)) := by
        refine ⟨o'.trans (r.owner.trans h.id), size,
          (old (by decide)).trans ((image_mark r.size (by decide)).trans r.mark), ?_, ?_⟩
        · have z : (image s (role s arr 20)).name Lot.pool = P :=
            (image_name r.size (by decide) (by decide)).trans (r.pool_.symm.trans h.pool)
          unfold Stored.name at z ⊢
          rwa [old (by decide), old (by decide), old (by decide), old (by decide)]
        · rw [word (by decide), n3]; exact some'
      have nowK := h.stores.given 20 (by decide)
      refine ⟨_, lock_follows (K := nameOf s arr 20) (len := LpExecuted.lockOf s arr g) f mv
        ⟨⟨1, by decide, h.pool.symm⟩, ⟨20, by decide, rfl⟩⟩
        (fun k xk => ⟨fun n => ⟨(own k xk).1 n, fun z => ?_⟩, (own k xk).2.1, fun e z => (own k xk).2.2 (.inl e) z.marked⟩)
        some' (nowK ▸ live) ?_ ?_ ?_ (nowP ▸ pool) more epoch unpaid (till ▸ f.till)
        (by rw [till]; exact UInt64.le_refl _)⟩
      · by_cases e : k = nameOf s arr 20
        · rw [e, nowK] at z; exact z.dead live
        · exact (own k xk).2.2 (.inl e) z.marked
      · rw [nowK, word (by decide), n2, ← atP, wordOf mine (by decide)]; rfl
      · rw [nowK, word (by decide), n1, ← atP, wordOf mine (by decide)]; rfl
      · rw [nowK, word (by decide), n3]

end

end PerpUpG0004.LpHistory
