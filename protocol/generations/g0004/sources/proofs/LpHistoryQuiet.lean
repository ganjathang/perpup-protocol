/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The steps of a history that leave the ledger where it is: the nine instructions that pass it by, `Graduate`, `ReserveMarket`,
  `Identity` and `AssertPortfolio`, and the settlement, the collection, the redemption and the nine on another pool
  (`another_quiet`).
-/
import PerpUpG0004.LpHistoryMoves

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.LpCollected (role held)
open PerpUpG0004.LpAddress (Place)
open PerpUpG0004.LpLedger (Ledger)
open PerpUpG0004.LpBank
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpPassing (Purse)
open PerpUpG0004.LpKeys (Bound Person)

/-! ### Instructions that pass the ledger by -/

section
variable {W P E : Pubkey} {B C : Bank} {L : Ledger} {room : UInt64 → Nat} {s t : SvmState} {arr data program count : UInt64}

/-- An unused address is no record and no lot. -/
theorem unused_image {x : UInt64} (h : LpAsked.Unused s x) : (∀ n, ¬ Record W n (image s x)) ∧ ¬ Live W P (image s x) :=
  ⟨fun _ r => absurd (h.1.symm.trans r.size) (by decide), fun l => absurd (h.1.symm.trans l.size) (by decide)⟩

/-- Neither is a reserved lot: it has the mark of a lot, and it holds no share. -/
theorem reserved_image {x : UInt64} (h : LpLeaving.Reserved t x) : (∀ n, ¬ Record W n (image t x)) ∧ ¬ Live W P (image t x) :=
  ⟨fun _ r => absurd (((image_mark r.size (by decide)).trans h.1).symm.trans r.mark) (by decide),
    fun l => l.holds ((image_word l.size (by decide) (by decide)).trans h.2)⟩

/-- An idle account of the Wrapper has neither the marks of a record nor a lot's shares. -/
theorem idle_image {x : UInt64} (h : LpLeaving.Idle s x program) :
    (∀ n, ¬ Record W n (image s x)) ∧ ¬ Live W P (image s x) := by
  rcases h.2 with q | ⟨size, mark, empty⟩
  · exact ⟨fun n r => request_unmarked q r.marked, fun l => request_unmarked q l.marked⟩
  · refine ⟨fun n r => ?_, fun l => l.holds ((image_word size (by decide) (by decide)).trans empty)⟩
    have e := (image_mark size (by decide)).trans mark
    rw [r.mark] at e
    exact absurd e (by decide)

/-- **The instructions that pass by are quiet.** One proof serves all of them: what they write is the pool's other words, accounts
    that they create or close and that are no record and no lot with shares, and accounts of other programs that are not the release
    escrow. -/
theorem passing_quiet {n : Nat} {p : UInt64} {own bound js : List UInt64} (ne : W ≠ tokenProgram)
    (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Passing W P E B C room s t arr program n p own bound js) :
    Quiet W P E B C := by
  obtain ⟨js', sub, l⟩ := LpLeaving.accepted_leaves h.run h.input h.near h.stack h.spaced h.lens h.keys
  have ac (j : UInt64) (m : j.toNat < n) : Account (role s arr j) := h.input.acc j m
  have a := ac p l.place
  have atP : image s (role s arr p) = B P := by rw [← h.pool]; exact h.loaded p l.place
  have nowP : C P = image t (role s arr p) := by rw [← h.pool]; exact h.stores.given p l.place
  rw [← atP] at mine
  have pool : PoolOf W E (image t (role s arr p)) :=
    pool_kept mine a l.passes.head fun o q => l.passes.words o (.inl (by omega))
  have small (j : UInt64) (m : j ∈ p :: own) : j.toNat < n := by
    rcases List.mem_cons.mp m with rfl | m
    · exact l.place
    · exact (l.idle j m).1
  have foreign (j : UInt64) (m : j ∈ p :: own) : (image s (role s arr j)).owner ≠ tokenProgram := by
    rcases List.mem_cons.mp m with rfl | m
    · rw [mine.owner]; exact ne
    · rcases (l.idle j m).2.1 with q | q
      · exact fun e => ne ((q.1.trans h.id).symm.trans e)
      · exact fun e => absurd (q.2.symm.trans e) (by decide)
  have pass (i : UInt64) (li : i.toNat < n) (x : ∀ j ∈ p :: own, nameOf s arr i ≠ nameOf s arr j)
      (y : ∀ j ∈ js', nameOf s arr i ≠ nameOf s arr j) : image t (role s arr i) = image s (role s arr i) :=
    image_same (l.passes.spares i li (x p (.head _)) (fun j m => x j (.tail _ m)) y) (ac i li)
  have clear : Unmarked W s s arr js' := fun j m => by
    rcases (l.named j m).2 with ⟨k, b, lk, e⟩ | ⟨_, -, e⟩
    · rw [h.loaded j (l.named j m).1, e, ← h.loaded k lk]; exact h.clear k b
    · exact token_unmarked ne e.1
  have apart (j : UInt64) (m : j ∈ js') : E ≠ nameOf s arr j := by
    obtain ⟨lj, ⟨k, b, lk, e⟩ | ⟨_, o, q⟩⟩ := l.named j m
    · rw [e]; exact bound_other far h.mute mine lk (l.known k b)
    · exact purse_other h.loaded till lj q (person_other far h.mute o)
  have moved := moved_of h.loaded h.stores (fun j m => (l.named j m).1) pass clear fun j m => h.still j (sub j m)
  have held : C E = B E := kept_of h.loaded h.stores pass (fun j m e => foreign j m (by
    rw [h.loaded j (small j m), ← e]; exact till.owner)) apart
  have w {o : UInt64} (q : o.toNat + 8 ≤ 640) (k : LpPassing.Kept o) : (C P).word o = (B P).word o := by
    rw [nowP, ← atP, pool_word pool q, pool_word mine q]; exact l.passes.words o k
  refine moved.quiet (nowP ▸ pool) (w (by decide) (by unfold LpPassing.Kept; decide))
      (w (by decide) (by unfold LpPassing.Kept; decide))
    (w (by decide) (by unfold LpPassing.Kept; decide)) (held ▸ till) (by rw [held]; exact UInt64.le_refl _) ?_
  rintro k ⟨j, m, rfl⟩
  rw [← h.loaded j (small j m), h.stores.given j (small j m)]
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨fun n => ⟨fun r => mine.unmarked r.marked, fun r => pool.unmarked r.marked⟩, fun q => mine.unmarked q.marked,
      fun q => pool.unmarked q.marked⟩
  · obtain ⟨lj, idle, shut⟩ := l.idle j m
    have x := idle.elim (idle_image (W := W) (P := P)) (unused_image (W := W) (P := P))
    have out {a : Stored} (gone : ¬ Marked W a) : (∀ n, ¬ Record W n a) ∧ ¬ Live W P a :=
      ⟨fun _ r => gone r.marked, fun q => gone q.marked⟩
    have y : (∀ n, ¬ Record W n (image t (role s arr j))) ∧ ¬ Live W P (image t (role s arr j)) := by
      rcases shut with shut | mark | lot
      · exact out (empty_unmarked (image_empty (shut_size (ac j lj) fun y q => shut y (.inr ⟨q.1, by omega⟩))).2)
      · exact out (request_unmarked mark)
      · exact reserved_image lot
    exact ⟨fun n => ⟨x.1 n, y.1 n⟩, x.2, y.2⟩

/-- **A `Graduate` and a `ReserveMarket` leave an existing pool and its release escrow as they are**: owner, length and data. Every
    lot and every record stays too, and none is added (`Moved`, for no account of its own). At the entry what they create has no
    data, so it is neither the pool nor its release escrow, no lot and no record, and the reserved market and the curve are told
    apart by their length and mark. At the exit the record that `Graduate` writes begins with the mark of a pool; that the other
    accounts that a call may write have no mark of a lot or record then is the premise `still`. -/
theorem founding_kept {n : Nat} {own bound js : List UInt64} (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Founding W P E B C room s t arr program n own bound js) :
    C P = B P ∧ C E = B E ∧ Moved W (fun _ => False) B C := by
  have f := LpFounded.accepted_founds h.run h.spaced h.lens
  have pass (i : UInt64) (li : i.toNat < n) (_ : ∀ j ∈ ([] : List UInt64), nameOf s arr i ≠ nameOf s arr j)
      (y : ∀ j ∈ own ++ js, nameOf s arr i ≠ nameOf s arr j) : image t (role s arr i) = image s (role s arr i) :=
    image_same (f.spares i li y) (f.input.acc i li)
  have clear : Unmarked W s s arr (own ++ js) := fun j m => by
    rcases f.blank j m with b | ⟨-, -, empty | ⟨a, b⟩⟩
    · exact h.clear j b
    · exact empty_unmarked (image_empty empty).2
    · exact first_unmarked a b
  have still : Still W s t arr (own ++ js) := fun j m => by
    rcases List.mem_append.mp m with m | m
    · exact fun _ => first_unmarked (by rw [f.born j m]; decide) (by rw [f.born j m]; decide)
    · exact h.still j m
  have away {k : Pubkey} (bound_ : ∀ j ∈ bound, k ≠ nameOf s arr j) (size : (B k).size = poolSize ∨ (B k).size = tokenSize) :
      ∀ j ∈ own ++ js, k ≠ nameOf s arr j := fun j m => by
    rcases f.blank j m with b | ⟨a, b, -⟩
    · exact bound_ j b
    · intro e
      rw [e, ← h.loaded j (f.small j m)] at size
      exact size.elim a b
  have none_ (k : Pubkey) : ∀ j ∈ ([] : List UInt64), k ≠ nameOf s arr j := fun _ m => absurd m List.not_mem_nil
  have pool : C P = B P := kept_of h.loaded h.stores pass (none_ P) (away h.keys (.inl mine.size))
  have apart (j : UInt64) (m : j ∈ bound) : E ≠ nameOf s arr j := by
    rcases f.known j m with q | g | q | q
    · exact h.apart j m q
    · exact fun e => ((h.mute j (f.low j m)).1 g).2 e.symm
    · rw [q]; exact far.vault
    · rw [q]; exact far.dex
  have held : C E = B E := kept_of h.loaded h.stores pass (none_ E) (away apart (.inr till.size))
  exact ⟨pool, held, fun k _ => moved_of h.loaded h.stores f.small pass clear still k fun ⟨_, m, _⟩ => absurd m List.not_mem_nil⟩

/-- So both are quiet steps. -/
theorem founding_quiet {n : Nat} {own bound js : List UInt64} (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Founding W P E B C room s t arr program n own bound js) : Quiet W P E B C := by
  obtain ⟨pool, held, moved⟩ := founding_kept far mine till h
  exact moved.quiet (by rw [pool]; exact mine) (by rw [pool]) (by rw [pool]) (by rw [pool]) (by rw [held]; exact till)
    (by rw [held]; exact UInt64.le_refl _) fun _ no => no.elim

/-- **`Identity` leaves every account as it is**, because an accepted one is given none. -/
theorem answering_same {input : UInt64} (h : Answering B C s t arr input) : C = B := by
  have none_ := (LpFounded.identity_ok h.run).1
  exact funext fun k => h.stores.rest k fun i li => absurd li (by rw [none_]; exact Nat.not_lt_zero _)

/-- **`AssertPortfolio` leaves every account as it is**, because it only reads. -/
theorem asserting_same (h : Asserting B C s t arr data) : C = B := funext fun k => by
  by_cases given : ∃ i : UInt64, i.toNat < 2 ∧ k = nameOf s arr i
  · obtain ⟨i, li, rfl⟩ := given
    rw [h.stores.given i li, LpFounded.asserting_same h.run, h.loaded i li]
  · exact h.stores.rest k fun i li e => given ⟨i, li, e⟩

/-! ### Instructions on another pool -/

theorem PoolHead.unmarked {F : Pubkey} {a : Stored} (h : PoolHead W F a) : ¬ Marked W a := fun m => by
  have k := h.2.2.1
  rcases m.2 with e | e <;> rw [e] at k <;> exact absurd k (by decide)

/-- An account that is neither the pool nor its release escrow. -/
def Off (P E : Pubkey) (s : SvmState) (arr j : UInt64) : Prop := P ≠ nameOf s arr j ∧ E ≠ nameOf s arr j

/-- An account of the Wrapper that has another length than a pool is neither, and so is one without data. -/
theorem off_of {n : Nat} (ne : W ≠ tokenProgram) (mine : PoolOf W E (B P)) (till : Till P (B E)) (l : Loaded B s arr n)
    {j : UInt64} (lj : j.toNat < n) (size : (image s (role s arr j)).size ≠ poolSize)
    (other : (image s (role s arr j)).owner = W ∨ (image s (role s arr j)).size = 0) : Off P E s arr j := by
  rw [l j lj] at size other
  refine ⟨fun e => size (e ▸ mine.size), fun e => ?_⟩
  rw [← e, till.owner, till.size] at other
  exact other.elim (fun q => ne q.symm) fun q => absurd q (by decide)

section
variable {Q : Pubkey} {n : Nat}

/-- The key that the record of `Q` holds at `o` is that of neither. -/
theorem Elsewhere.off (e : Elsewhere P E Q B s arr program n) (l : Loaded B s arr n) {p j o : UInt64} (lp : p.toNat < n)
    (pool : nameOf s arr p = Q) (size : (image s (role s arr p)).size = poolSize) (m : o ∈ Pool.releaseEscrow :: recorded)
    (k : nameOf s arr j = readPubkey s (role s arr p + 88 + o)) : Off P E s arr j := by
  have low : o.toNat ≤ 400 := (List.mem_cons.mp m).elim (fun q => by rw [q]; decide) recorded_low
  have z : poolSize.toNat = 640 := rfl
  have q : (B Q).name o = nameOf s arr j := by rw [← pool, ← l p lp, k]; exact image_name size (by omega) (by omega)
  have := e.names o m
  rw [q] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem Elsewhere.off_bound (e : Elsewhere P E Q B s arr program n) (far : Distinct P E) (l : Loaded B s arr n) {p j : UInt64}
    (lp : p.toNat < n) (pool : nameOf s arr p = Q) (size : (image s (role s arr p)).size = poolSize) (lj : j.toNat < n)
    (h : Bound s arr p j) : Off P E s arr j := by
  rcases h with (⟨o, q, a⟩ | a) | g
  · exact e.off l lp pool size (.tail _ q) a
  · unfold Off; rw [a]; exact ⟨far.pool, far.vault⟩
  · exact ⟨((e.mute j lj).1 g).1.symm, ((e.mute j lj).1 g).2.symm⟩

/-- Nor is an account of the Token program with one of these authorities. -/
theorem Elsewhere.off_purse (e : Elsewhere P E Q B s arr program n) (far : Distinct P E) (ne : W ≠ tokenProgram)
    (mine : PoolOf W E (B P)) (till : Till P (B E)) (l : Loaded B s arr n) {j : UInt64} (lj : j.toNat < n) {o : Pubkey}
    (h : Purse s (role s arr j) o) (person : Person s arr program n o) : Off P E s arr j :=
  ⟨fun q => ne (by rw [← mine.owner, q, ← l j lj]; exact h.1), purse_other l till lj h (person_other far e.mute person)⟩

/-- **One statement for all of them.** An instruction that writes only accounts that are neither the pool nor its release escrow,
    and in which no lot of the pool with shares and no record at an address of the pool is created or ends, is quiet for the pool.
    -/
theorem beside_quiet {own js : List UInt64} (mine : PoolOf W E (B P)) (till : Till P (B E)) (l : Loaded B s arr n)
    (st : Stores B s t arr n C) (small : ∀ j ∈ js, j.toNat < n) (pass : ∀ i : UInt64, i.toNat < n →
      (∀ j ∈ own, nameOf s arr i ≠ nameOf s arr j) → (∀ j ∈ js, nameOf s arr i ≠ nameOf s arr j) →
      image t (role s arr i) = image s (role s arr i))
    (clear : Unmarked W s s arr js) (still : Still W s t arr js) (off : ∀ j ∈ js, Off P E s arr j)
    (idle : ∀ j ∈ own, j.toNat < n ∧ Off P E s arr j ∧ (∀ n, Place W P n (nameOf s arr j) →
      ¬ Record W n (image s (role s arr j)) ∧ ¬ Record W n (image t (role s arr j))) ∧
      ¬ Live W P (image s (role s arr j)) ∧ ¬ Live W P (image t (role s arr j))) : Quiet W P E B C := by
  have pool : C P = B P := kept_of l st pass (fun j m => (idle j m).2.1.1) fun j m => (off j m).1
  have escrow : C E = B E := kept_of l st pass (fun j m => (idle j m).2.1.2) fun j m => (off j m).2
  refine (moved_of l st small pass clear still).quiet_at (pool ▸ mine) (by rw [pool]) (by rw [pool]) (by rw [pool])
    (escrow ▸ till) (by rw [escrow]; exact UInt64.le_refl _) ?_
  rintro k ⟨j, m, rfl⟩
  obtain ⟨lj, -, x⟩ := idle j m
  rw [← l j lj, st.given j lj]
  exact x

/-- Nothing is there that counts, before or after, if neither has a mark. -/
theorem none_marked {a b : Stored} {k : Pubkey} (x : ¬ Marked W a) (y : ¬ Marked W b) :
    (∀ n, Place W P n k → ¬ Record W n a ∧ ¬ Record W n b) ∧ ¬ Live W P a ∧ ¬ Live W P b :=
  ⟨fun _ _ => ⟨fun r => x r.marked, fun r => y r.marked⟩, fun q => x q.marked, fun q => y q.marked⟩

/-- A settlement in another pool. -/
theorem settling_beside (ne : W ≠ tokenProgram) (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Settling W Q B C room s t arr data program) (e : Elsewhere P E Q B s arr program 17)
    (token : (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram)
    (place : ¬ Place W P ((B Q).word Pool.lockEpoch) (nameOf s arr 15)) : Quiet W P E B C := by
  have i := h.run.input
  have p1 := i.acc 1 (by decide)
  obtain ⟨g, -, c, -, -⟩ := h.run.outcome
  obtain ⟨head, keys, pass⟩ := settling_passes h
  have written := (LpCohortSettled.settling_books h.run).1
  have atQ := h.loaded 1 (by decide)
  rw [h.pool] at atQ
  have q := pool_image c.settler.pool h.id
  have q' := head_kept q p1 head fun o l => keys o (by omega)
  have esc : nameOf s arr 14 = (B Q).name Pool.releaseEscrow := by
    rw [← atQ]; exact c.settler.escrow.trans q.2.2.2.symm
  have known := LpKeys.settle_bound i (by have := h.run.stack; omega) h.run.run
  have big : epochEndSize.toNat = 32 := rfl
  refine beside_quiet (own := [1, 15]) (js := [0, 3, 4, 7, 9, 14]) mine till h.loaded h.stores (LpTerminal.small rfl) pass
    (fun j m => ?_) h.still (fun j m => ?_) fun j m => ?_
  · by_cases z : j = 14
    · subst z; exact token_unmarked ne (by rw [h.loaded 14 (by decide), esc]; exact token)
    · exact h.clear j (drop_last m z)
  · by_cases z : j = 14
    · subst z; exact e.off h.loaded (by decide) h.pool q.2.1 (.head _) c.settler.escrow
    · have m := drop_last (xs := [0, 3, 4, 7, 9]) m z
      exact e.off_bound far h.loaded (by decide) h.pool q.2.1 (LpTerminal.small rfl j m) (known j m)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · refine ⟨by decide, ⟨by rw [h.pool]; exact e.ne.symm, fun z => ?_⟩, none_marked q.unmarked q'.unmarked⟩
      have o := till.owner
      rw [z, ← h.loaded 1 (by decide), q.1] at o
      exact ne o
    · have none : (image s (role s arr 15)).size = 0 := c.absent_.1
      refine ⟨by decide, off_of ne mine till h.loaded (by decide) (by rw [none]; decide) (.inr none), fun n p =>
        ⟨fun r => absurd (none.symm.trans r.size) (by decide), fun r => place ?_⟩,
        fun l => absurd (none.symm.trans l.size) (by decide), fun l => absurd (h.made.2.symm.trans l.size) (by decide)⟩
      have z := r.epoch
      rw [image_word h.made.2 (by decide) (by decide)] at z
      rw [← atQ, image_word q.2.1 (by decide) (by decide)]
      have same : s.readU64 (role s arr 1 + 88 + Pool.lockEpoch) = n := written.epoch_.symm.trans z
      rw [same]; exact p

/-- A collection from another pool. -/
theorem collecting_beside (ne : W ≠ tokenProgram) (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Collecting W Q B C room s t arr program) (e : Elsewhere P E Q B s arr program 8)
    (token : (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram) : Quiet W P E B C := by
  have i := h.input
  have p1 := i.acc 1 (by decide)
  obtain ⟨c, -⟩ := (LpCollected.collect_orders i h.own h.stack).2 () t h.run
  have atQ := h.loaded 1 (by decide)
  rw [h.pool] at atQ
  have q := pool_image c.pool h.id
  have esc : (image s (role s arr 4)).owner = tokenProgram := by
    rw [h.loaded 4 (by decide), show nameOf s arr 4 = (B Q).name Pool.releaseEscrow by
      rw [← atQ]; exact c.escrow.trans q.2.2.2.symm]
    exact token
  have apart : KeyApart s arr 1 [4, 5] := fun j m => names_differ h.loaded (by decide) (LpTerminal.small rfl j m) (by
    rw [q.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [esc]; exact ne
    · exact fun z => ne (z.trans c.dest.1))
  obtain ⟨head, keys, pass⟩ := collecting_passes h apart
  have q' := head_kept q p1 head fun o l => keys o (by omega)
  refine beside_quiet (own := [1, 2]) (js := [4, 5]) mine till h.loaded h.stores (LpTerminal.small rfl) pass (fun j m => ?_)
    h.still (fun j m => ?_) fun j m => ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;>
    rcases m with rfl | rfl
  · exact token_unmarked ne esc
  · exact token_unmarked ne c.dest.1
  · exact e.off h.loaded (by decide) h.pool q.2.1 (.head _) c.escrow
  · exact e.off_purse far ne mine till h.loaded (by decide) (.of c.dest) (.signs (j := 0) (by decide) c.signed)
  · refine ⟨by decide, ⟨by rw [h.pool]; exact e.ne.symm, fun z => ?_⟩, none_marked q.unmarked q'.unmarked⟩
    have o := till.owner
    rw [z, ← h.loaded 1 (by decide), q.1] at o
    exact ne o
  · have size : (image s (role s arr 2)).size = lotSize := c.lot.2.1
    have a2 : Account (role s arr 2) := i.acc 2 (by decide)
    have gone := image_empty (shut_size a2 fun y l => c.closed y (.inr ⟨l.1, by omega⟩))
    have after := empty_unmarked (W := W) gone.2
    refine ⟨by decide, off_of ne mine till h.loaded (by decide) (by rw [size]; decide) (.inl (c.lot.1.trans h.id)), fun n _ =>
      ⟨fun r => absurd (size.symm.trans r.size) (by decide), fun r => after r.marked⟩, fun l => e.ne ?_, fun l => after l.marked⟩
    exact h.pool.symm.trans (c.lot.2.2.2.2.1.trans ((image_name size (by decide) (by decide)).symm.trans l.pool))

/-- The execution of a redemption in another pool. A lot into which shares go names that pool. -/
theorem redeeming_beside {F : Pubkey} (ne : W ≠ tokenProgram) (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Redeeming W Q F B C room s t arr program count) (e : Elsewhere P E Q B s arr program 21) : Quiet W P E B C := by
  have i := h.run.entry.input
  have ends : LpRequestSteps.Checked s arr program count ∧ ∃ js, Touches room s t arr js := by
    have go := h.run.run
    rw [LpRequestSteps.request_split] at go
    obtain ⟨⟨way, r, clock, priced⟩, e, opened, -⟩ := bind_ok.mp go
    cases priced with
    | false =>
      obtain ⟨c, owed, -, r⟩ := h.run.unpriced ⟨way, r, clock, e, opened⟩
      exact ⟨c, _, returned_touches (fun q a => a.1) (fun j m => absurd m List.not_mem_nil) r⟩
    | true =>
      obtain ⟨c, g, _, _, _, _, _, -, -, -, -, ⟨-, -, r⟩ | ⟨-, -, -, x⟩⟩ := h.run.at_price ⟨way, r, clock, e, opened⟩
      · exact ⟨c, _, returned_touches (fun q a => a) (fun j m => m) r⟩
      · exact ⟨c, _, executed_touches x⟩
  obtain ⟨c, js, x⟩ := ends
  obtain ⟨inside, clear, pass⟩ := x.apart ne h
  have small : ∀ j ∈ js, j.toNat < 21 := fun j m => LpTerminal.small rfl j (inside j m)
  obtain ⟨owner, known⟩ := LpKeys.execute_bound i (by have := h.run.entry.stack; omega) h.run.entry.own h.run.run
  have q := pool_image c.accounts.pool h.id
  have q' := head_kept q (i.acc 1 (by decide)) x.head fun o l =>
    x.words o ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega)
  have ac (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := i.acc j l
  have asks : ¬ Marked W (image s (role s arr 14)) := request_unmarked c.request.mark
  have asked : ¬ Marked W (image t (role s arr 14)) := by
    rcases x.request with z | z
    · exact empty_unmarked (image_empty (shut_size (ac 14 (by decide)) fun y l => z y (.inr ⟨l.1, by omega⟩))).2
    · refine request_unmarked ?_
      have w := word_kept (o := 0) (i.acc 14 (by decide)) (by decide) fun q _ l => z q (by simpa using l)
      rw [UInt64.add_zero] at w
      exact w.trans c.request.mark
  have request : (14 : UInt64).toNat < 21 ∧ Off P E s arr 14 ∧ _ := ⟨by decide, off_of ne mine till h.loaded (by decide)
    (by rw [show (image s (role s arr 14)).size = requestSize from c.request.size]; decide) (.inl (c.request.owner.trans h.id)),
    none_marked (P := P) (k := nameOf s arr 14) asks asked⟩
  refine beside_quiet (own := [1, 14, 20]) mine till h.loaded h.stores small pass clear (fun j m => h.still j (inside j m))
    (fun j m => ?_) fun j m => ?_
  · rcases x.payees j m with k | ⟨-, _, u⟩
    · exact e.off_bound far h.loaded (by decide) h.pool q.2.1 (small j m) (known j k)
    · exact e.off_purse far ne mine till h.loaded (small j m) (.of u) owner
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · refine ⟨by decide, ⟨by rw [h.pool]; exact e.ne.symm, fun z => ?_⟩, none_marked q.unmarked q'.unmarked⟩
      have o := till.owner
      rw [z, ← h.loaded 1 (by decide), q.1] at o
      exact ne o
    · exact request
    · by_cases same : role s arr 20 = role s arr 14
      · unfold Off nameOf at request ⊢
        rw [same]; exact ⟨by decide, request.2⟩
      have r : LpRequestSteps.IsReserved s (role s arr 20) (role s arr 1) (role s arr 14 + 88) program := by
        by_cases k : s.readU8 (role s arr 14 + 88 + Req.kind) = 1 ∧ (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 4 = 0
        · exact (c.lotted k.1 k.2).2
        · exact absurd (h.run.entry.alone (by rw [c.plain k]; decide)) same
      have size : (image s (role s arr 20)).size = lotSize := r.size
      have a20 := ac 20 (by decide)
      have named : (image s (role s arr 20)).name Lot.pool = Q :=
        (image_name size (by decide) (by decide)).trans (r.pool_.symm.trans h.pool)
      refine ⟨by decide, off_of ne mine till h.loaded (by decide) (by rw [size]; decide) (.inl (r.owner.trans h.id)), fun n _ =>
        ⟨fun r => absurd (size.symm.trans r.size) (by decide), fun y => ?_⟩, fun l => e.ne (named.symm.trans l.pool), fun y => ?_⟩
      all_goals rcases x.lot with z | z | ⟨hd, keep⟩
      · exact same z
      · exact empty_unmarked (image_empty (shut_size a20 fun y l => z y (.inr ⟨l.1, by omega⟩))).2 y.marked
      · exact absurd (((heading_kept a20 hd).2.trans size).symm.trans y.size) (by decide)
      · exact same z
      · exact empty_unmarked (image_empty (shut_size a20 fun y l => z y (.inr ⟨l.1, by omega⟩))).2 y.marked
      · have size' := (heading_kept a20 hd).2.trans size
        have ls : lotSize.toNat = 104 := rfl
        have old {o : UInt64} (l : 24 ≤ o.toNat ∧ o.toNat + 8 ≤ 88) :
            (image t (role s arr 20)).word o = (image s (role s arr 20)).word o := by
          rw [image_word size' (by omega) (by omega), image_word size (by omega) (by omega)]
          exact word_kept a20 (by omega) fun q a b => keep q (by omega) (by omega) (by omega)
        have z : (image t (role s arr 20)).name Lot.pool = Q := by
          unfold Stored.name at named ⊢
          rwa [old (by decide), old (by decide), old (by decide), old (by decide)]
        exact e.ne (z.symm.trans y.pool)

/-- One of the nine instructions that pass by the locked shares, on another pool. -/
theorem passing_beside {F : Pubkey} {p : UInt64} {own bound js : List UInt64} (ne : W ≠ tokenProgram) (far : Distinct P E)
    (mine : PoolOf W E (B P)) (till : Till P (B E)) (h : Passing W Q F B C room s t arr program n p own bound js)
    (e : Elsewhere P E Q B s arr program n) : Quiet W P E B C := by
  obtain ⟨js', sub, l⟩ := LpLeaving.accepted_leaves h.run h.input h.near h.stack h.spaced h.lens h.keys
  have ac (j : UInt64) (m : j.toNat < n) : Account (role s arr j) := h.input.acc j m
  have q := pool_image l.pool h.id
  have q' := head_kept q (ac p l.place) l.passes.head fun o r => l.passes.words o (.inl (by omega))
  refine beside_quiet (own := p :: own) (js := js') mine till h.loaded h.stores (fun j m => (l.named j m).1)
    (fun i li x y => image_same (l.passes.spares i li (x p (.head _)) (fun j m => x j (.tail _ m)) y) (ac i li))
    (fun j m => ?_) (fun j m => h.still j (sub j m)) (fun j m => ?_) fun j m => ?_
  · rcases (l.named j m).2 with ⟨k, b, lk, z⟩ | ⟨_, -, z⟩
    · rw [h.loaded j (l.named j m).1, z, ← h.loaded k lk]; exact h.clear k b
    · exact token_unmarked ne z.1
  · obtain ⟨lj, ⟨k, b, lk, z⟩ | ⟨_, o, z⟩⟩ := l.named j m
    · unfold Off; rw [z]; exact e.off_bound far h.loaded l.place h.pool q.2.1 lk (l.known k b)
    · exact e.off_purse far ne mine till h.loaded lj z o
  · rcases List.mem_cons.mp m with rfl | m
    · refine ⟨l.place, ⟨by rw [h.pool]; exact e.ne.symm, fun z => ?_⟩, none_marked q.unmarked q'.unmarked⟩
      have o := till.owner
      rw [z, ← h.loaded j l.place, q.1] at o
      exact ne o
    · obtain ⟨lj, idle, shut⟩ := l.idle j m
      have x := idle.elim (idle_image (W := W) (P := P)) (unused_image (W := W) (P := P))
      have y : (∀ n, ¬ Record W n (image t (role s arr j))) ∧ ¬ Live W P (image t (role s arr j)) := by
        rcases shut with shut | mark | lot
        · have z := empty_unmarked (W := W) (image_empty (shut_size (ac j lj) fun y q => shut y (.inr ⟨q.1, by omega⟩))).2
          exact ⟨fun _ r => z r.marked, fun r => z r.marked⟩
        · exact ⟨fun _ r => request_unmarked mark r.marked, fun r => request_unmarked mark r.marked⟩
        · exact reserved_image lot
      refine ⟨lj, ?_, fun n _ => ⟨x.1 n, y.1 n⟩, x.2, y.2⟩
      rcases idle with z | z
      · refine ⟨fun u => ?_, fun u => ?_⟩
        · have w := mine
          rw [u, ← h.loaded j lj] at w
          have m := (image_mark w.size (by decide)).symm.trans w.mark
          rcases z.2 with r | ⟨-, r, -⟩ <;> exact absurd (r.symm.trans m) (by decide)
        · have w := till.owner
          rw [u, ← h.loaded j lj, show (image s (role s arr j)).owner = W from z.1.trans h.id] at w
          exact ne w
      · exact off_of ne mine till h.loaded lj (by rw [show (image s (role s arr j)).size = 0 from z.1]; decide) (.inr z.1)

/-- **An instruction on another pool is quiet.** -/
theorem another_quiet (ne : W ≠ tokenProgram) (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Another W P E B C) : Quiet W P E B C := by
  cases h with
  | settled x e token place => exact settling_beside ne far mine till x e token place
  | collected x e token => exact collecting_beside ne far mine till x e token
  | redeemed x e => exact redeeming_beside ne far mine till x e
  | passed x e => exact passing_beside ne far mine till x e
end
end

end PerpUpG0004.LpHistory
