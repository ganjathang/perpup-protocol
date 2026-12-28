/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The time before a pool: from accounts of which the Wrapper owns none, through any number of steps on other pools and of other
  programs, no lot of the pool with shares and no record of an epoch at one of its addresses comes to be (`before_clean`).
-/
import PerpUpG0004.LpHistory

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.LpCollected (role held)
open PerpUpG0004.LpAddress (Place)
open PerpUpG0004.LpBank
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Fair Slots)

/-- What `Fresh` says of lots and records: no lot of the pool `P` holds shares, and no record of an epoch stands at an address that
    the epoch has for `P`. -/
structure Clean (W P : Pubkey) (B : Bank) : Prop where
  lots : ∀ k, ¬ Live W P (B k)
  records : ∀ n k, Place W P n k → ¬ Record W n (B k)

/-- What other programs do, as far as it matters here: the two parts of `Foreign` that name neither a pool nor an escrow. -/
structure Outside (W : Pubkey) (B C : Bank) : Prop where
  kept : ∀ k, (B k).owner = W → C k = B k
  gained : ∀ k, (B k).owner ≠ W → (C k).owner = W → ∀ o, (C k).word o = 0

/-- An accepted run of `Graduate` or `ReserveMarket`, for any pool: the premises of `Founding` that name no pool that is there
    already. -/
structure Establishing (W : Pubkey) (B C : Bank) (room : UInt64 → Nat) (s t : SvmState) (arr program : UInt64) (n : Nat)
    (own bound js : List UInt64) : Prop where
  run : LpFounded.Accepted s t arr program n own bound js
  spaced : Spaced room s arr n
  lens : Lengths room s arr n
  loaded : Loaded B s arr n
  stores : Stores B s t arr n C
  clear : Unmarked W s s arr bound
  fair : ∀ j ∈ js, Fair W (Slots s arr n) s (role s arr j)

/-- One step before the first instruction on the pool `P`, from the stored accounts `B` to `C`. An instruction that works on a pool
    `Q` carries the premises that it has as a step of the history of `Q`. The execution of a redemption also has `other`: once `P` is
    there, `Q` is not `P`. While `P` is not there this need not be said, because an accepted execution finds the record of a pool at
    `Q`. The `Graduate` that creates `P` is `established`, as is every other. -/
inductive Prior (W P : Pubkey) (B C : Bank) : Prop where
  | outside : Outside W B C → Prior W P B C
  /-- As in `Another.settled`, the new record is not at the address that the same epoch has for `P`: a premise about two derived
      addresses whose seeds differ in the key of the pool. -/
  | settled {Q : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64} :
      Settling W Q B C room s t arr data program → (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram →
      ¬ Place W P ((B Q).word Pool.lockEpoch) (nameOf s arr 15) → Prior W P B C
  | collected {Q : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} :
      Collecting W Q B C room s t arr program → (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram → Prior W P B C
  | redeemed {Q F : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr program count : UInt64} :
      Redeeming W Q F B C room s t arr program count → (other : (B P).word 0 = poolMagic → Q ≠ P) → Prior W P B C
  | passed {Q F : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr program p : UInt64} {n : Nat}
      {own bound js : List UInt64} : Passing W Q F B C room s t arr program n p own bound js → Prior W P B C
  | established {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} {n : Nat} {own bound js : List UInt64} :
      Establishing W B C room s t arr program n own bound js → Prior W P B C
  | answered {s t : SvmState} {arr input : UInt64} : Answering B C s t arr input → Prior W P B C
  | asserted {s t : SvmState} {arr data : UInt64} : Asserting B C s t arr data → Prior W P B C

/-- Any number of such steps, in any order, from accounts of which the Wrapper owns none, as when it is deployed. -/
inductive Before (W P : Pubkey) : Bank → Prop where
  | start {B : Bank} : (∀ k, (B k).owner ≠ W) → Before W P B
  | step {B C : Bank} : Before W P B → Prior W P B C → Before W P C

section
variable {W P : Pubkey} {B C : Bank} {X : Pubkey → Prop} {room : UInt64 → Nat} {s t : SvmState}
  {arr data program count : UInt64}

/-- Where the accounts that a step marks or changes are neither a lot of `P` with shares nor a record at an address of `P`, none
    comes to be. -/
theorem moved_clean (m : Moved W X B C) (h : Clean W P B)
    (x : ∀ k, X k → (∀ n, Place W P n k → ¬ Record W n (C k)) ∧ ¬ Live W P (C k)) : Clean W P C where
  lots := fun k l => by
    by_cases q : X k
    · exact (x k q).2 l
    · exact h.lots k (m.back q l.marked ▸ l)
  records := fun n k p r => by
    by_cases q : X k
    · exact (x k q).1 n p r
    · exact h.records n k p (m.back q r.marked ▸ r)

theorem unmarked_clean {a : Stored} (h : ¬ Marked W a) {k : Pubkey} :
    (∀ n, Place W P n k → ¬ Record W n a) ∧ ¬ Live W P a :=
  ⟨fun _ _ r => h r.marked, fun l => h l.marked⟩

/-- **Other programs** make neither. -/
theorem outside_clean (h : Outside W B C) (c : Clean W P B) : Clean W P C := by
  have m : Moved W (fun _ => False) B C := fun k _ => by
    refine ⟨fun m => h.kept k m.1, fun no m => ?_⟩
    by_cases o : (B k).owner = W
    · exact no (h.kept k o ▸ m)
    · exact empty_unmarked (h.gained k o m.1 0) m
  exact moved_clean m c fun _ no => no.elim

/-- **A settlement** makes one record, at the address of its own pool. -/
theorem settled_clean {Q : Pubkey} (ne : W ≠ tokenProgram) (h : Settling W Q B C room s t arr data program)
    (token : (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram)
    (place : ¬ Place W P ((B Q).word Pool.lockEpoch) (nameOf s arr 15)) (z : Clean W P B) : Clean W P C := by
  have i := h.run.input
  obtain ⟨g, -, c, -, -⟩ := h.run.outcome
  obtain ⟨head, keys, pass⟩ := settling_passes h
  have written := (LpCohortSettled.settling_books h.run).1
  have atQ := h.loaded 1 (by decide)
  rw [h.pool] at atQ
  have q := pool_image c.settler.pool h.id
  have q' := head_kept q (i.acc 1 (by decide)) head fun o l => keys o (by omega)
  have esc : nameOf s arr 14 = (B Q).name Pool.releaseEscrow := by
    rw [← atQ]; exact c.settler.escrow.trans q.2.2.2.symm
  have clear : Unmarked W s s arr [0, 3, 4, 7, 9, 14] := fun j m => by
    by_cases e : j = 14
    · subst e; exact token_unmarked ne (by rw [h.loaded 14 (by decide), esc]; exact token)
    · exact h.clear j (drop_last (xs := [0, 3, 4, 7, 9]) m e)
  refine moved_clean (moved_of (own := [1, 15]) h.loaded h.stores (LpTerminal.small rfl) pass clear h.still) z ?_
  rintro k ⟨j, m, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · rw [h.stores.given 1 (by decide)]; exact unmarked_clean q'.unmarked
  · rw [h.stores.given 15 (by decide)]
    refine ⟨fun n p r => place ?_, fun l => absurd (h.made.2.symm.trans l.size) (by decide)⟩
    have big : epochEndSize.toNat = 32 := rfl
    have e := r.epoch
    rw [image_word h.made.2 (by decide) (by decide)] at e
    rw [← atQ, image_word q.2.1 (by decide) (by decide)]
    have same : s.readU64 (role s arr 1 + 88 + Pool.lockEpoch) = n := written.epoch_.symm.trans e
    rw [same]; exact p

/-- **A collection** closes a lot. -/
theorem collected_clean {Q : Pubkey} (ne : W ≠ tokenProgram) (h : Collecting W Q B C room s t arr program)
    (token : (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram) (z : Clean W P B) : Clean W P C := by
  have i := h.input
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
    · exact fun e => ne (e.trans c.dest.1))
  obtain ⟨head, keys, pass⟩ := collecting_passes h apart
  have q' := head_kept q (i.acc 1 (by decide)) head fun o l => keys o (by omega)
  have clear : Unmarked W s s arr [4, 5] := fun j m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact token_unmarked ne esc
    · exact token_unmarked ne c.dest.1
  refine moved_clean (moved_of (own := [1, 2]) h.loaded h.stores (LpTerminal.small rfl) pass clear h.still) z ?_
  rintro k ⟨j, m, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · rw [h.stores.given 1 (by decide)]; exact unmarked_clean q'.unmarked
  · rw [h.stores.given 2 (by decide)]
    have a2 : Account (role s arr 2) := i.acc 2 (by decide)
    exact unmarked_clean (empty_unmarked (image_empty (shut_size a2 fun y l => c.closed y (.inr ⟨l.1, by omega⟩))).2)

/-- **The execution of a redemption** puts shares only into a lot that names its own pool, and that is not `P`. -/
theorem redeemed_clean {Q F : Pubkey} (ne : W ≠ tokenProgram) (h : Redeeming W Q F B C room s t arr program count)
    (other : (B P).word 0 = poolMagic → Q ≠ P) (z : Clean W P B) : Clean W P C := by
  have i := h.run.entry.input
  obtain ⟨c, js, x⟩ : LpRequestSteps.Checked s arr program count ∧ ∃ js, Touches room s t arr js := by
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
  obtain ⟨inside, clear, pass⟩ := x.apart ne h
  have small : ∀ j ∈ js, j.toNat < 21 := fun j m => LpTerminal.small rfl j (inside j m)
  have atQ := h.loaded 1 (by decide)
  rw [h.pool] at atQ
  have q := pool_image c.accounts.pool h.id
  have q' := head_kept q (i.acc 1 (by decide)) x.head fun o l =>
    x.words o ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega)
  have far : Q ≠ P := fun e => other (by rw [← e, ← atQ]; exact q.2.2.1) e
  have ac (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := i.acc j l
  have asked : ¬ Marked W (image t (role s arr 14)) := by
    rcases x.request with y | y
    · exact empty_unmarked (image_empty (shut_size (ac 14 (by decide)) fun u l => y u (.inr ⟨l.1, by omega⟩))).2
    · refine request_unmarked ?_
      have w := word_kept (o := 0) (i.acc 14 (by decide)) (by decide) fun u _ l => y u (by simpa using l)
      rw [UInt64.add_zero] at w
      exact w.trans c.request.mark
  refine moved_clean (moved_of (own := [1, 14, 20]) h.loaded h.stores small pass clear (x.still ne h c)) z ?_
  rintro k ⟨j, m, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · rw [h.stores.given 1 (by decide)]; exact unmarked_clean q'.unmarked
  · rw [h.stores.given 14 (by decide)]; exact unmarked_clean asked
  · rw [h.stores.given 20 (by decide)]
    by_cases same : role s arr 20 = role s arr 14
    · rw [same]; exact unmarked_clean asked
    have r : LpRequestSteps.IsReserved s (role s arr 20) (role s arr 1) (role s arr 14 + 88) program := by
      by_cases k : s.readU8 (role s arr 14 + 88 + Req.kind) = 1 ∧ (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 4 = 0
      · exact (c.lotted k.1 k.2).2
      · exact absurd (h.run.entry.alone (by rw [c.plain k]; decide)) same
    have size : (image s (role s arr 20)).size = lotSize := r.size
    have a20 := ac 20 (by decide)
    have named : (image s (role s arr 20)).name Lot.pool = Q :=
      (image_name size (by decide) (by decide)).trans (r.pool_.symm.trans h.pool)
    rcases x.lot with y | y | ⟨hd, keep⟩
    · exact absurd y same
    · exact unmarked_clean (empty_unmarked (image_empty (shut_size a20 fun u l => y u (.inr ⟨l.1, by omega⟩))).2)
    · have size' := (heading_kept a20 hd).2.trans size
      have ls : lotSize.toNat = 104 := rfl
      have old {o : UInt64} (l : 24 ≤ o.toNat ∧ o.toNat + 8 ≤ 88) :
          (image t (role s arr 20)).word o = (image s (role s arr 20)).word o := by
        rw [image_word size' (by omega) (by omega), image_word size (by omega) (by omega)]
        exact word_kept a20 (by omega) fun u a b => keep u (by omega) (by omega) (by omega)
      have now : (image t (role s arr 20)).name Lot.pool = Q := by
        unfold Stored.name at named ⊢
        rwa [old (by decide), old (by decide), old (by decide), old (by decide)]
      exact ⟨fun n _ v => absurd (size'.symm.trans v.size) (by decide), fun v => far (now.symm.trans v.pool)⟩

/-- **The nine instructions that pass by the locked shares** make neither, on whatever pool: what they create or close is no record
    and holds no shares. -/
theorem passed_clean {Q F : Pubkey} {n : Nat} {p : UInt64} {own bound js : List UInt64} (ne : W ≠ tokenProgram)
    (h : Passing W Q F B C room s t arr program n p own bound js) (z : Clean W P B) : Clean W P C := by
  obtain ⟨js', sub, l⟩ := LpLeaving.accepted_leaves h.run h.input h.near h.stack h.spaced h.lens h.keys
  have ac (j : UInt64) (m : j.toNat < n) : Account (role s arr j) := h.input.acc j m
  have q' := head_kept (pool_image l.pool h.id) (ac p l.place) l.passes.head fun o r => l.passes.words o (.inl (by omega))
  have clear : Unmarked W s s arr js' := fun j m => by
    rcases (l.named j m).2 with ⟨k, b, lk, e⟩ | ⟨_, -, e⟩
    · rw [h.loaded j (l.named j m).1, e, ← h.loaded k lk]; exact h.clear k b
    · exact token_unmarked ne e.1
  refine moved_clean (moved_of (own := p :: own) h.loaded h.stores (fun j m => (l.named j m).1)
    (fun i li x y => image_same (l.passes.spares i li (x p (.head _)) (fun j m => x j (.tail _ m)) y) (ac i li))
    clear (passing_still h sub l)) z ?_
  rintro k ⟨j, m, rfl⟩
  rcases List.mem_cons.mp m with rfl | m
  · rw [h.stores.given j l.place]; exact unmarked_clean q'.unmarked
  · obtain ⟨lj, -, shut⟩ := l.idle j m
    rw [h.stores.given j lj]
    rcases shut with shut | mark | lot
    · exact unmarked_clean (empty_unmarked (image_empty (shut_size (ac j lj) fun y q => shut y (.inr ⟨q.1, by omega⟩))).2)
    · exact unmarked_clean (request_unmarked mark)
    · exact ⟨fun n _ => (reserved_image (W := W) (P := P) lot).1 n, (reserved_image lot).2⟩

/-- **`Graduate` and `ReserveMarket`** make neither, not even for the pool that is created. -/
theorem established_clean {n : Nat} {own bound js : List UInt64} (h : Establishing W B C room s t arr program n own bound js)
    (z : Clean W P B) : Clean W P C := by
  have f := LpFounded.accepted_founds h.run h.spaced h.lens
  have clear : Unmarked W s s arr (own ++ js) := fun j m => by
    rcases f.blank j m with b | ⟨-, -, empty | ⟨a, b⟩⟩
    · exact h.clear j b
    · exact empty_unmarked (image_empty empty).2
    · exact first_unmarked a b
  have still : Still W s t arr (own ++ js) := fun j m x => by
    rcases List.mem_append.mp m with m | m
    · exact first_unmarked (by rw [f.born j m]; decide) (by rw [f.born j m]; decide)
    · exact plain_unmarked.mp (f.plain W _ ⟨j, f.small j (List.mem_append_right _ m), rfl⟩ (h.fair j m) (plain_unmarked.mpr x))
  exact moved_clean (moved_of (own := []) h.loaded h.stores f.small
    (fun i li _ y => image_same (f.spares i li y) (f.input.acc i li)) clear still) z fun _ ⟨_, m, _⟩ =>
      absurd m List.not_mem_nil

/-- **Before the first redemption or settlement on a pool there is no lot of it that holds shares, and no record at an address of it.** The
    history starts where the Wrapper owns no account; the pool may come to be on the way. -/
theorem before_clean (ne : W ≠ tokenProgram) (h : Before W P B) : Clean W P B := by
  induction h with
  | start none => exact ⟨fun k l => none k l.owner, fun _ k _ r => none k r.owner⟩
  | step _ x z =>
    cases x with
    | outside x => exact outside_clean x z
    | settled x token place => exact settled_clean ne x token place z
    | collected x token => exact collected_clean ne x token z
    | redeemed x other => exact redeemed_clean ne x other z
    | passed x => exact passed_clean ne x z
    | established x => exact established_clean x z
    | answered x => rw [answering_same x]; exact z
    | asserted x => rw [asserting_same x]; exact z

/-- What a founding asks of a pool that is there already is more than what is asked here. -/
theorem Founding.establishes {E : Pubkey} {n : Nat} {own bound js : List UInt64}
    (h : Founding W P E B C room s t arr program n own bound js) : Establishing W B C room s t arr program n own bound js :=
  ⟨h.run, h.spaced, h.lens, h.loaded, h.stores, h.clear, h.fair⟩
end

end PerpUpG0004.LpHistory
