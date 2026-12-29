/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Every step of a history is quiet (`LpStored.Quiet`): the nine instructions of `LpLeaving.Accepted` on this pool and on another,
  `Graduate`, `ReserveMarket`, `Identity`, `AssertPortfolio`, and what other programs do.
-/
import PerpUpG0004.LpHistorySteps

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.LpAccounts (role nameOf held)
open PerpUpG0004.LpStored
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpPassing (Purse)
open PerpUpG0004.LpKeys (Bound Person)

section
variable {W P E : Pubkey} {B C : Bank} {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64}

/-! ### On this pool -/

/-- **The nine instructions are quiet.** One proof serves all of them: what they write is the pool's other words, a request that they
    create or close, and accounts of other programs that are not the release escrow, so that this stays as it is. -/
theorem passing_quiet {n : Nat} {p : UInt64} {own bound js : List UInt64} (ne : W ≠ tokenProgram)
    (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Passing W P E B C room s t arr program n p own bound js) :
    Quiet W P E B C ∧ C E = B E := by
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
  have apart (j : UInt64) (m : j ∈ js') : E ≠ nameOf s arr j := by
    obtain ⟨lj, ⟨k, b, lk, e⟩ | ⟨_, o, q⟩⟩ := l.named j m
    · rw [e]; exact bound_other far h.mute mine lk (l.known k b)
    · exact purse_other h.loaded till lj q (person_other far h.mute o)
  have held : C E = B E := kept_of h.loaded h.stores pass (fun j m e => foreign j m (by
    rw [h.loaded j (small j m), ← e]; exact till.owner)) apart
  have w {o : UInt64} (q : o.toNat + 8 ≤ 640) (k : LpPassing.Kept o) : (C P).word o = (B P).word o := by
    rw [nowP, ← atP, pool_word pool q, pool_word mine q]; exact l.passes.words o k
  refine ⟨⟨nowP ▸ pool, fun o m => ?_, fun o m => ?_, held ▸ till, by rw [held]; exact UInt64.le_refl _⟩, held⟩
  · rw [nowP, ← atP]
    exact name_kept mine.size a l.passes.head (fun o q => l.passes.words o (.inl (by omega))) (recorded_low m)
  · simp only [reserved, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> exact w (by decide) (by unfold LpPassing.Kept; decide)

/-- **A `Graduate` and a `ReserveMarket` leave an existing pool and its release escrow as they are**: owner, length and data. At the
    entry what they create has no data, so it is neither the pool nor its release escrow, and the reserved market and the curve are
    told apart by their length. -/
theorem founding_kept {n : Nat} {own bound js : List UInt64} (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Founding W P E B C room s t arr program n own bound js) :
    C P = B P ∧ C E = B E := by
  have f := LpFounded.accepted_founds h.run h.spaced h.lens
  have pass (i : UInt64) (li : i.toNat < n) (_ : ∀ j ∈ ([] : List UInt64), nameOf s arr i ≠ nameOf s arr j)
      (y : ∀ j ∈ own ++ js, nameOf s arr i ≠ nameOf s arr j) : image t (role s arr i) = image s (role s arr i) :=
    image_same (f.spares i li y) (f.input.acc i li)
  have away {k : Pubkey} (bound_ : ∀ j ∈ bound, k ≠ nameOf s arr j) (size : (B k).size = poolSize ∨ (B k).size = tokenSize) :
      ∀ j ∈ own ++ js, k ≠ nameOf s arr j := fun j m => by
    rcases f.blank j m with b | ⟨a, b⟩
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
  exact ⟨pool, held⟩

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

/-- **`RefreshIfStale` leaves an existing pool and its release escrow as they are**: the only account that its call may write is a
    market of Core, which has another length than both. -/
theorem refreshing_kept (mine : PoolOf W E (B P)) (till : Till P (B E)) (h : Refreshing B C room s t arr) :
    C P = B P ∧ C E = B E := by
  obtain ⟨found, same⟩ := LpRefreshed.refresh_spares h.run h.input h.stack h.spaced h.lens
  have size : (B (nameOf s arr 0)).size = marketSize := by rw [← h.loaded 0 (by decide)]; exact found.size
  have pass (i : UInt64) (li : i.toNat < 5) (_ : ∀ j ∈ ([] : List UInt64), nameOf s arr i ≠ nameOf s arr j)
      (y : ∀ j ∈ [(0 : UInt64)], nameOf s arr i ≠ nameOf s arr j) : image t (role s arr i) = image s (role s arr i) :=
    image_same (same i li (y 0 (.head _))) (h.input.acc i li)
  have away {k : Pubkey} (q : (B k).size = poolSize ∨ (B k).size = tokenSize) : ∀ j ∈ [(0 : UInt64)], k ≠ nameOf s arr j := fun j m => by
    obtain rfl := List.mem_singleton.mp m
    intro e
    rw [e, size] at q
    exact q.elim (fun z => absurd z (by decide)) fun z => absurd z (by decide)
  exact ⟨kept_of h.loaded h.stores pass (fun _ m => absurd m List.not_mem_nil) (away (.inl mine.size)),
    kept_of h.loaded h.stores pass (fun _ m => absurd m List.not_mem_nil) (away (.inr till.size))⟩

/-! ### On another pool -/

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

/-- **An instruction on another pool leaves this pool and its release escrow as they are.** -/
theorem passing_beside {F : Pubkey} {p : UInt64} {own bound js : List UInt64} (ne : W ≠ tokenProgram) (far : Distinct P E)
    (mine : PoolOf W E (B P)) (till : Till P (B E)) (h : Passing W Q F B C room s t arr program n p own bound js)
    (e : Elsewhere P E Q B s arr program n) : C P = B P ∧ C E = B E := by
  obtain ⟨js', sub, l⟩ := LpLeaving.accepted_leaves h.run h.input h.near h.stack h.spaced h.lens h.keys
  have ac (j : UInt64) (m : j.toNat < n) : Account (role s arr j) := h.input.acc j m
  have q := pool_image l.pool h.id
  have pass (i : UInt64) (li : i.toNat < n) (x : ∀ j ∈ p :: own, nameOf s arr i ≠ nameOf s arr j)
      (y : ∀ j ∈ js', nameOf s arr i ≠ nameOf s arr j) : image t (role s arr i) = image s (role s arr i) :=
    image_same (l.passes.spares i li (x p (.head _)) (fun j m => x j (.tail _ m)) y) (ac i li)
  have off (j : UInt64) (m : j ∈ js') : Off P E s arr j := by
    obtain ⟨lj, ⟨k, b, lk, z⟩ | ⟨_, o, z⟩⟩ := l.named j m
    · unfold Off; rw [z]; exact e.off_bound far h.loaded l.place h.pool q.2.1 lk (l.known k b)
    · exact e.off_purse far ne mine till h.loaded lj z o
  have closed (j : UInt64) (m : j ∈ p :: own) : Off P E s arr j := by
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨by rw [h.pool]; exact e.ne.symm, fun z => ?_⟩
      have o := till.owner
      rw [z, ← h.loaded j l.place, q.1] at o
      exact ne o
    · obtain ⟨lj, idle, -⟩ := l.idle j m
      rcases idle with z | z
      · refine ⟨fun u => ?_, fun u => ?_⟩
        · have w := mine
          rw [u, ← h.loaded j lj] at w
          have m := (image_mark w.size (by decide)).symm.trans w.mark
          exact absurd (z.2.symm.trans m) (by decide)
        · have w := till.owner
          rw [u, ← h.loaded j lj, show (image s (role s arr j)).owner = W from z.1.trans h.id] at w
          exact ne w
      · exact off_of ne mine till h.loaded lj (by rw [show (image s (role s arr j)).size = 0 from z.1]; decide) (.inr z.1)
  exact ⟨kept_of h.loaded h.stores pass (fun j m => (closed j m).1) fun j m => (off j m).1,
    kept_of h.loaded h.stores pass (fun j m => (closed j m).2) fun j m => (off j m).2⟩
end

/-! ### Any step -/

/-- **Every step is quiet.** -/
theorem step_quiet (ne : W ≠ tokenProgram) (far : Distinct P E) (mine : PoolOf W E (B P)) (till : Till P (B E))
    (h : Step W P E B C) : Quiet W P E B C := by
  cases h with
  | foreign x => exact foreign_quiet mine x
  | passed x => exact (passing_quiet ne far mine till x).1
  | founded x => obtain ⟨p, e⟩ := founding_kept far mine till x; exact .same mine till p e
  | answered x => exact .same mine till (by rw [answering_same x]) (by rw [answering_same x])
  | asserted x => exact .same mine till (by rw [asserting_same x]) (by rw [asserting_same x])
  | refreshed x => obtain ⟨p, e⟩ := refreshing_kept mine till x; exact .same mine till p e
  | another x e => obtain ⟨p, e⟩ := passing_beside ne far mine till x e; exact .same mine till p e
end

end PerpUpG0004.LpHistory
