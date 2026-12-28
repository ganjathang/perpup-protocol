/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The steps of a pool's history (LpHistory.lean): each is an accepted run of a proved instruction, or something that other
  programs do between the instructions. What the runtime and the called programs guarantee is written into the steps, one field
  each, with its source. The section before them has what the proofs about the steps share: how the stored accounts and the
  accounts of a run belong together, and who signs.
-/
import PerpUpG0004.LpBank
import PerpUpG0004.LpStart
import PerpUpG0004.LpRequested
import PerpUpG0004.LpLeaving
import PerpUpG0004.LpFounded
import PerpUpG0004.LpFair

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.LpCollected (role held)
open PerpUpG0004.LpAddress (Place)
open PerpUpG0004.LpBank
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Slots Plain LockMark)
open PerpUpG0004.LpTargets (Fair harmless_of_fair guarded_input through)
open PerpUpG0004.LpFair
open PerpUpG0004.LpRedeemed (Heading)
open PerpUpG0004.LpPassing (Purse treasury)
open PerpUpG0004.LpKeys (Bound Person)

/-! ### Between the stored accounts and a run -/

/-- An instruction begins with the accounts as they are stored: each of its `n` positions holds the account of its key. This is
    what the runtime does when it loads them. -/
def Loaded (B : Bank) (s : SvmState) (arr : UInt64) (n : Nat) : Prop :=
  ∀ i : UInt64, i.toNat < n → image s (role s arr i) = B (nameOf s arr i)

/-- After an accepted instruction its accounts are stored as the run left them, and every other account is as it was. This is
    what the runtime does at the end. -/
structure Stores (B : Bank) (s t : SvmState) (arr : UInt64) (n : Nat) (C : Bank) : Prop where
  given : ∀ i : UInt64, i.toNat < n → C (nameOf s arr i) = image t (role s arr i)
  rest : ∀ k, (∀ i : UInt64, i.toNat < n → k ≠ nameOf s arr i) → C k = B k

/-- The accounts at the positions `js` have in `u` no mark of a lot or of an epoch record. The steps assume it at the entry for
    accounts of other programs that the program does not check for it. For the market the reason has three cases. As long as it is
    there, it belongs to Core. Once Core has closed it, its address has no data. And what may be created there again is a
    market. That no lot and no record is created at this address rests on the tags: the seeds of a market, a lot and a record
    begin with different ones, so two of them are one address only if two derived addresses coincide. -/
def Unmarked (W : Pubkey) (s u : SvmState) (arr : UInt64) (js : List UInt64) : Prop :=
  ∀ j ∈ js, ¬ Marked W (image u (role s arr j))

/-- An account at one of the positions `js` that has no such mark at the entry has none at the exit. It is proved for the
    positions that each step lists (`Settling.still`, `Collecting.still`, `Touches.still`, `passing_still`, `Founding.still`), under
    the premise `Fair` about the called programs. It does not hold for every account that a call may write: the address of a new
    epoch record, request, lot or pool is given to the System program as writable too, gets its mark from the Wrapper in the same
    run, and is not in the list. -/
def Still (W : Pubkey) (s t : SvmState) (arr : UInt64) (js : List UInt64) : Prop :=
  ∀ j ∈ js, ¬ Marked W (image s (role s arr j)) → ¬ Marked W (image t (role s arr j))

section
variable {W : Pubkey} {B C : Bank} {s t : SvmState} {arr : UInt64} {n : Nat}

/-- In a run and as stored, no mark of a lot or of an epoch record is the same. -/
theorem plain_unmarked {x : UInt64} : Plain W s x ↔ ¬ Marked W (image s x) := by
  have first : (image s x).word 0 = if 8 ≤ (s.readU64 (x + 80)).toNat then s.readU64 (x + 88) else 0 := by
    unfold image
    dsimp only
    rw [UInt64.add_zero]
    simp
  unfold Plain Marked LockMark
  rw [first]
  constructor
  · rintro h ⟨a, b⟩
    split at b
    · rename_i l; exact h a l b
    · exact absurd b (by decide)
  · intro h a l b
    rw [ite_eq_left l] at h
    exact h ⟨a, b⟩

/-- An instruction that leaves every account but those at `own` and `js`, and puts no mark on those at `js`. -/
theorem moved_of (l : Loaded B s arr n) (st : Stores B s t arr n C) {own js : List UInt64} (small : ∀ j ∈ js, j.toNat < n)
    (same : ∀ i : UInt64, i.toNat < n → (∀ j ∈ own, nameOf s arr i ≠ nameOf s arr j) →
      (∀ j ∈ js, nameOf s arr i ≠ nameOf s arr j) → image t (role s arr i) = image s (role s arr i))
    (clear : Unmarked W s s arr js) (still : Still W s t arr js) :
    Moved W (fun k => ∃ j ∈ own, k = nameOf s arr j) B C := fun k x => by
  by_cases given : ∃ i : UInt64, i.toNat < n ∧ k = nameOf s arr i
  · obtain ⟨i, li, rfl⟩ := given
    by_cases named : ∃ j ∈ js, nameOf s arr i = nameOf s arr j
    · obtain ⟨j, mj, e⟩ := named
      have a := clear j mj
      have b := still j mj a
      rw [e, st.given j (small j mj), ← l j (small j mj)]
      exact ⟨fun h => absurd h a, fun _ => b⟩
    · have q := same i li (fun j mj e => x ⟨j, mj, e⟩) fun j mj e => named ⟨j, mj, e⟩
      rw [st.given i li, ← l i li, q]
      exact ⟨fun _ => rfl, id⟩
  · rw [st.rest k fun i li e => given ⟨i, li, e⟩]
    exact ⟨fun _ => rfl, id⟩

/-- An account that is none of those keeps its image. -/
theorem kept_of (l : Loaded B s arr n) (st : Stores B s t arr n C) {own js : List UInt64}
    (same : ∀ i : UInt64, i.toNat < n → (∀ j ∈ own, nameOf s arr i ≠ nameOf s arr j) →
      (∀ j ∈ js, nameOf s arr i ≠ nameOf s arr j) → image t (role s arr i) = image s (role s arr i))
    {k : Pubkey} (x : ∀ j ∈ own, k ≠ nameOf s arr j) (y : ∀ j ∈ js, k ≠ nameOf s arr j) : C k = B k := by
  by_cases given : ∃ i : UInt64, i.toNat < n ∧ k = nameOf s arr i
  · obtain ⟨i, li, rfl⟩ := given
    rw [st.given i li, ← l i li, same i li x y]
  · exact st.rest k fun i li e => given ⟨i, li, e⟩

/-- A member of a list that is not the last one is in the list without it. -/
theorem drop_last {xs : List UInt64} {x y : UInt64} (m : x ∈ xs ++ [y]) (ne : x ≠ y) : x ∈ xs := by
  rcases List.mem_append.mp m with h | h
  · exact h
  · exact absurd (List.mem_singleton.mp h) ne

theorem token_unmarked {a : Stored} (h : W ≠ tokenProgram) (e : a.owner = tokenProgram) : ¬ Marked W a := fun m =>
  h (m.1.symm.trans e)

/-- Owner, length and mark of a pool, and the key `E` of its release escrow: `PoolOf` without the statement about its other
    accounts. -/
def PoolHead (W E : Pubkey) (a : Stored) : Prop :=
  a.owner = W ∧ a.size = poolSize ∧ a.word 0 = poolMagic ∧ a.name Pool.releaseEscrow = E

/-- What the check of a pool says of the stored account, whatever other keys the pool records. -/
theorem pool_image {x program : UInt64} (h : LpSteps.IsPool s x program) (e : readPubkey s program = W) :
    PoolHead W (readPubkey s (x + 88 + Pool.releaseEscrow)) (image s x) :=
  ⟨h.1.trans e, h.2.1, (image_mark h.2.1 (by decide)).trans h.2.2, image_name h.2.1 (by decide) (by decide)⟩

/-- The release escrow of a pool, as the Wrapper reads its key. -/
theorem pool_escrow {E : Pubkey} {x : UInt64} (h : PoolOf W E (image s x)) :
    readPubkey s (x + 88 + Pool.releaseEscrow) = E :=
  (image_name h.size (by decide) (by decide)).symm.trans h.escrow

theorem pool_word {E : Pubkey} {x o : UInt64} (h : PoolOf W E (image s x)) (l : o.toNat + 8 ≤ 640) :
    (image s x).word o = s.readU64 (x + 88 + o) := image_word h.size l (by omega)

/-- An account that kept its header kept its owner and its length. -/
theorem heading_kept {x : UInt64} (a : Account x) (hd : Heading x s t) :
    (image t x).owner = (image s x).owner ∧ (image t x).size = (image s x).size := by
  have big := a.2
  have e (k : UInt64) (q : k.toNat ≤ 88) : (x + k).toNat = x.toNat + k.toNat := plus (by omega)
  have e40 := e 40 (by decide); have e80 := e 80 (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  exact ⟨key_same (by omega) fun b l r => hd b (by omega) (by omega) (by omega),
    read64_same (by omega) fun b l r => hd b (by omega) (by omega) (by omega)⟩

/-- A pool that kept its header and its first 368 data bytes, up to the key of its release escrow, keeps its head. -/
theorem head_kept {E : Pubkey} {x : UInt64} (h : PoolHead W E (image s x)) (a : Account x) (hd : Heading x s t)
    (words : ∀ o : UInt64, o.toNat + 8 ≤ 368 → t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o)) : PoolHead W E (image t x) := by
  obtain ⟨own, size⟩ := heading_kept a hd
  obtain ⟨h1, h2, h3, h4⟩ := h
  have z := size.trans h2
  have word {o : UInt64} (l : o.toNat + 8 ≤ 368) : (image t x).word o = (image s x).word o := by
    have p : poolSize.toNat = 640 := rfl
    rw [image_word z (by omega) (by omega), image_word h2 (by omega) (by omega)]; exact words o l
  refine ⟨own.trans h1, z, (word (by decide)).trans h3, ?_⟩
  unfold Stored.name at h4 ⊢
  rwa [word (by decide), word (by decide), word (by decide), word (by decide)]

/-- A pool that kept its header and its first 432 data bytes, which hold all its recorded keys, is still that pool. -/
theorem pool_kept {E : Pubkey} {x : UInt64} (h : PoolOf W E (image s x)) (a : Account x) (hd : Heading x s t)
    (words : ∀ o : UInt64, o.toNat + 8 ≤ 432 → t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o)) : PoolOf W E (image t x) := by
  obtain ⟨own, z, mark, escrow⟩ := head_kept ⟨h.owner, h.size, h.mark, h.escrow⟩ a hd fun o l => words o (by omega)
  have word {o : UInt64} (l : o.toNat + 8 ≤ 432) : (image t x).word o = (image s x).word o := by
    have p : poolSize.toNat = 640 := rfl
    rw [image_word z (by omega) (by omega), image_word h.size (by omega) (by omega)]; exact words o l
  have name {o : UInt64} (l : o.toNat ≤ 400) : (image t x).name o = (image s x).name o := by
    have e (k : UInt64) (q : k.toNat ≤ 24) : (o + k).toNat = o.toNat + k.toNat := plus (by omega)
    have e1 := e 8 (by decide); have e2 := e 16 (by decide); have e3 := e 24 (by decide)
    have n1 : (8 : UInt64).toNat = 8 := rfl
    have n2 : (16 : UInt64).toNat = 16 := rfl
    have n3 : (24 : UInt64).toNat = 24 := rfl
    unfold Stored.name
    rw [word (by omega), word (by omega), word (by omega), word (by omega)]
  exact ⟨own, z, mark, escrow, fun o m => by rw [name (recorded_low m)]; exact h.others o m⟩

/-- Eight bytes of the data that stay are a word that stays. -/
theorem word_kept {x o : UInt64} (a : Account x) (l : o.toNat ≤ 4096)
    (h : ∀ q : UInt64, o.toNat ≤ q.toNat → q.toNat < o.toNat + 8 → t.readU8 (x + 88 + q) = s.readU8 (x + 88 + q)) :
    t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  refine read64_same (by omega) fun b y z => ?_
  have w : (b - (x + 88)).toNat = b.toNat - (x.toNat + 88) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e1]
  have q := h (b - (x + 88)) (by omega) (by omega)
  have back : x + 88 + (b - (x + 88)) = b := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
  rw [back] at q
  exact q

/-- An account whose data begins with another word has neither of the two marks. -/
theorem first_unmarked {x : UInt64} (a : s.readU64 (x + 88) ≠ lotMagic) (b : s.readU64 (x + 88) ≠ epochEndMagic) :
    ¬ Marked W (image s x) := fun m => by
  have e : (image s x).word 0 = s.readU64 (x + 88) ∨ (image s x).word 0 = 0 := by
    unfold image
    dsimp only
    split
    · left; rw [UInt64.add_zero]
    · exact .inr rfl
  rcases e with e | e
  · exact m.2.elim (fun q => a (e.symm.trans q)) fun q => b (e.symm.trans q)
  · rcases m.2 with q | q <;> rw [q] at e <;> exact absurd e (by decide)

/-- An account that begins with the mark of a request has neither of the two marks. -/
theorem request_unmarked {x : UInt64} (h : s.readU64 (x + 88) = requestMagic) : ¬ Marked W (image s x) :=
  first_unmarked (by rw [h]; decide) (by rw [h]; decide)

/-- Two positions with one key hold one stored account. -/
theorem names_differ (l : Loaded B s arr n) {i j : UInt64} (li : i.toNat < n) (lj : j.toNat < n)
    (h : (image s (role s arr i)).owner ≠ (image s (role s arr j)).owner) : nameOf s arr i ≠ nameOf s arr j := fun e =>
  h (by rw [l i li, l j lj, e])

theorem till_amount {P : Pubkey} {a : UInt64} (h : Till P (image s a)) : amount (image s a) = held s a :=
  image_word h.size (by decide) (by decide)

end

/-! ### Who signs -/

/-- What is assumed once of the pool `P` and its release escrow `E`: the treasury's owner and the vault of Core are not the pool,
    and the vault and the DEX of Core are not the release escrow. The three are constants of the program. `P` and `E` are
    addresses that the Wrapper derives for this pool; the vault and the DEX were there before any pool, and `Graduate` creates
    `E`. -/
structure Distinct (P E : Pubkey) : Prop where
  treasury : P ≠ treasury
  pool : P ≠ LpKeys.vault
  vault : E ≠ LpKeys.vault
  dex : E ≠ LpFounded.dex

/-- No account that signs the instruction is the pool `P` or its release escrow `E`, and no request that it is given names `P` as
    its user. Both are program addresses of the Wrapper: they have no private key, so only a call that the Wrapper makes can carry
    their signature. The Wrapper never calls itself, and the runtime refuses that a called program calls it back. A request names
    the account that signed for it: only `RequestDeposit` and `RequestRedeem` give an account the mark of a request, and both
    write the key of their signer as its user. Closing a request clears the mark and the user. That is read off the program. -/
def Mute (P E : Pubkey) (s : SvmState) (arr program : UInt64) (n : Nat) : Prop :=
  ∀ k : UInt64, k.toNat < n → (s.readU8 (role s arr k + 1) ≠ 0 → nameOf s arr k ≠ P ∧ nameOf s arr k ≠ E) ∧
    (readPubkey s (role s arr k + 40) = readPubkey s program → s.readU64 (role s arr k + 88) = requestMagic →
      readPubkey s (role s arr k + 88 + Req.user) ≠ P)

section
variable {W P E : Pubkey} {B : Bank} {s : SvmState} {arr program : UInt64} {n : Nat}

/-- So neither the treasury, nor a signer, nor the user of a request is the pool. -/
theorem person_other (far : Distinct P E) (m : Mute P E s arr program n) {o : Pubkey} (h : Person s arr program n o) : o ≠ P := by
  rcases h with rfl | ⟨k, l, ⟨g, rfl⟩ | ⟨a, b, rfl⟩⟩
  · exact far.treasury.symm
  · exact ((m k l).1 g).1
  · exact (m k l).2 a b

/-- An account whose key the pool records, or that is the vault, or that signs, is not the release escrow. -/
theorem bound_other (far : Distinct P E) (m : Mute P E s arr program n) {p j : UInt64} (pool : PoolOf W E (image s (role s arr p)))
    (l : j.toNat < n) (h : Bound s arr p j) : E ≠ nameOf s arr j := fun e => by
  rcases h with (⟨o, q, a⟩ | a) | g
  · have low := recorded_low q
    have z : poolSize.toNat = 640 := rfl
    exact pool.others o q ((image_name pool.size (by omega) (by omega)).trans (a.symm.trans e.symm))
  · exact far.vault (e.trans a)
  · exact ((m j l).1 g).2 e.symm

/-- An account of the Token program with another authority than the pool is not the release escrow. -/
theorem purse_other (l : Loaded B s arr n) (till : Till P (B E)) {j : UInt64} (lj : j.toNat < n) {o : Pubkey}
    (h : Purse s (role s arr j) o) (ne : o ≠ P) : E ≠ nameOf s arr j := fun e => by
  have q : Till P (image s (role s arr j)) := by rw [l j lj, ← e]; exact till
  exact ne (h.2.symm.trans ((image_name q.size (by decide) (by decide)).symm.trans q.authority))
end

/-- What is assumed of an instruction on another pool `Q`, whose run from `s` is given `n` accounts. -/
structure Elsewhere (P E Q : Pubkey) (B : Bank) (s : SvmState) (arr program : UInt64) (n : Nat) : Prop where
  ne : Q ≠ P
  /-- The stored record of `Q` names neither the pool `P` nor its release escrow `E`, as its own release escrow or as another
      account that an order may write. This is a premise about that one record, read off the programs and not proved. `Q` created
      after `P`: its portfolio and its escrows had no data then, its market was Core's and its share mint a mint, while `P` was a
      pool and `E` a token account. `Q` created before `P`: `P` and `E` had no data when `P` was created, but the share mint, the
      portfolio and the escrows of `Q` were there. No one can close these: the Token program closes no mint, and the others can be
      closed only with a signature of `Q`, which the Wrapper never gives for them. The market of `Q` can have been closed, by
      anyone, once it was resolved and empty. The seeds of its address begin with another tag than those of `P` and `E`, so it is
      another address unless two derived addresses coincide. -/
  names : ∀ o ∈ Pool.releaseEscrow :: recorded, (B Q).name o ≠ P ∧ (B Q).name o ≠ E
  mute : Mute P E s arr program n

/-! ### The steps -/

/-- An accepted run of `settleLocked` on the pool `P`, from the stored accounts `B` to `C`. -/
structure Settling (W P : Pubkey) (B C : Bank) (room : UInt64 → Nat) (s t : SvmState) (arr data program : UInt64) : Prop where
  run : LpCohortSettled.Accepted room s t arr data program
  id : readPubkey s program = W
  pool : nameOf s arr 1 = P
  loaded : Loaded B s arr 17
  stores : Stores B s t arr 17 C
  /-- The payer, the market, the portfolio, the fee escrow and the vault are no lot and no epoch record. Those stand at derived
      addresses of the Wrapper, and the payer signs; the portfolio belongs to Core, fee escrow and vault to the Token program. For
      the market see `Unmarked`. -/
  clear : Unmarked W s s arr [0, 3, 4, 7, 9]
  /-- The called programs make none of the accounts that the orders may write a lot or an epoch record (`Fair`). That the
      instruction itself makes none of them one is proved (`Settling.still`). -/
  fair : ∀ j ∈ [(0 : UInt64), 3, 4, 7, 9, 14], Fair W (Slots s arr 17) s (role s arr j)
  /-- The new record is not listed again as the payer, the market or the fee escrow: the payer signs, and the other two hold data
      of other programs. That it is none of the other accounts of the orders is a premise of `run`. -/
  apart : ∀ j ∈ [(0 : UInt64), 3, 7], role s arr j ≠ role s arr 15
  /-- The Token program does not give away or close the release escrow in a withdrawal into it, nor change its authority. -/
  till : Till P (image t (role s arr 14))
  /-- The System program allocates the record and assigns it to the Wrapper as ordered; the runtime accepts what the Wrapper
      writes there only if it owns the account. -/
  made : (image t (role s arr 15)).owner = W ∧ (image t (role s arr 15)).size = epochEndSize
  /-- The Token program refuses a deposit that would exceed 64 bits. -/
  fits : (held s (role s arr 14)).toNat + (LpCohortSettled.setAside t (role s arr)).toNat < 2 ^ 64

/-- An accepted run of `collectLocked` on the pool `P`. -/
structure Collecting (W P : Pubkey) (B C : Bank) (room : UInt64 → Nat) (s t : SvmState) (arr program : UInt64) : Prop where
  input : Input s arr 8
  own : Near s program
  stack : 2048 ≤ s.stackSp.toNat
  run : collectLocked arr program s = .ok () t
  spaced : Spaced room s arr 8
  lens : Lengths room s arr 8
  id : readPubkey s program = W
  pool : nameOf s arr 1 = P
  loaded : Loaded B s arr 8
  stores : Stores B s t arr 8 C
  /-- The called programs make none of the accounts that the orders may write a lot or an epoch record (`Fair`). That the
      instruction itself makes none of them one is proved (`Collecting.still`). -/
  fair : ∀ j ∈ [(4 : UInt64), 5], Fair W (Slots s arr 8) s (role s arr j)
  /-- The Token program does not give away or close the release escrow in a transfer out of it, nor change its authority. -/
  till : Till P (image t (role s arr 4))

/-- An accepted run of `executeLpRequest` for a request to redeem, on the pool `P` with the release escrow `E`. -/
structure Redeeming (W P E : Pubkey) (B C : Bank) (room : UInt64 → Nat) (s t : SvmState) (arr program count : UInt64) : Prop where
  run : LpRequested.Accepted room s t arr program count
  id : readPubkey s program = W
  pool : nameOf s arr 1 = P
  loaded : Loaded B s arr 21
  stores : Stores B s t arr 21 C
  /-- Share mint, market, portfolio, fee escrow, vault, deposit escrow and share escrow are no lot and no epoch record: they
      belong to the Token program and to Core. For a market that Core has closed see `Unmarked`. -/
  clear : Unmarked W s s arr [2, 3, 4, 7, 9, 18, 19]
  /-- The called programs make none of the accounts that the orders may write a lot or an epoch record (`Fair`). That the
      instruction itself makes none of them one is proved (`Touches.still`). -/
  fair : ∀ j ∈ [(2 : UInt64), 3, 4, 7, 9, 16, 17, 18, 19], Fair W (Slots s arr 21) s (role s arr j)
  mute : Mute P E s arr program 21

/-- An accepted run on the pool `P` of one of the instructions that pass by the locked shares (`LpLeaving.Accepted`): `SettleFees`,
    `ClaimFees`, `CollectLpRequest`, `CancelLpRequest`, `RedeemResolved`, `RecoverOrphan`, `RequestDeposit`, `RequestRedeem` or
    `ExecuteLpRequest` for a request to deposit. -/
structure Passing (W P E : Pubkey) (B C : Bank) (room : UInt64 → Nat) (s t : SvmState) (arr program : UInt64) (n : Nat) (p : UInt64)
    (own bound js : List UInt64) : Prop where
  run : LpLeaving.Accepted room s t arr program n p own bound js
  input : Input s arr n
  near : Near s program
  stack : 8192 ≤ s.stackSp.toNat
  spaced : Spaced room s arr n
  lens : Lengths room s arr n
  /-- The pool is none of the accounts `js`: it belongs to the Wrapper, and they belong to the Token program or to Core, or sign
      as the user who pays. The other keys that must differ are premises of `run`. -/
  keys : KeyApart s arr p js
  id : readPubkey s program = W
  pool : nameOf s arr p = P
  loaded : Loaded B s arr n
  stores : Stores B s t arr n C
  /-- Share mint, market, portfolio, vault and the pool's escrows, as far as the instruction takes them, are no lot and no epoch
      record: they belong to Core and to the Token program. For a market that Core has closed see `Unmarked`. Nor is the user who
      pays for a request: the user signs, and no one but the Wrapper can sign for an address of a lot or of an epoch record. A
      token account of a user or of the treasury that is written is one of these or belongs to the Token program at the entry,
      which follows from the checks of the instruction. -/
  clear : Unmarked W s s arr bound
  /-- The called programs make none of the accounts that the orders may write a lot or an epoch record (`Fair`). That the
      instruction itself makes none of them one is proved (`passing_still`). -/
  fair : ∀ j ∈ js, Fair W (Slots s arr n) s (role s arr j)
  mute : Mute P E s arr program n

/-- An accepted run of `Graduate` or `ReserveMarket` (`LpFounded.Accepted`) while the pool `P` is there. That none of the accounts
    that it creates is the pool, its release escrow, a lot or a record follows from the checks of the program. -/
structure Founding (W P E : Pubkey) (B C : Bank) (room : UInt64 → Nat) (s t : SvmState) (arr program : UInt64) (n : Nat)
    (own bound js : List UInt64) : Prop where
  run : LpFounded.Accepted s t arr program n own bound js
  spaced : Spaced room s arr n
  lens : Lengths room s arr n
  id : readPubkey s program = W
  loaded : Loaded B s arr n
  stores : Stores B s t arr n C
  /-- The pool is none of the accounts that are there already and may be written, apart from the reserved market and the curve: it
      belongs to the Wrapper, and they belong to the Token program or to Core, or sign as the one who pays. -/
  keys : ∀ j ∈ bound, P ≠ nameOf s arr j
  /-- Those accounts are no lot and no epoch record, for the same reason: for an address of either no one but the Wrapper can
      sign. -/
  clear : Unmarked W s s arr bound
  /-- The called programs make none of the accounts that the orders may write a lot or an epoch record (`Fair`). That the
      instruction itself makes none of them one is proved (`Founding.still`). -/
  fair : ∀ j ∈ js, Fair W (Slots s arr n) s (role s arr j)
  mute : Mute P E s arr program n
  /-- The share mint and the curve's two escrows, which only `Graduate` is given, are not the release escrow of the pool `P`: they
      are the Curve's, a mint and two token accounts whose authority is not that pool. `Graduate` does not check that itself, so it
      is assumed. -/
  apart : ∀ j ∈ bound, j ∈ LpFounded.loose → E ≠ nameOf s arr j

/-! ### None of the steps itself makes a listed account a lot or a record -/

section
variable {W P E : Pubkey} {B C : Bank} {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64} {n : Nat} {p : UInt64}
  {own bound js : List UInt64}

theorem Settling.still (h : Settling W P B C room s t arr data program) : Still W s t arr [0, 3, 4, 7, 9, 14] := fun j m x => by
  obtain ⟨_, named, run⟩ := settling_guarded h.run
  obtain ⟨g, -, -, -, k⟩ := run.outcome
  refine plain_unmarked.mp (k.plain W j (LpTerminal.small rfl j m) (fun e => ?_) (harmless_of_fair (h.fair j m) named) (plain_unmarked.mpr x))
  have key {j : UInt64} (m : j ∈ [(4 : UInt64), 9, 14]) (e : role s arr j = role s arr 15) : False :=
    h.run.layout.record j m (congrArg (fun a => readPubkey s (a + 8)) e).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.apart 0 (by simp) e
  · exact h.apart 3 (by simp) e
  · exact key (by simp) e
  · exact h.apart 7 (by simp) e
  · exact key (by simp) e
  · exact key (by simp) e

theorem Collecting.still (h : Collecting W P B C room s t arr program) : Still W s t arr [4, 5] := fun j m x =>
  have named := claimed_named h.input h.own h.stack h.run
  have run := through (LpTargets.collect_targets h.input h.own h.stack) h.run
  plain_unmarked.mp (((LpCollected.collect_orders (guarded_input h.input) h.own h.stack).2 () _ run).2.2 room h.lens h.spaced W j
    (LpTerminal.small rfl j m) (harmless_of_fair (h.fair j m) named) (plain_unmarked.mpr x))

/-- For the instructions that pass by the locked shares, for what the run may write (`LpLeaving.accepted_leaves`). -/
theorem passing_still {js' : List UInt64} (h : Passing W P E B C room s t arr program n p own bound js) (sub : ∀ j ∈ js', j ∈ js)
    (l : LpLeaving.Leaving s t arr program n p own bound js') : Still W s t arr js' := fun j m x => by
  obtain ⟨_, named, run⟩ := leaving_guarded h.run h.input h.near h.stack h.spaced h.lens h.keys
  obtain ⟨_, -, g⟩ := LpLeaving.accepted_leaves run (guarded_input h.input) h.near h.stack h.spaced h.lens h.keys
  exact plain_unmarked.mp (g.passes.plain W j (l.named j m).1 (fun k mk e => l.marks k mk e j m)
    (harmless_of_fair (h.fair j (sub j m)) named) (plain_unmarked.mpr x))

/-- For the instructions that create a pool or reserve its market. -/
theorem founding_still (h : LpFounded.Accepted s t arr program n own bound js) (spaced : Spaced room s arr n) (lens : Lengths room s arr n)
    (fair : ∀ j ∈ js, Fair W (Slots s arr n) s (role s arr j)) : Still W s t arr js := fun j m x => by
  obtain ⟨_, named, run⟩ := founding_guarded h
  have f := LpFounded.accepted_founds run spaced lens
  exact plain_unmarked.mp (f.plain W _ ⟨j, f.small j (List.mem_append_right _ m), rfl⟩ (harmless_of_fair (fair j m) named)
    (plain_unmarked.mpr x))

theorem Founding.still (h : Founding W P E B C room s t arr program n own bound js) : Still W s t arr js :=
  founding_still h.run h.spaced h.lens h.fair

end

/-- An accepted run of `Identity`. The entry of the program writes the count of the accounts that it is given to `input`; the
    accounts at `arr` are as many. -/
structure Answering (B C : Bank) (s t : SvmState) (arr input : UInt64) : Prop where
  run : runIdentity input s = .ok () t
  stores : Stores B s t arr (s.readU64 input).toNat C

/-- An accepted run of `AssertPortfolio` for any portfolio and any market. -/
structure Asserting (B C : Bank) (s t : SvmState) (arr data : UInt64) : Prop where
  run : assertPortfolio (role s arr 0) (role s arr 1) data s = .ok () t
  loaded : Loaded B s arr 2
  stores : Stores B s t arr 2 C

/-- An accepted run of one of these instructions on another pool `Q`, under the premises that it has as a step of the history of
    `Q`. In a settlement and a collection the release escrow of `Q` belongs to the Token program at the entry: the Verifier has
    checked it when `Q` was created, and only its owner, the Token program, could give it away. -/
inductive Another (W P E : Pubkey) (B C : Bank) : Prop where
  /-- The new record is not at the address that the same epoch has for `P`. This is a premise about two derived addresses, whose
      seeds differ in the key of the pool. For an epoch that `P` has settled it holds anyway: a record is there, and this address
      had no data. -/
  | settled {Q : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64} :
      Settling W Q B C room s t arr data program → Elsewhere P E Q B s arr program 17 →
      (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram → ¬ Place W P ((B Q).word Pool.lockEpoch) (nameOf s arr 15) →
      Another W P E B C
  | collected {Q : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} :
      Collecting W Q B C room s t arr program → Elsewhere P E Q B s arr program 8 →
      (B ((B Q).name Pool.releaseEscrow)).owner = tokenProgram → Another W P E B C
  | redeemed {Q F : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr program count : UInt64} :
      Redeeming W Q F B C room s t arr program count → Elsewhere P E Q B s arr program 21 → Another W P E B C
  | passed {Q F : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr program p : UInt64} {n : Nat}
      {own bound js : List UInt64} : Passing W Q F B C room s t arr program n p own bound js →
      Elsewhere P E Q B s arr program n → Another W P E B C

/-- One step of the pool `P` with the release escrow `E`, from the stored accounts `B` to `C`: something that other programs do, or
    an accepted run of an instruction of the Wrapper, on this pool or on another. -/
inductive Step (W P E : Pubkey) (B C : Bank) : Prop where
  | foreign : Foreign W P E B C → Step W P E B C
  | settled {room : UInt64 → Nat} {s t : SvmState} {arr data program : UInt64} : Settling W P B C room s t arr data program →
      Step W P E B C
  | collected {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} : Collecting W P B C room s t arr program →
      Step W P E B C
  | redeemed {room : UInt64 → Nat} {s t : SvmState} {arr program count : UInt64} :
      Redeeming W P E B C room s t arr program count → Step W P E B C
  | passed {room : UInt64 → Nat} {s t : SvmState} {arr program p : UInt64} {n : Nat} {own bound js : List UInt64} :
      Passing W P E B C room s t arr program n p own bound js → Step W P E B C
  | founded {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} {n : Nat} {own bound js : List UInt64} :
      Founding W P E B C room s t arr program n own bound js → Step W P E B C
  | answered {s t : SvmState} {arr input : UInt64} : Answering B C s t arr input → Step W P E B C
  | asserted {s t : SvmState} {arr data : UInt64} : Asserting B C s t arr data → Step W P E B C
  | another : Another W P E B C → Step W P E B C

/-- Any number of steps, in any order; each begins with the accounts that the one before left. -/
inductive History (W P E : Pubkey) : Bank → Bank → Prop where
  | refl (B : Bank) : History W P E B B
  | step {A B C : Bank} : History W P E A B → Step W P E B C → History W P E A C

end PerpUpG0004.LpHistory
