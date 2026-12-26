/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The history of a pool: any number of steps, in any order, each an accepted run of a proved instruction, or something that
  other programs do. After any of them the recorded unpaid amount is covered by the balance of the release escrow, and it is at
  least what the lots of settled epochs can still collect.

  What the runtime and the called programs guarantee is written into the steps, one field each, with its source. Nothing is
  assumed about the books of the pool. That only a settlement and a collection write to the release escrow is derived from the
  keys and authorities that the programs check (`LpKeys`), from the escrow's own authority (`Till`), and from the premise that
  neither the pool nor its escrow signs (`Mute`). For three accounts of `Graduate` it is assumed (`Founding.apart`).

  Three instructions move the ledger: the settlement, the collection and the execution of a redemption. Nine pass it by, which
  is proved too: `SettleFees`, `ClaimFees`, `CollectLpRequest`, `CancelLpRequest`, `RedeemResolved`, `RecoverOrphan`,
  `RequestDeposit`, `RequestRedeem` and the execution of a request to deposit. So do `Graduate`, which creates another pool,
  `ReserveMarket`, which creates a market for any curve, and `Identity`, which has no account. The settlement, the collection, the
  redemption and the nine on another pool leave the pool's record, its lots and epoch records and its release escrow alone
  (`another_quiet`), if the other pool's record names neither the pool nor that escrow (`Elsewhere`).

  The history of a pool begins behind its own `Graduate`, with the state that the Verifier accepts (`Graduated`, `Fresh`). That
  `Graduate` is no step of it: a `Graduate` in the history finds the pool there and creates another one.
-/
import PerpUpG0004.LpBank
import PerpUpG0004.LpStart
import PerpUpG0004.LpRequested
import PerpUpG0004.LpLeaving
import PerpUpG0004.LpFounded

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram Closed Usable)
open PerpUpG0004.LpCollected (role held unpaid Covered)
open PerpUpG0004.LpAddress (Place)
open PerpUpG0004.LpLedger (Ledger Inv Reach Move)
open PerpUpG0004.LpBank
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Same Spaced Lengths Beside)
open PerpUpG0004.LpRedeemed (paidTo Heading heading_of)
open PerpUpG0004.LpFeesSettled (write_far field_at)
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

/-- An account at one of the positions `js` that has no such mark at the entry has none at the exit. Each step assumes it for the
    positions that it lists, not for every account that a call may write: the address of a new epoch record, request, lot or pool
    is given to the System program as writable too, gets its mark from the Wrapper in the same run, and is not in the list. For
    the listed ones the runtime guarantees it as far as the called programs go: they cannot write to an account of the Wrapper,
    and an account is given to the Wrapper only with zeroed data. That the Wrapper itself writes no such mark there is read off
    the program. -/
def Still (W : Pubkey) (s t : SvmState) (arr : UInt64) (js : List UInt64) : Prop :=
  ∀ j ∈ js, ¬ Marked W (image s (role s arr j)) → ¬ Marked W (image t (role s arr j))

section
variable {W : Pubkey} {B C : Bank} {s t : SvmState} {arr : UInt64} {n : Nat}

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
  still : Still W s t arr [0, 3, 4, 7, 9, 14]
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
  still : Still W s t arr [4, 5]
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
  still : Still W s t arr [2, 3, 4, 7, 9, 16, 17, 18, 19]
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
  still : Still W s t arr js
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
  still : Still W s t arr js
  mute : Mute P E s arr program n
  /-- The share mint and the curve's two escrows, which only `Graduate` is given, are not the release escrow of the pool `P`: they
      are the Curve's, a mint and two token accounts whose authority is not that pool. `Graduate` does not check that itself, so it
      is assumed. -/
  apart : ∀ j ∈ bound, j ∈ LpFounded.loose → E ≠ nameOf s arr j

/-- An accepted run of `Identity`. The entry of the program writes the count of the accounts that it is given to `input`; the
    accounts at `arr` are as many. -/
structure Answering (B C : Bank) (s t : SvmState) (arr input : UInt64) : Prop where
  run : runIdentity input s = .ok () t
  stores : Stores B s t arr (s.readU64 input).toNat C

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
  | another : Another W P E B C → Step W P E B C

/-- Any number of steps, in any order; each begins with the accounts that the one before left. -/
inductive History (W P E : Pubkey) : Bank → Bank → Prop where
  | refl (B : Bank) : History W P E B B
  | step {A B C : Bank} : History W P E A B → Step W P E B C → History W P E A C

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
  obtain ⟨c, spares⟩ := (LpCollected.collect_orders i h.own h.stack).2 () t h.run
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

/-- What a redemption says of the pool, whichever branch it took: the accounts at 1, 14 and 20 before and after it, when no lot
    gets shares. -/
theorem redeeming_quiet (ne : W ≠ tokenProgram) (f : Follows W P E B L) (h : Redeeming W P E B C room s t arr program count)
    (c : LpRequestSteps.Checked s arr program count) {js : List UInt64}
    (inside : ∀ j ∈ js, j ∈ [(2 : UInt64), 3, 4, 7, 9, 16, 17, 18, 19]) (clear : Unmarked W s s arr js)
    (apart : ∀ j ∈ js, E ≠ nameOf s arr j)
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
  have still : Still W s t arr js := fun j m => h.still j (inside j m)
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
  exact redeeming_quiet ne f h c inside clear (fun j m => (x.payees j m).elim (other j) fun ⟨_, m', u⟩ =>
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

/-! ### The beginning -/

/-- A pool that has settled nothing: no share is locked, the epoch is zero, nothing is unpaid, its release escrow has
    Token ownership and length and the pool as authority (`Till`), and there is no lot of it that holds shares and no record of an
    epoch of it. -/
structure Fresh (W P E : Pubkey) (B : Bank) : Prop where
  pool : PoolOf W E (B P)
  locked : (B P).word Pool.lockedShares = 0
  epoch : (B P).word Pool.lockEpoch = 0
  unpaid : (B P).word Pool.settledUnpaid = 0
  till : Till P (B E)
  lots : ∀ k, ¬ Live W P (B k)
  records : ∀ n k, Place W P n k → ¬ Record W n (B k)

/-- What the Verifier has accepted of a new pool, by the four checks of its graduation that say something of the shares. `a`, `b`,
    `c` and `d` are the states in which they ran, one after the other in one instruction; each shows the pool, account 2, or the
    release escrow, account 12, as it is stored. `none` and `blank` are not checked by the Verifier. The Wrapper writes a lot or a
    record only for a pool that exists, and there was none before, so there is no lot that names this one. That is read off the
    program. A record names no pool, so for `blank` this is not enough: a record of an older pool could stand at an address of the
    new one. That it does not is assumed as in `Another.settled`: the seeds of the two addresses differ in the key of the pool, so
    they are one address only if two derived addresses coincide. -/
structure Graduated (W P E : Pubkey) (B : Bank) (a b c d : SvmState) (arr data wrapper mint authority errors : UInt64) : Prop where
  record : ∃ t, Verifier.poolRecord (role a arr 2) wrapper a = .ok (role a arr 2 + 88) t
  id : readPubkey a wrapper = W
  shown : image a (role a arr 2) = B P
  keys : ∃ u t, Verifier.checkPoolKeys arr (role b arr 2 + 88) data b = .ok u t
  names : image b (role b arr 2) = B P ∧ nameOf b arr 12 = E
  /-- The release escrow, account 12, is none of the other accounts of the pool: market, portfolio, deposit escrow, share escrow and
      fee escrow. The Verifier refuses a list in which an account is repeated (`collect`), before these checks. -/
  apart : KeyApart b arr 12 [5, 6, 10, 11, 13]
  /-- Nor is it the share mint that the Curve names. The Verifier does not compare the two. The Curve creates the mint, and the
      release escrow is an address of the Wrapper. -/
  shares : readPubkey b (data + Verifier.Dat.shareMint) ≠ E
  zeros : ∃ u t, Verifier.checkPoolZeros (role c arr 2 + 88) c = .ok u t
  still : image c (role c arr 2) = B P
  escrow : ∃ u t, Verifier.checkEscrow (role d arr 12) mint authority errors d = .ok u t
  till : image d (role d arr 12) = B E
  /-- The authority that the check asks for is the key of the pool. -/
  owner : readPubkey d authority = P
  none : ∀ k, ¬ Live W P (B k)
  blank : ∀ n k, Place W P n k → ¬ Record W n (B k)

/-- **A graduated pool is a fresh one.** -/
theorem graduated_fresh {W P E : Pubkey} {B : Bank} {a b c d : SvmState} {arr data wrapper mint authority errors : UInt64}
    (h : Graduated W P E B a b c d arr data wrapper mint authority errors) : Fresh W P E B := by
  obtain ⟨_, r⟩ := h.record
  obtain ⟨_, _, k⟩ := h.keys
  obtain ⟨_, _, z⟩ := h.zeros
  obtain ⟨_, _, e⟩ := h.escrow
  obtain ⟨-, own, size, mark⟩ := LpStart.record_ok r
  obtain ⟨z1, z2, z3⟩ := LpStart.zeros_ok z
  obtain ⟨e1, e2, e3, -⟩ := LpStart.escrow_ok e
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := LpStart.keys_ok k
  have at_ {x : SvmState} (i : image x (role x arr 2) = B P) : x.readU64 (role x arr 2 + 80) = poolSize := by
    have q := (congrArg Stored.size (i.trans h.shown.symm)).trans size
    exact q
  have name : (B P).name Pool.releaseEscrow = E := by
    rw [← h.names.1, image_name (at_ h.names.1) (by decide) (by decide)]
    exact k0.trans h.names.2
  have others : ∀ o ∈ recorded, (B P).name o ≠ E := fun o m => by
    have low := recorded_low m
    have z : poolSize.toNat = 640 := rfl
    rw [← h.names.1, image_name (at_ h.names.1) (by omega) (by omega)]
    have a (i : UInt64) (m : i ∈ [(5 : UInt64), 6, 10, 11, 13]) : nameOf b arr i ≠ E := fun q =>
      h.apart i m (h.names.2.trans q.symm)
    simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [k1]; exact h.shares
    · rw [k2]; exact a 5 (by simp)
    · rw [k3]; exact a 6 (by simp)
    · rw [k4]; exact a 13 (by simp)
    · rw [k5]; exact a 10 (by simp)
    · rw [k6]; exact a 11 (by simp)
  have word {o : UInt64} (l : o.toNat + 8 ≤ 640) : (B P).word o = c.readU64 (role c arr 2 + 88 + o) := by
    rw [← h.still]; exact image_word (at_ h.still) l (by omega)
  refine ⟨⟨?_, ?_, ?_, name, others⟩, (word (by decide)).trans z1, (word (by decide)).trans z2, (word (by decide)).trans z3,
    ?_, h.none, h.blank⟩
  · rw [← h.shown]; exact own.trans h.id
  · rw [← h.shown]; exact size
  · rw [← h.shown]; exact (image_mark size (by decide)).trans mark
  · rw [← h.till]; exact ⟨e1, e2, (image_name e2 (by decide) (by decide)).trans (e3.trans h.owner)⟩

/-- A fresh pool follows the empty ledger. -/
theorem fresh_follows {W P E : Pubkey} {B : Bank} (h : Fresh W P E B) : Follows W P E B Ledger.empty where
  pool := h.pool
  locked := by rw [h.locked]; rfl
  epoch := by rw [h.epoch]; rfl
  unpaid := by rw [h.unpaid]; rfl
  record := fun n l => absurd l (Nat.not_lt_zero _)
  future := fun n k _ p => h.records n k p
  listed := fun k l => absurd l (h.lots k)
  held := fun e m => absurd m List.not_mem_nil
  till := h.till
  covered := Nat.zero_le _

/-! ### After any history -/

section
variable {W P E : Pubkey} {A B C : Bank}

theorem step_follows {L : Ledger} (ne : W ≠ tokenProgram) (far : Distinct P E) (v : Inv L)
    (f : Follows W P E B L)
    (h : Step W P E B C) : ∃ M, Move L M ∧ Follows W P E C M := by
  cases h with
  | foreign x => exact ⟨L, .same L, quiet_follows f (foreign_quiet f.pool x)⟩
  | settled x => exact settling_follows ne f x
  | collected x => exact collecting_follows ne v f x
  | redeemed x => exact redeeming_follows ne far f x
  | passed x => exact ⟨L, .same L, quiet_follows f (passing_quiet ne far f.pool f.till x)⟩
  | founded x => exact ⟨L, .same L, quiet_follows f (founding_quiet far f.pool f.till x)⟩
  | answered x => exact ⟨L, .same L, by rw [answering_same x]; exact f⟩
  | another x => exact ⟨L, .same L, quiet_follows f (another_quiet ne far f.pool f.till x)⟩

/-- **After any history of a fresh pool its accounts follow a ledger** that the model reaches from the empty one. -/
theorem history_follows (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B) :
    ∃ L, Reach Ledger.empty L ∧ Follows W P E B L := by
  induction h with
  | refl => exact ⟨_, .refl _, fresh_follows start⟩
  | step _ x ih =>
    obtain ⟨L, r, f⟩ := ih
    obtain ⟨M, m, g⟩ := step_follows ne far (LpLedger.inv_reach LpLedger.inv_empty r) f x
    exact ⟨M, .step r m, g⟩

/-- **The holders are covered.** After any history of a fresh pool, the balance of its release escrow is at least the recorded
    unpaid amount, and that is at least what any lots of settled epochs, each counted once, can still collect together. Both are
    inequalities: `ks` may leave lots out, and anyone may pay into the escrow. -/
theorem history_covered (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    (ks : List (Pubkey × Pubkey)) (apart : (ks.map Prod.fst).Nodup) (each : ∀ x ∈ ks, Settled W P B x.1 x.2) :
    (ks.map fun x => partOf (B x.1) (B x.2)).sum ≤ ((B P).word Pool.settledUnpaid).toNat ∧
      ((B P).word Pool.settledUnpaid).toNat ≤ (amount (B E)).toNat := by
  obtain ⟨L, r, f⟩ := history_follows ne far start h
  exact f.lots (LpLedger.inv_reach LpLedger.inv_empty r) ks apart each

/-- **Every lot of a settled epoch has its record**, at the address of that epoch, and the balance of the release escrow is at
    least the part that the record gives it. -/
theorem lot_covered (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    {k : Pubkey} (lot : Live W P (B k)) (past : (B k).word Lot.epoch < (B P).word Pool.lockEpoch) :
    ∃ r, Settled W P B k r ∧ partOf (B k) (B r) ≤ (amount (B E)).toNat := by
  obtain ⟨L, -, f⟩ := history_follows ne far start h
  obtain ⟨r, p, x, -⟩ := f.record ((B k).word Lot.epoch) (by rw [← f.epoch]; exact UInt64.lt_iff_toNat_lt.mp past)
  have s : Settled W P B k r := ⟨lot, p, x⟩
  have c := history_covered ne far start h [(k, r)] (by simp) (by simpa using s)
  exact ⟨r, s, Nat.le_trans (by simpa using c.1) c.2⟩

/-- **The premise of the instructions is met**: whenever a state after such a history holds images of the pool, at `x`, and of its
    release escrow, at `y`, that match the stored accounts, the recorded unpaid amount is covered by the escrow's balance. A
    redemption is not given the release escrow, so its account list alone does not establish this. This is the premise `Covered` of
    `collect_keeps_covered`, `settling_keeps_covered` and `settled_covered`. -/
theorem entry_covered (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    {s : SvmState} {x y : UInt64} (pool : image s x = B P) (escrow : image s y = B E) : Covered s x y := by
  obtain ⟨L, -, f⟩ := history_follows ne far start h
  exact covered_at f pool escrow

/-- **A collection after any history pays the lot's part.** That the run holds the images of the pool and of the release escrow
    as they are stored is part of `Collecting`. The release escrow falls by exactly that, as natural numbers, and it
    covers what is unpaid afterwards. -/
theorem collection_paid (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} (c : Collecting W P B C room s t arr program) :
    (held t (role s arr 4)).toNat + partOf (B (nameOf s arr 2)) (B (nameOf s arr 3)) = (held s (role s arr 4)).toNat ∧
      Covered t (role s arr 1) (role s arr 4) := by
  obtain ⟨L, -, f⟩ := history_follows ne far start h
  obtain ⟨atP, -, atE, keys, two, part⟩ := collecting_base ne f c
  rw [part]
  exact (LpCollected.collect_keeps_covered c.input c.own c.stack c.run c.spaced c.lens keys two).2 (covered_at f atP atE)

end

end PerpUpG0004.LpHistory
