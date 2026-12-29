/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The steps of a pool's history (LpHistory.lean): each is an accepted run of a proved instruction, or something that other
  programs do between the instructions. What the runtime guarantees is written into the steps, one field each, with its source.
  The section before them has what the proofs about the steps share: how the stored accounts and the accounts of a run belong
  together, and who signs.
-/
import PerpUpG0004.LpStored
import PerpUpG0004.LpStart
import PerpUpG0004.LpRequested
import PerpUpG0004.LpLeaving
import PerpUpG0004.LpFounded
import PerpUpG0004.LpRefreshed

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.LpAccounts (role nameOf held)
open PerpUpG0004.LpStored
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths)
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

section
variable {W : Pubkey} {B C : Bank} {s t : SvmState} {arr : UInt64} {n : Nat}

/-- An account that is none of those keeps its image. -/
theorem kept_of (l : Loaded B s arr n) (st : Stores B s t arr n C) {own js : List UInt64}
    (same : ∀ i : UInt64, i.toNat < n → (∀ j ∈ own, nameOf s arr i ≠ nameOf s arr j) →
      (∀ j ∈ js, nameOf s arr i ≠ nameOf s arr j) → image t (role s arr i) = image s (role s arr i))
    {k : Pubkey} (x : ∀ j ∈ own, k ≠ nameOf s arr j) (y : ∀ j ∈ js, k ≠ nameOf s arr j) : C k = B k := by
  by_cases given : ∃ i : UInt64, i.toNat < n ∧ k = nameOf s arr i
  · obtain ⟨i, li, rfl⟩ := given
    rw [st.given i li, ← l i li, same i li x y]
  · exact st.rest k fun i li e => given ⟨i, li, e⟩

/-- Owner, length and mark of a pool, and the key `E` of its release escrow: `PoolOf` without the statement about its other
    accounts. -/
def PoolHead (W E : Pubkey) (a : Stored) : Prop :=
  a.owner = W ∧ a.size = poolSize ∧ a.word 0 = poolMagic ∧ a.name Pool.releaseEscrow = E

/-- What the check of a pool says of the stored account, whatever other keys the pool records. -/
theorem pool_image {x program : UInt64} (h : LpSteps.IsPool s x program) (e : readPubkey s program = W) :
    PoolHead W (readPubkey s (x + 88 + Pool.releaseEscrow)) (image s x) :=
  ⟨h.1.trans e, h.2.1, (image_mark h.2.1 (by decide)).trans h.2.2, image_name h.2.1 (by decide) (by decide)⟩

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

/-- A pool that kept its header and its first 432 data bytes kept every key in them. -/
theorem name_kept {x o : UInt64} (size : (image s x).size = poolSize) (a : Account x) (hd : Heading x s t)
    (words : ∀ o : UInt64, o.toNat + 8 ≤ 432 → t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o)) (l : o.toNat ≤ 400) :
    (image t x).name o = (image s x).name o := by
  have z := (heading_kept a hd).2.trans size
  have word {o : UInt64} (l : o.toNat + 8 ≤ 432) : (image t x).word o = (image s x).word o := by
    have p : poolSize.toNat = 640 := rfl
    rw [image_word z (by omega) (by omega), image_word size (by omega) (by omega)]; exact words o l
  have e (k : UInt64) (q : k.toNat ≤ 24) : (o + k).toNat = o.toNat + k.toNat := plus (by omega)
  have e1 := e 8 (by decide); have e2 := e 16 (by decide); have e3 := e 24 (by decide)
  have n1 : (8 : UInt64).toNat = 8 := rfl
  have n2 : (16 : UInt64).toNat = 16 := rfl
  have n3 : (24 : UInt64).toNat = 24 := rfl
  unfold Stored.name
  rw [word (by omega), word (by omega), word (by omega), word (by omega)]

/-- And it is still that pool. -/
theorem pool_kept {E : Pubkey} {x : UInt64} (h : PoolOf W E (image s x)) (a : Account x) (hd : Heading x s t)
    (words : ∀ o : UInt64, o.toNat + 8 ≤ 432 → t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o)) : PoolOf W E (image t x) := by
  obtain ⟨own, size⟩ := heading_kept a hd
  have z := size.trans h.size
  have mark : (image t x).word 0 = (image s x).word 0 := by
    rw [image_word z (by decide) (by decide), image_word h.size (by decide) (by decide)]; exact words 0 (by decide)
  exact ⟨own.trans h.owner, z, mark.trans h.mark, (name_kept h.size a hd words (by decide)).trans h.escrow, fun o m => by
    rw [name_kept h.size a hd words (recorded_low m)]; exact h.others o m⟩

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

/-- An accepted run on the pool `P` of one of the nine instructions of `LpLeaving.Accepted`: `SettleFees`,
    `ClaimFees`, `CollectLpRequest`, `CancelLpRequest`, `RedeemResolved`, `RecoverOrphan`, `RequestDeposit`, `RequestRedeem` or
    `ExecuteLpRequest` for a request of either kind. -/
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
  mute : Mute P E s arr program n

/-- An accepted run of `Graduate` or `ReserveMarket` (`LpFounded.Accepted`) while the pool `P` is there. That none of the accounts
    that it creates is the pool or its release escrow follows from the checks of the program. -/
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

/-- An accepted run of `AssertPortfolio` for any portfolio and any market. -/
structure Asserting (B C : Bank) (s t : SvmState) (arr data : UInt64) : Prop where
  run : assertPortfolio (role s arr 0) (role s arr 1) data s = .ok () t
  loaded : Loaded B s arr 2
  stores : Stores B s t arr 2 C

/-- An accepted run of `RefreshIfStale` for any market. That the market is neither a pool nor its release escrow follows from the
    checks of the program. -/
structure Refreshing (B C : Bank) (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) : Prop where
  run : refreshIfStale arr s = .ok () t
  input : Input s arr 5
  stack : 1000 ≤ s.stackSp.toNat
  spaced : Spaced room s arr 5
  lens : Lengths room s arr 5
  loaded : Loaded B s arr 5
  stores : Stores B s t arr 5 C

/-- One step of the pool `P` with the release escrow `E`, from the stored accounts `B` to `C`: something that other programs do, or
    an accepted run of an instruction of the Wrapper, on this pool or on another. An instruction on another pool `Q` has the
    premises that it has as a step of the history of `Q`, and those of `Elsewhere`. -/
inductive Step (W P E : Pubkey) (B C : Bank) : Prop where
  | foreign : Foreign W P E B C → Step W P E B C
  | passed {room : UInt64 → Nat} {s t : SvmState} {arr program p : UInt64} {n : Nat} {own bound js : List UInt64} :
      Passing W P E B C room s t arr program n p own bound js → Step W P E B C
  | founded {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} {n : Nat} {own bound js : List UInt64} :
      Founding W P E B C room s t arr program n own bound js → Step W P E B C
  | answered {s t : SvmState} {arr input : UInt64} : Answering B C s t arr input → Step W P E B C
  | asserted {s t : SvmState} {arr data : UInt64} : Asserting B C s t arr data → Step W P E B C
  | refreshed {room : UInt64 → Nat} {s t : SvmState} {arr : UInt64} : Refreshing B C room s t arr → Step W P E B C
  | another {Q F : Pubkey} {room : UInt64 → Nat} {s t : SvmState} {arr program p : UInt64} {n : Nat}
      {own bound js : List UInt64} : Passing W Q F B C room s t arr program n p own bound js →
      Elsewhere P E Q B s arr program n → Step W P E B C

/-- Any number of steps, in any order; each begins with the accounts that the one before left. -/
inductive History (W P E : Pubkey) : Bank → Bank → Prop where
  | refl (B : Bank) : History W P E B B
  | step {A B C : Bank} : History W P E A B → Step W P E B C → History W P E A C

end PerpUpG0004.LpHistory
