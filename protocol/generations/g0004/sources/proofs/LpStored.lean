/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Accounts between two instructions, by public key: owner, length and words as the chain stores them, the image that a run has of
  such an account, and what makes a stored account the pool with the recorded keys. What a step keeps of the pool (`Quiet`) is
  said here of the stored accounts alone. That the instructions keep it is the subject of `LpHistory`.
-/
import PerpUpG0004.LpAccounts

set_option autoImplicit false

namespace PerpUpG0004.LpStored

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.CallFrame (Same)

/-! ### Stored accounts -/

/-- An account as the chain stores it: its owner, the length of its data and the 64-bit word at every offset. A word that does
    not lie inside the data, or that begins behind the first 4,096 bytes, counts as zero. The lamports are left out. -/
structure Stored where
  owner : Pubkey
  size : UInt64
  word : UInt64 → UInt64

/-- The 32 bytes from `o` on. -/
def Stored.name (a : Stored) (o : UInt64) : Pubkey := ⟨a.word o, a.word (o + 8), a.word (o + 16), a.word (o + 24)⟩

/-- All accounts, by public key. -/
abbrev Bank := Pubkey → Stored

/-- The account at `x` as the state `s` holds it. -/
def image (s : SvmState) (x : UInt64) : Stored where
  owner := readPubkey s (x + 40)
  size := s.readU64 (x + 80)
  word := fun o => if o.toNat + 8 ≤ (s.readU64 (x + 80)).toNat ∧ o.toNat ≤ 4096 then s.readU64 (x + 88 + o) else 0

section
variable {s t : SvmState} {x o size : UInt64}

theorem image_word (h : s.readU64 (x + 80) = size) (l : o.toNat + 8 ≤ size.toNat) (l' : o.toNat ≤ 4096) :
    (image s x).word o = s.readU64 (x + 88 + o) := by
  subst h; exact ite_eq_left ⟨l, l'⟩

theorem image_mark (h : s.readU64 (x + 80) = size) (l : 8 ≤ size.toNat) : (image s x).word 0 = s.readU64 (x + 88) := by
  rw [image_word h (by simpa using l) (by decide), UInt64.add_zero]

theorem image_name (h : s.readU64 (x + 80) = size) (l : o.toNat + 32 ≤ size.toNat) (l' : o.toNat ≤ 4000) :
    (image s x).name o = readPubkey s (x + 88 + o) := by
  have e (k : UInt64) (q : k.toNat ≤ 24) : (o + k).toNat = o.toNat + k.toNat := plus (by omega)
  have e1 := e 8 (by decide); have e2 := e 16 (by decide); have e3 := e 24 (by decide)
  have n1 : (8 : UInt64).toNat = 8 := rfl
  have n2 : (16 : UInt64).toNat = 16 := rfl
  have n3 : (24 : UInt64).toNat = 24 := rfl
  unfold Stored.name readPubkey
  rw [image_word h (by omega) (by omega), image_word h (o := o + 8) (by omega) (by omega),
    image_word h (o := o + 16) (by omega) (by omega), image_word h (o := o + 24) (by omega) (by omega)]
  simp only [UInt64.add_assoc]

theorem image_same (h : Same x s t) (a : Account x) : image t x = image s x := by
  have e1 : readPubkey t (x + 40) = readPubkey s (x + 40) := h.key a (by decide)
  have e2 := LpAccounts.length_at h a
  unfold image
  rw [e1, e2]
  congr 1
  funext o
  split
  case isTrue l => exact h.word a l.2
  case isFalse => rfl

/-- An account that was closed has no data. -/
theorem image_empty (h : s.readU64 (x + 80) = 0) : (image s x).size = 0 ∧ (image s x).word 0 = 0 := by
  refine ⟨h, ite_eq_right fun l => ?_⟩
  rw [h] at l
  exact absurd l.1 (by decide)

section
variable {s t : SvmState}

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

end

theorem shut_size (a : Account x) (h : ∀ y : UInt64, x.toNat + 80 ≤ y.toNat ∧ y.toNat < x.toNat + 88 → s.mem y = 0) :
    s.readU64 (x + 80) = 0 := CallFrame.zero_size a h
end

/-! ### The pool -/

/-- The places of the pool record that hold the keys of its accounts other than the release escrow that an order may write. -/
def recorded : List UInt64 :=
  [Pool.shareMint, Pool.market, Pool.portfolio, Pool.feeEscrow, Pool.depositEscrow, Pool.shareEscrow]

theorem recorded_low {o : UInt64} (m : o ∈ recorded) : o.toNat ≤ 400 := by
  simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A pool whose release escrow is `E`, and which records `E` for none of its other accounts. -/
structure PoolOf (W E : Pubkey) (a : Stored) : Prop where
  owner : a.owner = W
  size : a.size = poolSize
  mark : a.word 0 = poolMagic
  escrow : a.name Pool.releaseEscrow = E
  others : ∀ o ∈ recorded, a.name o ≠ E

/-- An account that the Token program owns, with the length of a token account and the authority `P`. Nothing more is said: not
    that it is initialised, nor its mint, a delegate or a close authority. -/
structure Till (P : Pubkey) (a : Stored) : Prop where
  owner : a.owner = tokenProgram
  size : a.size = tokenSize
  authority : a.name Tok.owner = P

def amount (a : Stored) : UInt64 := a.word tokenAmount


/-- The three words of the pool record that nothing uses. The Verifier starts a pool only while they are zero. -/
def reserved : List UInt64 := [Pool.reserved504, Pool.reserved512, Pool.reserved608]

/-- What every step keeps of the pool `P` with the release escrow `E`, from `B` to `C`: that it is the pool with the same escrow,
    which it names for none of its other recorded accounts, the recorded keys, the three reserved words, and the escrow, whose
    balance does not fall. -/
structure Quiet (W P E : Pubkey) (B C : Bank) : Prop where
  pool : PoolOf W E (C P)
  names : ∀ o ∈ recorded, (C P).name o = (B P).name o
  words : ∀ o ∈ reserved, (C P).word o = (B P).word o
  till : Till P (C E)
  least : amount (B E) ≤ amount (C E)

/-- **What other programs do.** Between two instructions of the Wrapper, and seen from `B` to `C`: an account that the Wrapper owns
    keeps its owner and its data, because the runtime lets only the owner change either; and the release escrow keeps Token
    ownership, length and authority (`Till`) and its balance does not fall, because the Token program debits, closes or hands it
    over only with the signature of its authority, its close authority or a delegate. The Verifier checks that the authority is
    the pool and that there is neither of the others. The pool is an address of the Wrapper, for which only the Wrapper can sign.
    A payment into the escrow is allowed. -/
structure Foreign (W P E : Pubkey) (B C : Bank) : Prop where
  kept : ∀ k, (B k).owner = W → C k = B k
  till : Till P (C E)
  least : amount (B E) ≤ amount (C E)

section
variable {W P E : Pubkey} {A B C : Bank}

/-- A step that leaves the pool and its release escrow as they are is quiet. -/
theorem Quiet.same (pool : PoolOf W E (B P)) (till : Till P (B E)) (p : C P = B P) (e : C E = B E) : Quiet W P E B C :=
  ⟨p ▸ pool, fun _ _ => by rw [p], fun _ _ => by rw [p], e ▸ till, by rw [e]; exact UInt64.le_refl _⟩

theorem Quiet.trans (a : Quiet W P E A B) (b : Quiet W P E B C) : Quiet W P E A C :=
  ⟨b.pool, fun o m => (b.names o m).trans (a.names o m), fun o m => (b.words o m).trans (a.words o m), b.till,
    UInt64.le_trans a.least b.least⟩

/-- **What other programs do is quiet.** -/
theorem foreign_quiet (f : PoolOf W E (B P)) (h : Foreign W P E B C) : Quiet W P E B C := by
  have p := h.kept P f.owner
  exact ⟨p ▸ f, fun _ _ => by rw [p], fun _ _ => by rw [p], h.till, h.least⟩
end

end PerpUpG0004.LpStored
