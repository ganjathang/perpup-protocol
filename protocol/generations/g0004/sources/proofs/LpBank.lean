/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The accounts of one pool between two instructions, by public key, and the ledger that they follow. What a step must keep is
  said here of the stored accounts alone. That the instructions keep it is the subject of `LpHistory`.
-/
import PerpUpG0004.LpAddress
import PerpUpG0004.LpLedger

set_option autoImplicit false

namespace PerpUpG0004.LpBank

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram Closed)
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpAddress (Place)
open PerpUpG0004.LpLedger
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

/-- The key of the account at position `i`. -/
def nameOf (s : SvmState) (arr i : UInt64) : Pubkey := readPubkey s (role s arr i + 8)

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
  have e2 := LpCollected.length_at h a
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

theorem shut_size (a : Account x) (h : ∀ y : UInt64, x.toNat + 80 ≤ y.toNat ∧ y.toNat < x.toNat + 88 → s.mem y = 0) :
    s.readU64 (x + 80) = 0 := by
  have big := a.2
  have e (k : UInt64) (q : k.toNat < 88) : (x + k).toNat = x.toNat + k.toNat := plus (by omega)
  have z (k : UInt64) (q : 80 ≤ k.toNat ∧ k.toNat < 88) : s.mem (x + k) = 0 := h _ (by rw [e k q.2]; omega)
  have z0 := z 80 (by decide); have z1 := z 81 (by decide); have z2 := z 82 (by decide); have z3 := z 83 (by decide)
  have z4 := z 84 (by decide); have z5 := z 85 (by decide); have z6 := z 86 (by decide); have z7 := z 87 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.add_assoc]
  simp only [show (80 : UInt64) + 4 = 84 from rfl, show (80 : UInt64) + 1 = 81 from rfl, show (80 : UInt64) + 2 = 82 from rfl,
    show (80 : UInt64) + 3 = 83 from rfl, show (80 : UInt64) + (4 + 1) = 85 from rfl,
    show (80 : UInt64) + (4 + 2) = 86 from rfl, show (80 : UInt64) + (4 + 3) = 87 from rfl, z0, z1, z2, z3, z4, z5, z6, z7]
  rfl
end

/-! ### Which accounts count -/

/-- The mark of a lot or of an epoch record, in an account of the program `W`. -/
def Marked (W : Pubkey) (a : Stored) : Prop := a.owner = W ∧ (a.word 0 = lotMagic ∨ a.word 0 = epochEndMagic)

/-- A lot of the pool `P` that holds shares. -/
structure Live (W P : Pubkey) (a : Stored) : Prop where
  owner : a.owner = W
  size : a.size = lotSize
  mark : a.word 0 = lotMagic
  pool : a.name Lot.pool = P
  holds : a.word Lot.lock ≠ 0

/-- A record of the epoch `n`. -/
structure Record (W : Pubkey) (n : UInt64) (a : Stored) : Prop where
  owner : a.owner = W
  size : a.size = epochEndSize
  mark : a.word 0 = epochEndMagic
  epoch : a.word End.epoch = n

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

theorem Live.marked {W P : Pubkey} {a : Stored} (h : Live W P a) : Marked W a := ⟨h.owner, .inl h.mark⟩
theorem Record.marked {W : Pubkey} {n : UInt64} {a : Stored} (h : Record W n a) : Marked W a := ⟨h.owner, .inr h.mark⟩
theorem PoolOf.unmarked {W E : Pubkey} {a : Stored} (h : PoolOf W E a) : ¬ Marked W a := fun m => by
  have k := h.mark
  rcases m.2 with e | e <;> rw [e] at k <;> exact absurd k (by decide)
theorem Record.dead {W P : Pubkey} {n : UInt64} {a : Stored} (h : Record W n a) : ¬ Live W P a := fun l =>
  absurd (h.size.symm.trans l.size) (by decide)
theorem empty_unmarked {W : Pubkey} {a : Stored} (h : a.word 0 = 0) : ¬ Marked W a := fun m => by
  rcases m.2 with e | e <;> rw [h] at e <;> exact absurd e (by decide)

/-! ### The accounts and the ledger -/

/-- The entry of the ledger that a lot is. -/
def entryOf (k : Pubkey) (a : Stored) : Entry :=
  ⟨k, (a.word Lot.epoch).toNat, (a.word Lot.start).toNat, (a.word Lot.lock).toNat⟩

/-- The accounts of the pool `P` of the program `W`, with the release escrow `E`, follow the ledger `L`. -/
structure Follows (W P E : Pubkey) (B : Bank) (L : Ledger) : Prop where
  pool : PoolOf W E (B P)
  locked : ((B P).word Pool.lockedShares).toNat = L.locked
  epoch : ((B P).word Pool.lockEpoch).toNat = L.epoch
  unpaid : ((B P).word Pool.settledUnpaid).toNat = L.unpaid
  /-- Every settled epoch has its record at its address, with the shares and the payment of the ledger. -/
  record : ∀ n : UInt64, n.toNat < L.epoch → ∃ k, Place W P n k ∧ Record W n (B k) ∧
    L.record n.toNat = some (((B k).word End.shares).toNat, ((B k).word End.payment).toNat)
  /-- No other epoch has one. -/
  future : ∀ (n : UInt64) (k : Pubkey), L.epoch ≤ n.toNat → Place W P n k → ¬ Record W n (B k)
  /-- The lots that hold shares are those that the ledger lists. -/
  listed : ∀ k, Live W P (B k) → entryOf k (B k) ∈ L.opened
  held : ∀ e ∈ L.opened, Live W P (B e.key) ∧ entryOf e.key (B e.key) = e
  till : Till P (B E)
  covered : L.unpaid ≤ (amount (B E)).toNat

/-- From `B` to `C`, an account with a mark stays, and none gets one, except those in `X`. -/
def Moved (W : Pubkey) (X : Pubkey → Prop) (B C : Bank) : Prop :=
  ∀ k, ¬ X k → (Marked W (B k) → C k = B k) ∧ (¬ Marked W (B k) → ¬ Marked W (C k))

section
variable {W P E : Pubkey} {B C : Bank} {L : Ledger} {X : Pubkey → Prop}

theorem Moved.back (m : Moved W X B C) {k : Pubkey} (x : ¬ X k) (h : Marked W (C k)) : C k = B k :=
  (m k x).1 (Classical.byContradiction fun no => (m k x).2 no h)

/-- What the records need of a step that settles nothing. -/
theorem Follows.records {M : Ledger} (f : Follows W P E B L) (m : Moved W X B C) (e : M.epoch = L.epoch)
    (r : M.record = L.record) (x : ∀ k, X k → ∀ n, ¬ Record W n (B k) ∧ ¬ Record W n (C k)) :
    (∀ n : UInt64, n.toNat < M.epoch → ∃ k, Place W P n k ∧ Record W n (C k) ∧
      M.record n.toNat = some (((C k).word End.shares).toNat, ((C k).word End.payment).toNat)) ∧
    ∀ (n : UInt64) (k : Pubkey), M.epoch ≤ n.toNat → Place W P n k → ¬ Record W n (C k) := by
  rw [e, r]
  refine ⟨fun n l => ?_, fun n k l p h => ?_⟩
  · obtain ⟨k, p, h, w⟩ := f.record n l
    have same := (m k fun q => (x k q n).1 h).1 h.marked
    exact ⟨k, p, by rw [same]; exact h, by rw [same]; exact w⟩
  · have same := m.back (fun q => (x k q n).2 h) h.marked
    exact f.future n k l p (by rw [← same]; exact h)

/-- What every step that is not one of the three must keep of the accounts of a pool: that the pool is one, with the key of its
    escrow, which it names for none of its other recorded accounts (`PoolOf`); its three words; every record of the pool, every
    lot of the pool that holds shares, and that there are no others; and the release escrow keeps Token ownership, length and
    authority (`Till`) and its balance does not fall. -/
structure Quiet (W P E : Pubkey) (B C : Bank) : Prop where
  pool : PoolOf W E (C P)
  locked : (C P).word Pool.lockedShares = (B P).word Pool.lockedShares
  epoch : (C P).word Pool.lockEpoch = (B P).word Pool.lockEpoch
  unpaid : (C P).word Pool.settledUnpaid = (B P).word Pool.settledUnpaid
  record : ∀ n k, Place W P n k → Record W n (B k) → Record W n (C k) ∧ (C k).word End.shares = (B k).word End.shares ∧
    (C k).word End.payment = (B k).word End.payment
  unsettled : ∀ n k, Place W P n k → Record W n (C k) → Record W n (B k)
  lots : ∀ k, Live W P (B k) → Live W P (C k) ∧ entryOf k (C k) = entryOf k (B k)
  unlocked : ∀ k, Live W P (C k) → Live W P (B k)
  till : Till P (C E)
  least : amount (B E) ≤ amount (C E)

/-- **A quiet step leaves the ledger.** -/
theorem quiet_follows (f : Follows W P E B L) (q : Quiet W P E B C) : Follows W P E C L where
  pool := q.pool
  locked := by rw [q.locked]; exact f.locked
  epoch := by rw [q.epoch]; exact f.epoch
  unpaid := by rw [q.unpaid]; exact f.unpaid
  record := fun n l => by
    obtain ⟨k, p, h, w⟩ := f.record n l
    obtain ⟨a, b, c⟩ := q.record n k p h
    exact ⟨k, p, a, by rw [b, c]; exact w⟩
  future := fun n k l p h => f.future n k l p (q.unsettled n k p h)
  listed := fun k h => by
    have b := q.unlocked k h
    rw [(q.lots k b).2]; exact f.listed k b
  held := fun e m => by
    obtain ⟨a, b⟩ := f.held e m
    exact ⟨(q.lots _ a).1, (q.lots _ a).2.trans b⟩
  till := q.till
  covered := Nat.le_trans f.covered (UInt64.le_iff_toNat_le.mp q.least)

/-- **What other programs do.** Between two instructions of the Wrapper, and seen from `B` to `C`:
    an account that the Wrapper owns keeps its owner and its data, because the runtime lets only the owner change either;
    an account that comes to the Wrapper from another program holds zeros, because the runtime lets an account be given away
    only with zeroed data; and the release escrow keeps Token ownership, length and authority (`Till`) and its balance does not
    fall, because the Token program debits, closes or hands it over only with the signature of its authority, its close
    authority or a delegate. The Verifier checks that the authority is the pool and that there is neither of the others. The
    pool is an address of the Wrapper, for which only the Wrapper can sign. A payment into the escrow is allowed. -/
structure Foreign (W P E : Pubkey) (B C : Bank) : Prop where
  kept : ∀ k, (B k).owner = W → C k = B k
  gained : ∀ k, (B k).owner ≠ W → (C k).owner = W → ∀ o, (C k).word o = 0
  till : Till P (C E)
  least : amount (B E) ≤ amount (C E)

theorem Foreign.moved (h : Foreign W P E B C) : Moved W (fun _ => False) B C := fun k _ => by
  refine ⟨fun m => h.kept k m.1, fun no m => ?_⟩
  by_cases o : (B k).owner = W
  · exact no (h.kept k o ▸ m)
  · exact empty_unmarked (h.gained k o m.1 0) m

/-- What a step leaves that moves nothing but accounts that are neither lots of the pool with shares nor records at an address of
    the pool. -/
theorem Moved.quiet_at (m : Moved W X B C) (pool : PoolOf W E (C P))
    (locked : (C P).word Pool.lockedShares = (B P).word Pool.lockedShares)
    (epoch : (C P).word Pool.lockEpoch = (B P).word Pool.lockEpoch)
    (unpaid : (C P).word Pool.settledUnpaid = (B P).word Pool.settledUnpaid) (till : Till P (C E))
    (least : amount (B E) ≤ amount (C E))
    (x : ∀ k, X k → (∀ n, Place W P n k → ¬ Record W n (B k) ∧ ¬ Record W n (C k)) ∧ ¬ Live W P (B k) ∧ ¬ Live W P (C k)) :
    Quiet W P E B C where
  pool := pool
  locked := locked
  epoch := epoch
  unpaid := unpaid
  record := fun n k p h => by
    rw [(m k fun q => ((x k q).1 n p).1 h).1 h.marked]; exact ⟨h, rfl, rfl⟩
  unsettled := fun n k p h => by
    rw [← m.back (fun q => ((x k q).1 n p).2 h) h.marked]; exact h
  lots := fun k h => by
    rw [(m k fun q => (x k q).2.1 h).1 h.marked]; exact ⟨h, rfl⟩
  unlocked := fun k h => by
    rw [← m.back (fun q => (x k q).2.2 h) h.marked]; exact h
  till := till
  least := least

/-- The same for accounts that are no records at any address. -/
theorem Moved.quiet (m : Moved W X B C) (pool : PoolOf W E (C P))
    (locked : (C P).word Pool.lockedShares = (B P).word Pool.lockedShares)
    (epoch : (C P).word Pool.lockEpoch = (B P).word Pool.lockEpoch)
    (unpaid : (C P).word Pool.settledUnpaid = (B P).word Pool.settledUnpaid) (till : Till P (C E))
    (least : amount (B E) ≤ amount (C E))
    (x : ∀ k, X k → (∀ n, ¬ Record W n (B k) ∧ ¬ Record W n (C k)) ∧ ¬ Live W P (B k) ∧ ¬ Live W P (C k)) :
    Quiet W P E B C :=
  m.quiet_at pool locked epoch unpaid till least fun k q => ⟨fun n _ => (x k q).1 n, (x k q).2⟩

/-- **What other programs do is quiet.** -/
theorem foreign_quiet (f : PoolOf W E (B P)) (h : Foreign W P E B C) : Quiet W P E B C := by
  have p := h.kept P f.owner
  exact h.moved.quiet (by rw [p]; exact f) (by rw [p]) (by rw [p]) (by rw [p]) h.till h.least fun _ no => no.elim

/-- **A settlement.** The record of the ledger's epoch `n` appears at its address, the pool's words are those after the
    settlement, and the escrow covers them. -/
theorem settle_follows {n paid : UInt64} {R : Pubkey} (f : Follows W P E B L) (m : Moved W (fun k => k = P ∨ k = R) B C)
    (at_ : n = (B P).word Pool.lockEpoch) (place : Place W P n R) (absent : (B R).size = 0)
    (pool : PoolOf W E (C P)) (locked : (C P).word Pool.lockedShares = 0) (epoch : ((C P).word Pool.lockEpoch).toNat = n.toNat + 1)
    (unpaid : ((C P).word Pool.settledUnpaid).toNat = ((B P).word Pool.settledUnpaid).toNat + paid.toNat)
    (made : Record W n (C R)) (shares : (C R).word End.shares = (B P).word Pool.lockedShares)
    (payment : (C R).word End.payment = paid)
    (till : Till P (C E)) (covered : ((C P).word Pool.settledUnpaid).toNat ≤ (amount (C E)).toNat) :
    Follows W P E C (L.settle paid.toNat) := by
  have now : n.toNat = L.epoch := by rw [at_]; exact f.epoch
  have fresh (k : Pubkey) (h : k = P ∨ k = R) : (∀ i, ¬ Record W i (B k)) ∧ ¬ Live W P (B k) := by
    rcases h with rfl | rfl
    · exact ⟨fun i h => f.pool.unmarked h.marked, fun h => f.pool.unmarked h.marked⟩
    · exact ⟨fun i h => absurd (absent.symm.trans h.size) (by decide), fun h => absurd (absent.symm.trans h.size) (by decide)⟩
  have lots (k : Pubkey) (h : Live W P (C k)) : C k = B k := m.back (fun q => by
    rcases q with rfl | rfl
    · exact pool.unmarked h.marked
    · exact made.dead h) h.marked
  refine ⟨pool, by rw [locked]; rfl, by rw [epoch, now]; rfl, by rw [unpaid, f.unpaid]; rfl, fun i l => ?_, fun i k l p h => ?_,
    fun k h => ?_, fun e me => ?_, till, ?_⟩
  · change i.toNat < L.epoch + 1 at l
    show ∃ k, _ ∧ _ ∧ update L.record L.epoch (some (L.locked, paid.toNat)) i.toNat = _
    by_cases q : i.toNat = L.epoch
    · obtain rfl : i = n := UInt64.toNat_inj.mp (q.trans now.symm)
      refine ⟨R, place, made, ?_⟩
      rw [q, update_same, shares, payment, f.locked]
    · obtain ⟨k, p, h, w⟩ := f.record i (by omega)
      have same := (m k fun x => (fresh k x).1 i h).1 h.marked
      exact ⟨k, p, by rw [same]; exact h, by rw [update_other _ _ q, same]; exact w⟩
  · change L.epoch + 1 ≤ i.toNat at l
    by_cases x : k = P ∨ k = R
    · rcases x with rfl | rfl
      · exact pool.unmarked h.marked
      · have := h.epoch.symm.trans made.epoch
        subst this; omega
    · have same := m.back x h.marked
      exact f.future i k (by omega) p (by rw [← same]; exact h)
  · have same := lots k h
    rw [same]; exact f.listed k (by rw [← same]; exact h)
  · obtain ⟨a, b⟩ := f.held e me
    have same := (m _ fun x => (fresh _ x).2 a).1 a.marked
    rw [same]; exact ⟨a, b⟩
  · show L.unpaid + paid.toNat ≤ _
    rw [← f.unpaid, ← unpaid]; exact covered

/-- What the record `r` pays to the lot `a`: the program's part of the payment, as a natural number (`LpCollected.due_exact`). -/
def partOf (a r : Stored) : Nat :=
  LpModel.lotDue (a.word Lot.start).toNat (a.word Lot.lock).toNat (r.word End.shares).toNat (r.word End.payment).toNat

/-- The record that stands at an epoch's address is the ledger's. -/
theorem Follows.found (f : Follows W P E B L) {n : UInt64} {R : Pubkey} (place : Place W P n R) (r : Record W n (B R)) :
    n.toNat < L.epoch ∧ L.record n.toNat = some (((B R).word End.shares).toNat, ((B R).word End.payment).toNat) := by
  have l : n.toNat < L.epoch := Nat.lt_of_not_le fun l => f.future n R l place r
  obtain ⟨k, p, -, w⟩ := f.record n l
  rw [p.one place] at w
  exact ⟨l, w⟩

theorem Follows.due (f : Follows W P E B L) {k R : Pubkey} (place : Place W P ((B k).word Lot.epoch) R)
    (r : Record W ((B k).word Lot.epoch) (B R)) : dueOf L (entryOf k (B k)) = partOf (B k) (B R) := by
  unfold dueOf entryOf
  dsimp only
  rw [(f.found place r).2]; rfl

/-- **A collection.** The lot `K` is gone, the unpaid amount is lower by the lot's part, and the escrow covers it. -/
theorem collect_follows {K R : Pubkey} (v : Inv L) (f : Follows W P E B L) (m : Moved W (fun k => k = P ∨ k = K) B C)
    (lot : Live W P (B K)) (place : Place W P ((B K).word Lot.epoch) R) (rec : Record W ((B K).word Lot.epoch) (B R))
    (gone : ¬ Marked W (C K)) (pool : PoolOf W E (C P)) (locked : (C P).word Pool.lockedShares = (B P).word Pool.lockedShares)
    (epoch : (C P).word Pool.lockEpoch = (B P).word Pool.lockEpoch)
    (unpaid : ((C P).word Pool.settledUnpaid).toNat + partOf (B K) (B R) = ((B P).word Pool.settledUnpaid).toNat)
    (till : Till P (C E)) (covered : ((C P).word Pool.settledUnpaid).toNat ≤ (amount (C E)).toNat) :
    ∃ M, Move L M ∧ Follows W P E C M := by
  have member := f.listed K lot
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  have held : L.opened.Perm (entryOf K (B K) :: (before ++ after)) := split ▸ List.perm_middle
  have at_ := (f.found place rec).2
  have least : LpModel.lotDue (entryOf K (B K)).start (entryOf K (B K)).lock ((B R).word End.shares).toNat
      ((B R).word End.payment).toNat ≤ L.unpaid := by
    show partOf (B K) (B R) ≤ _
    rw [← f.unpaid]; omega
  have x (k : Pubkey) (h : k = P ∨ k = K) (n : UInt64) : ¬ Record W n (B k) ∧ ¬ Record W n (C k) := by
    rcases h with rfl | rfl
    · exact ⟨fun h => f.pool.unmarked h.marked, fun h => pool.unmarked h.marked⟩
    · exact ⟨fun h => h.dead lot, fun h => gone h.marked⟩
  obtain ⟨r1, r2⟩ := f.records (M := L.collect (entryOf K (B K)) (before ++ after)
    (LpModel.lotDue (entryOf K (B K)).start (entryOf K (B K)).lock ((B R).word End.shares).toNat ((B R).word End.payment).toNat))
    m rfl rfl x
  refine ⟨_, Move.collect L (entryOf K (B K)) (before ++ after) _ _ held at_ least, pool, by rw [locked]; exact f.locked,
    by rw [epoch]; exact f.epoch, ?_, r1, r2, fun k h => ?_, fun e me => ?_, till, ?_⟩
  · show _ = L.unpaid - partOf (B K) (B R)
    rw [← f.unpaid]; omega
  · have ne : ¬ (k = P ∨ k = K) := fun q => by
      rcases q with rfl | rfl
      · exact pool.unmarked h.marked
      · exact gone h.marked
    have same := m.back ne h.marked
    rw [same]
    have old := f.listed k (by rw [← same]; exact h)
    rcases List.mem_cons.mp (held.mem_iff.mp old) with q | q
    · exact absurd (.inr (congrArg Entry.key q)) ne
    · exact q
  · change e ∈ before ++ after at me
    have other : K ≠ e.key := (List.pairwise_cons.mp ((held.pairwise_iff Ne.symm).mp v.keys)).1 e me
    obtain ⟨a, b⟩ := f.held e (held.mem_iff.mpr (List.mem_cons_of_mem _ me))
    have same := (m e.key fun q => by
      rcases q with q | q
      · rw [q] at a; exact f.pool.unmarked a.marked
      · exact other q.symm).1 a.marked
    rw [same]; exact ⟨a, b⟩
  · show L.unpaid - partOf (B K) (B R) ≤ _
    rw [← f.unpaid]; omega

/-- **A lock.** The lot `K`, which held no share, holds `len` of them from the pool's count on. -/
theorem lock_follows {K : Pubkey} {len : UInt64} (f : Follows W P E B L) (m : Moved W X B C) (own : X P ∧ X K)
    (x : ∀ k, X k → (∀ n, ¬ Record W n (B k) ∧ ¬ Record W n (C k)) ∧ ¬ Live W P (B k) ∧
      (k ≠ K → ¬ Live W P (C k)))
    (some' : len ≠ 0) (lot : Live W P (C K)) (start : (C K).word Lot.start = (B P).word Pool.lockedShares)
    (at_ : (C K).word Lot.epoch = (B P).word Pool.lockEpoch) (size : (C K).word Lot.lock = len) (pool : PoolOf W E (C P))
    (locked : ((C P).word Pool.lockedShares).toNat = ((B P).word Pool.lockedShares).toNat + len.toNat)
    (epoch : (C P).word Pool.lockEpoch = (B P).word Pool.lockEpoch)
    (unpaid : (C P).word Pool.settledUnpaid = (B P).word Pool.settledUnpaid)
    (till : Till P (C E)) (least : amount (B E) ≤ amount (C E)) :
    Move L (L.lock K len.toNat) ∧ Follows W P E C (L.lock K len.toNat) := by
  have positive : 0 < len.toNat := Nat.pos_of_ne_zero fun z => some' (UInt64.toNat_inj.mp z)
  have free : ∀ e ∈ L.opened, e.key ≠ K := fun e me q => (x K own.2).2.1 (q ▸ (f.held e me).1)
  obtain ⟨r1, r2⟩ := f.records (M := L.lock K len.toNat) m rfl rfl fun k h => (x k h).1
  have new : entryOf K (C K) = ⟨K, L.epoch, L.locked, len.toNat⟩ := by
    unfold entryOf; rw [start, at_, size, f.epoch, f.locked]
  refine ⟨Move.lock L K _ positive free, pool, by rw [locked, f.locked]; rfl, by rw [epoch]; exact f.epoch,
    by rw [unpaid]; exact f.unpaid, r1, r2, fun k h => ?_, fun e me => ?_, till,
    Nat.le_trans f.covered (UInt64.le_iff_toNat_le.mp least)⟩
  · show _ ∈ _ :: L.opened
    by_cases q : k = K
    · subst q; rw [new]; exact List.mem_cons_self
    · have same := m.back (fun xk => (x k xk).2.2 q h) h.marked
      rw [same]
      exact List.mem_cons_of_mem _ (f.listed k (by rw [← same]; exact h))
  · change e ∈ _ :: L.opened at me
    rcases List.mem_cons.mp me with rfl | me
    · exact ⟨lot, new⟩
    · obtain ⟨a, b⟩ := f.held e me
      have same := (m e.key fun xk => (x _ xk).2.1 a).1 a.marked
      rw [same]; exact ⟨a, b⟩
end

/-! ### What following the ledger says of the accounts -/

/-- A sum over entries with different keys, each one of `all`, is at most the sum over `all`. -/
theorem sum_some (g : Entry → Nat) : ∀ (part all : List Entry),
    part.Pairwise (fun a b => a.key ≠ b.key) → (∀ x ∈ part, x ∈ all) →
    (part.map g).sum ≤ (all.map g).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, all, apart, inside => by
    obtain ⟨before, after, e⟩ := List.append_of_mem (inside a List.mem_cons_self)
    obtain ⟨different, tail⟩ := List.pairwise_cons.mp apart
    have z := sum_some g rest (before ++ after) tail fun x m => by
      have n := inside x (List.mem_cons_of_mem _ m)
      rw [e, List.mem_append, List.mem_cons] at n
      rw [List.mem_append]
      rcases n with n | rfl | n
      · exact .inl n
      · exact absurd rfl (different x m)
      · exact .inr n
    rw [e]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at z ⊢
    omega

/-- `k` is a lot of the pool that holds shares of a settled epoch, and `r` is the record of that epoch. -/
structure Settled (W P : Pubkey) (B : Bank) (k r : Pubkey) : Prop where
  lot : Live W P (B k)
  place : Place W P ((B k).word Lot.epoch) r
  record : Record W ((B k).word Lot.epoch) (B r)

/-- **The lots of settled epochs together.** For any lots with different keys, their parts add up to at most the recorded
    unpaid amount, and that is at most the balance of the release escrow. -/
theorem Follows.lots {W P E : Pubkey} {B : Bank} {L : Ledger} (f : Follows W P E B L) (v : Inv L) (ks : List (Pubkey × Pubkey))
    (apart : (ks.map Prod.fst).Nodup) (each : ∀ x ∈ ks, Settled W P B x.1 x.2) :
    (ks.map fun x => partOf (B x.1) (B x.2)).sum ≤ ((B P).word Pool.settledUnpaid).toNat ∧
      ((B P).word Pool.settledUnpaid).toNat ≤ (amount (B E)).toNat := by
  refine ⟨?_, by rw [f.unpaid]; exact f.covered⟩
  have same : (ks.map fun x => partOf (B x.1) (B x.2)) = (ks.map fun x => entryOf x.1 (B x.1)).map (dueOf L) := by
    rw [List.map_map]
    refine List.map_congr_left fun x m => ?_
    exact (f.due (each x m).place (each x m).record).symm
  rw [same, f.unpaid]
  refine Nat.le_trans (sum_some (dueOf L) _ L.opened ?_ fun e m => ?_) (holders_covered v)
  · rw [List.pairwise_map]
    exact List.pairwise_map.mp apart
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    exact f.listed _ (each x mx).lot

end PerpUpG0004.LpBank
