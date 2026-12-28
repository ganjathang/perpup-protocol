/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Steps of the Wrapper's instructions for the pool's shares: what its checks read, what they leave on the stack, a payment
  out of an escrow as one call to the Token program, and the closing of a lot. The functions are those of the released line,
  and so is this reasoning, except that a payment is framed by the accounts the call names (`CallRules.Frames`) and not by
  an assumption about the called program.
-/
import PerpUpG0004.Wrapper.LpCollect
import PerpUpG0004.CallRules

set_option autoImplicit false

namespace PerpUpG0004.LpSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.CallRules (Frames frames_call asks_writes Steady steady_call)

/-! ### Checks that change nothing -/

theorem acc_ok {arr i v : UInt64} {s t : SvmState} : acc arr i s = .ok v t ↔ v = s.readU64 (arr + 8 * i) ∧ t = s := load64_ok

theorem equal_ok {p q e : UInt64} {u : Unit} {s t : SvmState} :
    (do SolanaM.require (← pubkeyEq p q) e : SolanaM Unit) s = .ok u t ↔ readPubkey s p = readPubkey s q ∧ t = s := by
  simp only [bind_ok, pubkeyEq_ok_iff, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩

theorem key_ok {a key e : UInt64} {u : Unit} {s t : SvmState} :
    requireKey a key e s = .ok u t ↔ readPubkey s (a + 8) = readPubkey s key ∧ t = s := equal_ok

theorem signed_ok {a : UInt64} {u : Unit} {s t : SvmState} : requireSigned a s = .ok u t ↔ s.readU8 (a + 1) ≠ 0 ∧ t = s := by
  simp only [requireSigned, bind_ok, signer_ok, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨by simpa using h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, by simpa using h, rfl⟩

theorem writes_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : Wrapper.requireWritable a s = .ok u t) : t = s := by
  simp only [Wrapper.requireWritable, bind_ok, writable_ok, require_ok] at h
  obtain ⟨_, _, ⟨-, rfl⟩, -, rfl⟩ := h; rfl

theorem is_ok {p a b c d : UInt64} {r : Bool} {s t : SvmState} :
    keyIs p a b c d s = .ok r t ↔ r = decide (readPubkey s p = ⟨a, b, c, d⟩) ∧ t = s := by
  have e : (s.readU64 p == a && s.readU64 (p + 8) == b && s.readU64 (p + 16) == c && s.readU64 (p + 24) == d)
      = decide (readPubkey s p = ⟨a, b, c, d⟩) := by
    rw [Bool.eq_iff_iff]; simp [readPubkey, and_assoc]
  simp only [keyIs, bind_ok, load64_ok, pure_ok, UInt64.add_zero]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨e, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, e.symm, rfl⟩

/-- The Token program and the quote mint that the release was built with. -/
abbrev tokenProgram : Pubkey := ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
abbrev quoteMint : Pubkey := ⟨QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3⟩

theorem token_ok {a : UInt64} {u : Unit} {s t : SvmState} : requireTokenProgram a s = .ok u t ↔ readPubkey s (a + 8) = tokenProgram ∧ t = s := by
  simp only [requireTokenProgram, bind_ok, is_ok, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩

theorem quote_ok {a : UInt64} {u : Unit} {s t : SvmState} : requireQuoteMint a s = .ok u t ↔ readPubkey s (a + 8) = quoteMint ∧ t = s := by
  simp only [requireQuoteMint, bind_ok, is_ok, require_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩

/-- `a` is a token account of `mint` that `owner` controls and that is not frozen: Token program, 165 bytes, mint, owner, state. -/
def Usable (s : SvmState) (a : UInt64) (mint owner : Pubkey) : Prop :=
  readPubkey s (a + 40) = tokenProgram ∧ s.readU64 (a + 80) = tokenSize ∧ readPubkey s (a + 88) = mint ∧
    readPubkey s (a + 88 + Tok.owner) = owner ∧ s.readU8 (a + 88 + Tok.state) = 1

theorem mint_ok {a mint : UInt64} {r : Bool} {s t : SvmState} (h : holdsMint a mint s = .ok r t) :
    t = s ∧ (r = true → readPubkey s (a + 40) = tokenProgram ∧ s.readU64 (a + 80) = tokenSize ∧ readPubkey s (a + 88) = readPubkey s (mint + 8)) := by
  steps [holdsMint, is_ok] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
  · rename_i c
    steps [bind_ok] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
    · rename_i d
      steps [bind_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun z => ⟨(by simpa using c : readPubkey _ (AccountView.ownerPtr a) = tokenProgram), by simpa using d, of_decide_eq_true z⟩⟩

theorem init_ok {a : UInt64} {r : Bool} {s t : SvmState} (h : initialised a s = .ok r t) : t = s := by
  steps [initialised] at h; exact h.2

theorem tokens_ok {a mint owner : UInt64} {r : Bool} {s t : SvmState} (h : tokensOf a mint owner s = .ok r t) :
    t = s ∧ (r = true → readPubkey s (a + 40) = tokenProgram ∧ s.readU64 (a + 80) = tokenSize ∧ readPubkey s (a + 88) = readPubkey s (mint + 8) ∧
      readPubkey s (a + 88 + Tok.owner) = readPubkey s owner) := by
  steps [tokensOf] at h
  obtain ⟨b, u, h1, h⟩ := h
  obtain ⟨rfl, k⟩ := mint_ok h1
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
  · rename_i c
    steps [bind_ok] at h
    obtain ⟨d, v, h2, h⟩ := h
    obtain rfl := init_ok h2
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
    · steps [bind_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k1, k2, k3⟩ := k (by simpa using c)
      exact ⟨rfl, fun z => ⟨k1, k2, k3, of_decide_eq_true z⟩⟩

theorem usable_ok {a mint owner : UInt64} {r : Bool} {s t : SvmState} (h : usable a mint owner s = .ok r t) :
    t = s ∧ (r = true → Usable s a (readPubkey s (mint + 8)) (readPubkey s owner)) := by
  steps [usable] at h
  obtain ⟨b, u, h1, h⟩ := h
  obtain ⟨rfl, k⟩ := tokens_ok h1
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; simp
  · rename_i c
    steps [bind_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k1, k2, k3, k4⟩ := k (by simpa using c)
    exact ⟨rfl, fun z => ⟨k1, k2, k3, k4, eq_of_beq z⟩⟩

theorem Usable.same {k : Nat} {s t : SvmState} {a : UInt64} {m o : Pubkey} (h : Usable t a m o) (u : Uses k s t) (n : Near s a ∧ Near s (a + 88)) : Usable s a m o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have z := u.name (o := 0) n.2 (by decide)
  rw [UInt64.add_zero] at z
  exact ⟨(u.name n.1 (by decide)).symm.trans h1, (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3,
    (u.name n.2 (by decide)).symm.trans h4, (u.byte n.2 (by decide)).symm.trans h5⟩

/-! ### Addresses. Only the stack is written. -/

theorem part_wrote {v i p len : UInt64} {u : Unit} {s t : SvmState} (h : part v i p len s = .ok u t) (w : (v + 16 * i).toNat + 16 < 2 ^ 64) :
    Wrote (v + 16 * i).toNat 16 s t := by
  have e : v + (16 * i + 8) = v + 16 * i + 8 := (UInt64.add_assoc _ _ _).symm
  simp only [part, bind_ok, store64_ok, e] at h
  generalize v + 16 * i = q at h w ⊢
  have e8 : (q + 8).toNat = q.toNat + 8 := plus (by simp; omega)
  obtain ⟨_, _, rfl, rfl⟩ := h
  exact (wrote64 s (by omega)).join (wrote64 _ (by omega)) (by omega) (by omega)

/-- What a seed block does to memory: it stays inside its `n` bytes at `p`. -/
theorem part_in {p o i q len : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : part (p + o) i q len s = .ok u t)
    (l : o.toNat + 16 * i.toNat + 16 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e2 : (16 * i).toNat = 16 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e3 : (p + o + 16 * i).toNat = p.toNat + o.toNat + 16 * i.toNat := by rw [plus (by omega), e1, e2]
  exact (part_wrote h (by omega)).wide (by omega) (by omega)

theorem start_wrote {p key : UInt64} {tag : UInt32} {bump : UInt8} {u : Unit} {s t : SvmState} {n : Nat} (h : seedStart p tag bump key s = .ok u t)
    (l : 64 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have w : p.toNat + 64 < 2 ^ 64 := by omega
  steps [seedStart] at h
  obtain ⟨_, _, h1, h2⟩ := h
  have a : Wrote p.toNat 64 s (s.writeU32 p tag) := (wrote32 s (by omega)).wide (Nat.le_refl _) (by omega)
  exact ((a.also (in8 (by decide) w)).also ((part_in h1 (by decide) w).also (part_in h2 (by decide) w))).wide (Nat.le_refl _) (by omega)

/-- The marker, bump, program and hash that an address check adds to the first `n` seeds, `n` up to 5, with the hash at `p + o`. -/
theorem hash_wrote {p n o program rc : UInt64} {m : Nat} {s s1 s2 s3 t : SvmState} {u1 u2 u3 : Unit}
    (h1 : part (p + 32) n (p + 4) 1 ((((s.writeU64 (p + 8) 0x446d6172676f7250).writeU64 (p + 16) 0x6441646576697265).writeU32 (p + 24) 0x73657264).writeU8 (p + 28) 0x73) = .ok u1 s1)
    (h2 : part (p + 32) (n + 1) program 32 s1 = .ok u2 s2) (h3 : part (p + 32) (n + 2) (p + 8) 21 s2 = .ok u3 s3)
    (h4 : sysSha256 (p + 32) (n + 3) (p + o) s3 = .ok rc t) (hn : 32 + 16 * (n.toNat + 2) + 16 ≤ m) (hm : m < 1000) (ho : o.toNat + 32 ≤ m)
    (w : p.toNat + m < 2 ^ 64) : Wrote p.toNat m s t := by
  have n1 : (n + 1).toNat = n.toNat + 1 := plus (by simp; omega)
  have n2 : (n + 2).toNat = n.toNat + 2 := plus (by simp; omega)
  have c1 : (32 : UInt64).toNat = 32 := rfl
  have c2 : (8 : UInt64).toNat = 8 := rfl
  have c3 : (16 : UInt64).toNat = 16 := rfl
  have c4 : (24 : UInt64).toNat = 24 := rfl
  have c5 : (28 : UInt64).toNat = 28 := rfl
  exact ((((in64 (by omega) w).also (in64 (by omega) w)).also (in32 (by omega) w)).also (in8 (by omega) w)).also
    (((part_in h1 (by omega) w).also (part_in h2 (by omega) w)).also ((part_in h3 (by omega) w).also (in_sha h4 ho w)))

theorem diff_wrote {p n program target r : UInt64} {s t : SvmState} (h : seedsDiff p n program target s = .ok r t) (hn : n.toNat ≤ 3)
    (w : p.toNat + 176 < 2 ^ 64) : Wrote p.toNat 176 s t := by
  steps [seedsDiff] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, -, h5⟩ := h
  have e := hash_wrote (m := 176) h1 h2 h3 h4 (by omega) (by omega) (by decide) w
  split at h5 <;> obtain ⟨-, rfl⟩ := pure_ok.mp h5 <;> exact e

/-- `pool` has the marks of a pool of this program: the program owns the account, and length and mark are a pool's. -/
def IsPool (s : SvmState) (pool program : UInt64) : Prop :=
  readPubkey s (pool + 40) = readPubkey s program ∧ s.readU64 (pool + 80) = poolSize ∧ s.readU64 (pool + 88) = poolMagic

theorem pool_ok {pool program p : UInt64} {s t : SvmState} (h : lpPool pool program s = .ok p t) (room : 184 ≤ s.stackSp.toNat) :
    p = pool + 88 ∧ Uses 184 s t ∧ IsPool s pool program := by
  steps [lpPool] at h
  obtain ⟨a, b, c, m, _, al, _, _, h1, _, _, h2, _, _, h3, -, rfl, rfl⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : seedBlock.toNat = 184 := rfl
  have top := s.stackSp.toBitVec.isLt
  have w : UInt64.toNat m + 176 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := top; omega
  exact ⟨rfl, us.wrote (((start_wrote h1 (by decide) w).also (part_in h2 (by decide) w)).also (diff_wrote h3 (by decide) w)) (by omega),
    of_decide_eq_true a, eq_of_beq b, eq_of_beq c⟩

theorem stored_wrote {p n program target e : UInt64} {u : Unit} {s t : SvmState} (h : requireStored p n program target e s = .ok u t) (hn : n.toNat ≤ 5)
    (w : p.toNat + 208 < 2 ^ 64) : Wrote p.toNat 208 s t := by
  steps [requireStored] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, -, -, rfl⟩ := h
  exact (in8 (by decide) w).also (hash_wrote h1 h2 h3 h4 (by omega) (by omega) (by decide) w)

/-! ### Lots and settled epochs -/

/-- `lot` is a lot of this program that records shares of `holder` in `pool`. -/
def IsLot (s : SvmState) (lot pool holder program : UInt64) : Prop :=
  readPubkey s (lot + 40) = readPubkey s program ∧ s.readU64 (lot + 80) = lotSize ∧ s.readU64 (lot + 88) = lotMagic ∧ s.readU64 (lot + 88 + Lot.lock) ≠ 0 ∧
    readPubkey s (pool + 8) = readPubkey s (lot + 88 + Lot.pool) ∧ readPubkey s (holder + 8) = readPubkey s (lot + 88 + Lot.holder)

/-- `e` has the marks of a record of this epoch: this program owns the account, and length, mark and epoch are the record's. -/
def IsEnd (s : SvmState) (e program epoch : UInt64) : Prop :=
  readPubkey s (e + 40) = readPubkey s program ∧ s.readU64 (e + 80) = epochEndSize ∧ s.readU64 (e + 88) = epochEndMagic ∧ s.readU64 (e + 88 + End.epoch) = epoch

instance (a b c : UInt64) (n : UInt32) : Silent (lotSeeds a b c n) := by silent [lotSeeds]
instance (a b e : UInt64) : Silent (epochEndSeeds a b e) := by silent [epochEndSeeds]
instance (s n g t e : UInt64) : Silent (canonicalBump s n g t e) := by silent [canonicalBump]
instance (a b c d : UInt64) : Silent (recordedLot a b c d) := by silent [recordedLot]
instance (a b c d : UInt64) : Silent (settledEpoch a b c d) := by silent [settledEpoch]
instance (a b : UInt64) : Silent (Wrapper.lotDue a b) := by silent [Wrapper.lotDue]

theorem lot_ok {lot pool holder program d : UInt64} {s t : SvmState} (h : recordedLot lot pool holder program s = .ok d t) (room : 232 ≤ s.stackSp.toNat) :
    d = lot + 88 ∧ Uses 232 s t ∧ IsLot s lot pool holder program := by
  steps [recordedLot, lotSeeds, key_ok] at h
  obtain ⟨a, b, c, d1, e, f, m, _, al, _, _, ⟨_, _, h1, _, _, h2, h3⟩, _, _, h4, rfl, rfl⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  exact ⟨rfl, us.wrote ((((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))).also
    ((stored_wrote h4 (by decide) (by omega)).wide (Nat.le_refl _) (by omega))) (by omega),
    of_decide_eq_true a, eq_of_beq b, eq_of_beq c, bne_iff_ne.mp d1, e, f⟩

theorem end_ok {e pool program epoch d : UInt64} {s t : SvmState} (h : settledEpoch e pool program epoch s = .ok d t) (room : 232 ≤ s.stackSp.toNat) :
    d = e + 88 ∧ Uses 232 s t ∧ IsEnd t e program epoch := by
  steps [settledEpoch, epochEndSeeds, canonicalBump] at h
  obtain ⟨m, _, al, _, _, ⟨_, _, h1, h2⟩, _, _, ⟨_, _, h3, -, -, -, rfl⟩, a, b, c, rfl, rfl⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  simp only [Bool.and_eq_true] at c
  exact ⟨rfl, us.wrote (((in64 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (find_wrote h3 (by decide) w))) (by omega),
    of_decide_eq_true a, eq_of_beq b, eq_of_beq c.1, eq_of_beq c.2⟩

theorem IsLot.same {k : Nat} {s t : SvmState} {l p h g : UInt64} (i : IsLot t l p h g) (u : Uses k s t) (n : Near s l ∧ Near s (l + 88)) (m : Near s p) (o : Near s h)
    (q : Near s g) : IsLot s l p h g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := i
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at z y
  exact ⟨(u.name n.1 (by decide)).symm.trans (h1.trans y), (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3, by rw [← u.word n.2 (by decide)]; exact h4,
    (u.name m (by decide)).symm.trans (h5.trans (u.name n.2 (by decide))), (u.name o (by decide)).symm.trans (h6.trans (u.name n.2 (by decide)))⟩

theorem IsEnd.same {k : Nat} {s t : SvmState} {e g x : UInt64} (i : IsEnd t e g x) (u : Uses k s t) (n : Near s e ∧ Near s (e + 88)) (q : Near s g) : IsEnd s e g x := by
  obtain ⟨h1, h2, h3, h4⟩ := i
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at z y
  exact ⟨(u.name n.1 (by decide)).symm.trans (h1.trans y), (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3, (u.word n.2 (by decide)).symm.trans h4⟩

theorem due_checked {d e v : UInt64} {s t : SvmState} (h : Wrapper.lotDue d e s = .ok v t) :
    lotInside (s.readU64 (d + Lot.start)) (s.readU64 (d + Lot.lock)) (s.readU64 (e + End.shares)) = true ∧
      v = lotPayment (s.readU64 (d + Lot.start)) (s.readU64 (d + Lot.lock)) (s.readU64 (e + End.shares)) (s.readU64 (e + End.payment)) ∧ t = s := by
  steps [Wrapper.lotDue] at h; exact h

/-! ### Going through a handler -/

instance (v i p l : UInt64) : Silent (part v i p l) := by silent [part]
instance (s : UInt64) (tag : UInt32) (b : UInt8) (k : UInt64) : Silent (seedStart s tag b k) := by silent [seedStart]
instance (s n : UInt64) : Silent (signerFor s n) := by silent [signerFor]
instance (arr i : UInt64) : Silent (acc arr i) := by silent [acc]
instance (a k e : UInt64) : Silent (requireKey a k e) := by silent [requireKey]
instance (a : UInt64) : Silent (requireSigned a) := by silent [requireSigned]
instance (a : UInt64) : Silent (Wrapper.requireWritable a) := by silent [Wrapper.requireWritable]
instance (p a b c d : UInt64) : Silent (keyIs p a b c d) := by silent [keyIs]
instance (a : UInt64) : Silent (requireTokenProgram a) := by silent [requireTokenProgram]
instance (a : UInt64) : Silent (requireQuoteMint a) := by silent [requireQuoteMint]
instance (a m : UInt64) : Silent (holdsMint a m) := by silent [holdsMint]
instance (a : UInt64) : Silent (initialised a) := by silent [initialised]
instance (a m o : UInt64) : Silent (tokensOf a m o) := by silent [tokensOf]
instance (a m o : UInt64) : Silent (usable a m o) := by silent [usable]
instance (p n g t : UInt64) : Silent (seedsDiff p n g t) := by silent [seedsDiff]
instance (p n g t e : UInt64) : Silent (requireStored p n g t e) := by silent [requireStored]
instance (a g : UInt64) : Silent (lpPool a g) := by silent [lpPool]
instance (f a : UInt64) : Silent (lower f a) := by silent [lower]
instance (a : UInt64) : Silent (balance a) := by silent [balance]
instance (p : UInt64) : Silent (clearKey p) := by silent [clearKey]
instance (a d : UInt64) : Silent (giveBack a d) := by silent [giveBack]
instance (a d : UInt64) : Silent (closeLot a d) := by silent [closeLot]

section
variable {α : Type} {l : List Calls} {P : SvmState → Prop} {s : SvmState}

theorem next_acc {arr i : UInt64} {f : UInt64 → SolanaM α} (h : Runs l P (f (s.readU64 (arr + 8 * i))) s) : Runs l P (acc arr i >>= f) s :=
  .next fun x t e => by obtain ⟨rfl, rfl⟩ := acc_ok.mp e; exact h
theorem next_signed {a : UInt64} {f : Unit → SolanaM α} (h : s.readU8 (a + 1) ≠ 0 → Runs l P (f ()) s) : Runs l P (requireSigned a >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := signed_ok.mp e; exact h k
theorem next_writes {a : UInt64} {f : Unit → SolanaM α} (h : Runs l P (f ()) s) : Runs l P (Wrapper.requireWritable a >>= f) s :=
  .next fun x t e => by obtain rfl := writes_ok e; exact h
theorem next_key {a k e : UInt64} {f : Unit → SolanaM α} (h : readPubkey s (a + 8) = readPubkey s k → Runs l P (f ()) s) : Runs l P (requireKey a k e >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := key_ok.mp e; exact h k
theorem next_token {a : UInt64} {f : Unit → SolanaM α} (h : readPubkey s (a + 8) = tokenProgram → Runs l P (f ()) s) : Runs l P (requireTokenProgram a >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := token_ok.mp e; exact h k
theorem next_quote {a : UInt64} {f : Unit → SolanaM α} (h : readPubkey s (a + 8) = quoteMint → Runs l P (f ()) s) : Runs l P (requireQuoteMint a >>= f) s :=
  .next fun x t e => by obtain ⟨k, rfl⟩ := quote_ok.mp e; exact h k
theorem next_balance {a : UInt64} {f : UInt64 → SolanaM α} (h : Runs l P (f (s.readU64 (a + 88 + tokenAmount))) s) : Runs l P (balance a >>= f) s := next_load64 h
end

theorem lower_ok {f a : UInt64} {u : Unit} {s t : SvmState} (h : lower f a s = .ok u t) : a ≤ s.readU64 f ∧ t = s.writeU64 f (s.readU64 f - a) := by
  steps [lower] at h; exact ⟨of_decide_eq_true h.1, h.2⟩

/-- A payment prepared on the stack: the two words at `args` name the mint and the amount. -/
theorem prepared {mint amount args : UInt64} {s s0 : SvmState} (al : stackAlloc 16 s = .ok args s0) (room : 16 ≤ s.stackSp.toNat) :
    let t := (s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount
    Uses 16 s t ∧ t.stackSp = args ∧ args.toNat + 16 = s.stackSp.toNat ∧ t.readU64 args = mint ∧ t.readU64 (args + 8) = amount := by
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (16 : UInt64).toNat = 16 := rfl
  have b : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  have e8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  rw [UInt64.add_zero]
  have w1 := wrote64 s0 (p := args) (v := mint) (by omega)
  have w2 := wrote64 (s0.writeU64 args mint) (p := args + 8) (v := amount) (by omega)
  refine ⟨(us.wrote w1 (by omega)).wrote w2 (by omega), sp, by omega, ?_, SvmState.readU64_writeU64_same ..⟩
  rw [w2.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..

/-! ### A payment out of an escrow -/

/-- The state in which `transferSigned` calls, and what it calls. -/
theorem ready {b token source mint dest pool amount seeds : UInt64} {tag : UInt32} {bump : UInt8} {k1 k2 l1 l2 : UInt64}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Unit} {s s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 u : SvmState}
    (us : Uses 512 s s0) (sp : s0.stackSp = b) (e : b.toNat + 512 = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (m1 : writeMeta (b + 40) source 1 0 s0 = .ok v1 s1) (i1 : writeAccountInfo (b + 104) source s1 = .ok v2 s2)
    (m2 : writeMeta (b + 56) mint 0 0 s2 = .ok v3 s3) (i2 : writeAccountInfo (b + 160) mint s3 = .ok v4 s4)
    (m3 : writeMeta (b + 72) dest 1 0 s4 = .ok v5 s5) (i3 : writeAccountInfo (b + 216) dest s5 = .ok v6 s6)
    (m4 : writeMeta (b + 88) pool 0 1 s6 = .ok v7 s7) (i4 : writeAccountInfo (b + 272) pool s7 = .ok v8 s8)
    (hd : writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10 (((s8.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6) = .ok v9 s9)
    (p1 : seedStart (b + 344) tag bump k1 s9 = .ok v10 s10) (p2 : part (b + 344 + 32) 2 k2 l1 s10 = .ok v11 s11)
    (p3 : part (b + 344 + 32) 3 (b + 344 + 4) l2 s11 = .ok v12 s12)
    (last : u = (s12.writeU64 (b + 344 + 128) (b + 344 + 32)).writeU64 (b + 344 + 136) (3 + 1))
    (a : Account source ∧ Account mint ∧ Account dest ∧ Account pool) :
    Asks ⟨token, source, mint, dest, pool, amount⟩ u.mem (callOf u b (b + 104) 4 seeds 1) ∧ Uses 512 s u ∧
      Listing (fun y => y ∈ [source, mint, dest, pool]) (callOf u b (b + 104) 4 seeds 1) ∧ ∀ rc t x, sysInvokeSignedC b (b + 104) 4 seeds 1 u = .ok rc t → b.toNat + 512 ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → t.mem x = u.mem x := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have wb : b.toNat + 512 < 2 ^ 64 := by omega
  obtain ⟨l8, w8⟩ := laid_ok (c := ⟨token, source, mint, dest, pool, amount⟩) wb m1 i1 m2 i2 m3 i3 m4 i4
  obtain ⟨hd, dat, w9⟩ := data_ok wb hd
  have b344 : (b + 344).toNat = b.toNat + 344 := plus (by simp; omega)
  have k : (b + 344).toNat + 144 < 2 ^ 64 := by omega
  have w10 := (((start_wrote p1 (by decide) k).also (part_in p2 (by decide) k)).also (part_in p3 (by decide) k)).also
    ((in64 (o := 128) (v := b + 344 + 32) (by decide) k).also (in64 (o := 136) (v := 3 + 1) (by decide) k))
  rw [← last] at w10
  have t10 := w10.touched
  rw [b344] at t10
  have b0 : (b + 328).toNat = b.toNat + 328 := plus (by simp; omega)
  have b1 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [UInt64.add_assoc]; exact plus (n := 329) (by simp; omega)
  have b9 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [UInt64.add_assoc]; exact plus (n := 337) (by simp; omega)
  have all := (w8.trans w9).trans t10
  obtain ⟨ask, listed, far⟩ := ((l8.keep w9 wb (fun x z => by omega)).keep t10 wb (fun x z => by omega)).send (seeds := seeds)
    (hd.keep t10 (by omega) (fun x z => by omega))
    ⟨(t10.mem _ (by omega)).trans dat.1, t10.word dat.2.1 (by omega) (fun x z => by omega), (t10.mem _ (by omega)).trans dat.2.2⟩
    (by omega) a
  exact ⟨ask, ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp, sp]; omega, by rw [all.sp, sp]; omega, all.calls.trans us.calls⟩,
    listed, fun rc t x h l k => far rc t x h (by omega) k⟩

/-- **A payment out of an escrow** is one call to the Token program that it is given: the transfer of exactly the amount it is
    given, between the accounts it is given, naming the pool as signer. An amount of zero is no call. `c` is anything that holds of
    this order in a memory in which the accounts are those of `s`. Afterwards the stack in use is as it was, and so is every
    account that the call does not name as writable (`Frames`). -/
theorem escrow_runs {token source dest pool args : UInt64} {s : SvmState} {c : Calls} {K W : UInt64 → Prop}
    (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account pool)
    (k : ∀ y ∈ [source, s.readU64 args, dest, pool], K y) (w1 : W source) (w2 : W dest) (aw : ∀ y, W y → Account y)
    (seen : ∀ m i, Unwritten s m → Asks ⟨token, source, s.readU64 args, dest, pool, s.readU64 (args + 8)⟩ m i → c m i) :
    Runs (if s.readU64 (args + 8) = 0 then [] else [c]) (fun t => Ran 512 s t ∧ Frames K W s t ∧
      ∀ L : UInt64 → Prop, (∀ y, K y → L y) → Steady L s t) (payFromEscrow token source dest pool args) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold payFromEscrow
  refine next_load64 ?_
  by_cases h : s.readU64 (args + 8) = 0
  · simp only [h, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact .done fun u t e => by
      obtain ⟨-, rfl⟩ := pure_ok.mp e
      exact ⟨((Uses.refl _).more (Nat.zero_le _)).ran, fun _ _ _ _ _ _ _ _ => rfl, fun L _ => Steady.refl L _⟩
  simp only [h, ite_false, bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
  unfold transferSigned
  repeat (refine .next fun _ _ _ => ?_)
  rename_i b s0 al _ _ l1 _ _ l2 _ _ m1 _ _ i1 _ _ m2 _ _ i2 _ _ m3 _ _ i3 _ _ m4 _ s8 i4 _ _ d1 _ _ d2 _ _ d3 _ s9 hd _ _ l3 _ _ p1 _ _ p2 sg u last
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (512 : UInt64).toNat = 512 := rfl
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have same : settingOf u = settingOf s :=
    (setting_ok last).trans <| (setting_ok p2).trans <| (setting_ok p1).trans <| (setting_ok l3).trans <| (setting_ok hd).trans <|
        (setting_ok d3).trans <|
      (setting_ok d2).trans <| (setting_ok d1).trans <| (setting_ok i4).trans <| (setting_ok m4).trans <| (setting_ok i3).trans <|
          (setting_ok m3).trans <|
      (setting_ok i2).trans <| (setting_ok m2).trans <| (setting_ok i1).trans <| (setting_ok m1).trans <| (setting_ok l2).trans <|
          (setting_ok l1).trans (setting_ok al)
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l2
  obtain ⟨-, rfl⟩ := load8_ok.mp l3
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  obtain rfl := store8_ok.mp d3
  steps [signerFor] at last
  obtain ⟨_, _, p3, -, last⟩ := last
  rw [UInt64.add_zero, us.r64 (p := args) (by omega) (by omega)] at m2 i2
  rw [us.r64 (p := args + 8) (by omega) (by omega)] at hd
  obtain ⟨ask, use, listed, far⟩ := ready us sp e top m1 i1 m2 i2 m3 i3 m4 i4 hd p1 p2 p3 last ⟨a1, a2, a3, a4⟩ (seeds := sg)
  refine ⟨.call (seen _ _ use.mem ask) (fun rc t _ n => ⟨quiet _ _, rc, t, ?_⟩) fun _ _ _ _ => .quiet (quiet _ _), fun _ t run => ?_⟩
  · rw [beq_false_of_ne n]; rfl
  · obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
    obtain ⟨z, rfl⟩ := require_ok.mp z0
    obtain ⟨-, sp'⟩ := call_recorded call (eq_of_beq z)
    exact ⟨⟨fun x k l => (far _ _ x call (by omega) l).trans (use.mem x k), by rw [sp']; exact use.low, by rw [sp']; exact use.room⟩,
      frames_call use same top call (listed.mono k) (asks_writes ask w1 w2) aw,
      fun L sub => steady_call use same top call (listed.mono fun y m => sub y (k y m))⟩

/-! ### Closing a lot -/

/-- The owner field, the current length and the 104 data bytes of the account at `lot` are zero: it belongs to the system
    program and holds no lot. Of its flags, original length, key and lamports nothing is said. -/
def Closed (t : SvmState) (lot : UInt64) : Prop :=
  ∀ y : UInt64, lot.toNat + 40 ≤ y.toNat ∧ y.toNat < lot.toNat + 72 ∨ lot.toNat + 80 ≤ y.toNat ∧ y.toNat < lot.toNat + 192 → t.mem y = 0

theorem zero_bytes (s : SvmState) {p y : UInt64} (w : p.toNat + 8 < 2 ^ 64) (h : p.toNat ≤ y.toNat ∧ y.toNat < p.toNat + 8) :
    (s.writeU64 p 0).mem y = 0 := by
  have e (k : UInt64) (l : k.toNat < 8) : (p + k).toNat = p.toNat + k.toNat := plus (by omega)
  have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide); have e4 := e 4 (by decide)
  have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  have cases8 : y = p ∨ y = p + 1 ∨ y = p + 2 ∨ y = p + 3 ∨ y = p + 4 ∨ y = p + 5 ∨ y = p + 6 ∨ y = p + 7 := by
    simp only [← UInt64.toNat_inj, e1, e2, e3, e4, e5, e6, e7]
    simp
    omega
  have a5 : p + 4 + 1 = p + 5 := by rw [UInt64.add_assoc]; rfl
  have a6 : p + 4 + 2 = p + 6 := by rw [UInt64.add_assoc]; rfl
  have a3 : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
  have a7 : p + 6 + 1 = p + 7 := by rw [UInt64.add_assoc]; rfl
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, a3, a5, a6, a7]
  rcases cases8 with h | h | h | h | h | h | h | h <;> simp [h]

theorem clear_ok {p : UInt64} {u : Unit} {s t : SvmState} (h : clearKey p s = .ok u t) (w : p.toNat + 32 < 2 ^ 64) :
    Wrote p.toNat 32 s t ∧ ∀ y : UInt64, p.toNat ≤ y.toNat → y.toNat < p.toNat + 32 → t.mem y = 0 := by
  steps [clearKey] at h
  have e8 : (p + 8).toNat = p.toNat + 8 := plus (by simp; omega)
  have e16 : (p + 16).toNat = p.toNat + 16 := plus (by simp; omega)
  have e24 : (p + 24).toNat = p.toNat + 24 := plus (by simp; omega)
  have w0 := wrote64 s (p := p) (v := 0) (by omega)
  have w1 := wrote64 (s.writeU64 p 0) (p := p + 8) (v := 0) (by omega)
  have w2 := wrote64 ((s.writeU64 p 0).writeU64 (p + 8) 0) (p := p + 16) (v := 0) (by omega)
  have w3 := wrote64 (((s.writeU64 p 0).writeU64 (p + 8) 0).writeU64 (p + 16) 0) (p := p + 24) (v := 0) (by omega)
  subst h
  refine ⟨((w0.wide (Nat.le_refl _) (by omega)).also (w1.wide (by omega) (by omega))).also ((w2.wide (by omega) (by omega)).also (w3.wide (by omega) (by omega))),
    fun y l m => ?_⟩
  by_cases h3 : p.toNat + 24 ≤ y.toNat
  · exact zero_bytes _ (by omega) (by omega)
  refine (w3.mem y (by omega)).trans ?_
  by_cases h2 : p.toNat + 16 ≤ y.toNat
  · exact zero_bytes _ (by omega) (by omega)
  refine (w2.mem y (by omega)).trans ?_
  by_cases h1 : p.toNat + 8 ≤ y.toNat
  · exact zero_bytes _ (by omega) (by omega)
  exact (w1.mem y (by omega)).trans (zero_bytes _ (by omega) (by omega))

/-- Closing a lot empties it, and changes nothing else but the lamports of the two accounts. -/
theorem lot_closed {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeLot a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : Aside a dest) : Closed t a ∧
      ∀ y : UInt64, (y.toNat < a.toNat ∨ a.toNat + 192 ≤ y.toNat) → (y.toNat < dest.toNat + 72 ∨ dest.toNat + 80 ≤ y.toNat) → t.mem y = s.mem y := by
  have l1 := w1.2; have l2 := w2.2
  steps [closeLot, giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, s1, c1, _, s2, c2, _, s3, c3, _, s4, c4, -, rfl⟩ := h
  have at' (o : UInt64) (l : o.toNat ≤ 512) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have d0 : (AccountView.dataPtr a).toNat = a.toNat + 88 := at' 88 (by decide)
  have at2 (o : UInt64) (l : o.toNat ≤ 512) : (AccountView.dataPtr a + o).toNat = a.toNat + 88 + o.toNat := by rw [plus (by omega), d0]
  have d32 : (AccountView.dataPtr a + 32).toNat = a.toNat + 88 + 32 := at2 32 (by decide)
  have d64 : (AccountView.dataPtr a + 64).toNat = a.toNat + 88 + 64 := at2 64 (by decide)
  have d96 : (AccountView.dataPtr a + 96).toNat = a.toNat + 88 + 96 := at2 96 (by decide)
  have o40 : (AccountView.ownerPtr a).toNat = a.toNat + 40 := at' 40 (by decide)
  have o80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := at' 80 (by decide)
  have o72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := at' 72 (by decide)
  have e72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := plus (n := 72) (by simp; omega)
  obtain ⟨x1, z1⟩ := clear_ok c1 (by omega)
  obtain ⟨x2, z2⟩ := clear_ok c2 (by omega)
  obtain ⟨x3, z3⟩ := clear_ok c3 (by omega)
  have x4 := wrote64 s3 (p := AccountView.dataPtr a + 96) (v := 0) (by omega)
  have x5 := wrote64 (s3.writeU64 (AccountView.dataPtr a + 96) 0) (p := a + ABI.accDataLenOffset) (v := 0) (by omega)
  obtain ⟨x6, z6⟩ := clear_ok c4 (by omega)
  have x7 := wrote64 s4 (p := a + ABI.accLamportsOffset) (v := 0) (by omega)
  have x8 := wrote64 (s4.writeU64 (a + ABI.accLamportsOffset) 0) (p := dest + ABI.accLamportsOffset)
    (v := s4.readU64 (dest + ABI.accLamportsOffset) + s4.readU64 (a + ABI.accLamportsOffset)) (by omega)
  refine ⟨fun y h => ?_, fun y h1 h2 => ?_⟩
  · have far : y.toNat < dest.toNat + 72 ∨ dest.toNat + 80 ≤ y.toNat := by rcases d with rfl | d | d <;> omega
    refine (x8.mem y (by omega)).trans ((x7.mem y (by omega)).trans ?_)
    by_cases b6 : y.toNat < a.toNat + 72
    · exact z6 y (by omega) (by omega)
    refine (x6.mem y (by omega)).trans ?_
    by_cases b5 : y.toNat < a.toNat + 88
    · exact zero_bytes _ (by omega) (by omega)
    refine (x5.mem y (by omega)).trans ?_
    by_cases b4 : a.toNat + 184 ≤ y.toNat
    · exact zero_bytes _ (by omega) (by omega)
    refine (x4.mem y (by omega)).trans ?_
    by_cases b3 : a.toNat + 152 ≤ y.toNat
    · exact z3 y (by omega) (by omega)
    refine (x3.mem y (by omega)).trans ?_
    by_cases b2 : a.toNat + 120 ≤ y.toNat
    · exact z2 y (by omega) (by omega)
    exact (x2.mem y (by omega)).trans (z1 y (by omega) (by omega))
  · exact (x8.mem y (by omega)).trans <| (x7.mem y (by omega)).trans <| (x6.mem y (by omega)).trans <| (x5.mem y (by omega)).trans <|
      (x4.mem y (by omega)).trans <| (x3.mem y (by omega)).trans <| (x2.mem y (by omega)).trans (x1.mem y (by omega))

end PerpUpG0004.LpSteps
