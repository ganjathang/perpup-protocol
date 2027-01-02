/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The checks of the Wrapper pass what they are made for. `LpSteps` says what an accepted check has found; here is the other
  direction: a check accepts whatever has what it asks for.
-/
import PerpUpG0004.MarketUse

set_option autoImplicit false

namespace PerpUpG0004.CheckGoes

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.MarketUse
open PerpUpG0004.AddressSearch (key_bytes)

/-- Turns the goal that a function is accepted into what its steps ask for. -/
macro "asks" " [" ds:ident,* "]" : tactic =>
  `(tactic| simp only [$[$ds:ident],*, bind_ok, pure_ok, require_ok, load8_ok, load16_ok, load32_ok, load64_ok, raw64_ok, put64_ok, store8_ok, store32_ok,
    store64_ok, len_ok, pubkeyEq_ok_iff, UInt64.add_zero, and_assoc, exists_and_left, exists_eq_left, exists_const])

variable {s : SvmState}

theorem writes_go {a : UInt64} (h : s.readU8 (a + 2) ≠ 0) : Wrapper.requireWritable a s = .ok () s := by
  simp only [Wrapper.requireWritable, bind_ok, writable_ok, require_ok]
  exact ⟨_, _, ⟨rfl, rfl⟩, by simpa using h, rfl⟩

theorem holds_go {a mint : UInt64} (h1 : readPubkey s (a + 40) = tokenProgram) (h2 : s.readU64 (a + 80) = tokenSize)
    (h3 : readPubkey s (a + 88) = readPubkey s (mint + 8)) : holdsMint a mint s = .ok true s := by
  unfold holdsMint
  refine bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true h1).symm, rfl⟩, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨_, s, len_ok.mpr ⟨rfl, rfl⟩, ?_⟩
  rw [h2]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true h3).symm, rfl⟩

/-- A token account that `Usable` describes is found usable. -/
theorem usable_go {a mint owner : UInt64} (h : Usable s a (readPubkey s (mint + 8)) (readPubkey s owner)) : usable a mint owner s = .ok true s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have live : s.readU8 (a + 88 + Tok.state) = 1 := h5
  unfold usable tokensOf initialised
  refine bind_ok.mpr ⟨true, s, bind_ok.mpr ⟨true, s, holds_go h1 h2 h3, ?_⟩, ?_⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_ok.mpr ⟨true, s, bind_ok.mpr ⟨_, s, load8_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨?_, rfl⟩⟩, ?_⟩
    · show true = (s.readU8 (a + 88 + Tok.state) == 1 || s.readU8 (a + 88 + Tok.state) == 2)
      rw [live]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true h4).symm, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_ok.mpr ⟨_, s, load8_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨?_, rfl⟩⟩
    show true = (s.readU8 (a + 88 + Tok.state) == 1)
    rw [live]; rfl

/-! ### Addresses -/

/-- The block of seeds is laid out as `named` says. -/
theorem named_goes (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (key num len : UInt64) :
    (seedStart a tag bump key >>= fun _ => part (a + 32) 2 num len) w = .ok () (named w a tag bump key num len) := by
  asks [seedStart, part]
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero]
  simp [named]

/-- **An address that is the digest of the seeds in the block is found equal.** The stack is aligned, as it is from the start. -/
theorem diff_goes {w : SvmState} {a key num len program target : UInt64} {tag : UInt32} {bump : UInt8} (fit : a.toNat + 184 < 2 ^ 64)
    (pos : 0 < a.toNat) (aligned : a.toNat % 8 = 0)
    (nk : a.toNat + 184 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (nn : a.toNat + 184 ≤ num.toNat ∧ num.toNat + len.toNat ≤ 2 ^ 64)
    (ng : a.toNat + 184 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) (nt : a.toNat + 184 ≤ target.toNat ∧ target.toNat + 32 ≤ 2 ^ 64)
    (own : pdaDerive (seeds tag (readPubkey w key) (w.readBytes num len.toNat) ++ [bump]) (pubkeyToBytes (readPubkey w program)) =
      pubkeyToBytes (readPubkey w target)) : ∃ t, seedsDiff a 3 program target (named w a tag bump key num len) = .ok 0 t := by
  have msg := message (w := w) (tag := tag) (bump := bump) fit nk nn ng
  have out := (named_wrote w a tag bump key num len fit).also (closed_wrote (named w a tag bump key num len) a program fit)
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have e4 : (a + 4).toNat = a.toNat + 4 := plus (by simp; omega)
  have e8 : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
  have e32 : (a + 32).toNat = a.toNat + 32 := plus (by simp; omega)
  have e144 : (a + 144).toNat = a.toNat + 144 := plus (by simp; omega)
  have full : (closed (named w a tag bump key num len) a program).hasNullSlice (a + 32) (6 : UInt64).toNat = false := by
    have words : let z := closed (named w a tag bump key num len) a program
        z.readU64 (a + 32) = a ∧ z.readU64 (a + 48) = key ∧ z.readU64 (a + 64) = num ∧ z.readU64 (a + 80) = a + 4 ∧
        z.readU64 (a + 96) = program ∧ z.readU64 (a + 112) = a + 8 := by
      intro z
      dsimp only [z, closed, named]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp (disch := first | decide | exact fit) only [past64, past32, past8, SvmState.readU64_writeU64_same]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := words
    have z {x : UInt64} (l : 0 < x.toNat) : (x == 0) = false := beq_false_of_ne (ne l)
    simp only [show (6 : UInt64).toNat = 6 from rfl, SvmState.hasNullSlice, UInt64.add_assoc, UInt64.reduceAdd, h1, h2, h3, h4, h5, h6,
      z pos, z (by omega : 0 < key.toNat), z (by omega : 0 < num.toNat), z (by omega : 0 < (a + 4).toNat), z (by omega : 0 < program.toNat),
      z (by omega : 0 < (a + 8).toNat), Bool.and_false, Bool.or_false]
  obtain ⟨t, ok, digest, frame⟩ := (sysSha256_spec (a + 32) 6 (a + 144) (closed (named w a tag bump key num len) a program)).2 (ne (by omega))
    (.inr ⟨ne (by omega), by omega⟩) (by decide) full (by omega)
  refine ⟨t, ?_⟩
  rw [show (6 : UInt64).toNat = 6 from rfl, msg] at digest
  have still : readPubkey t target = readPubkey w target := key_same nt.2 fun x x1 x2 =>
    (frame x (by omega)).trans (out.mem x (by omega))
  have same : readPubkey t (a + 144) = readPubkey t target := by
    refine pubkeyToBytes_injective ?_
    rw [← key_bytes, digest, still, ← own]
    rfl
  asks [seedsDiff, part]
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨0, t, ok, rfl, ?_⟩
  rw [ite_eq_left (decide_eq_true same)]
  exact pure_ok.mpr ⟨rfl, rfl⟩

/-- **The pool passes**: it is this program's, has a pool's length and mark, and lies at its own address. -/
theorem pool_goes {pool program : UInt64} (is : IsPool s pool program) (l : Account pool) (room : 184 < s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (own : pdaDerive (seeds poolTag (readPubkey s (pool + 88 + Pool.curve)) (s.readBytes (pool + 88 + Pool.epoch) 2) ++
      [s.readU8 (pool + 88 + Pool.bump)]) (pubkeyToBytes (readPubkey s program)) = pubkeyToBytes (readPubkey s (pool + 8))) :
    ∃ t, lpPool pool program s = .ok (pool + 88) t ∧ Uses 184 s t ∧ t.stackSp.toNat % 8 = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have l1 := l.1; have l2 := l.2
  obtain ⟨i1, i2, i3⟩ := is
  obtain ⟨b, s0, al⟩ : ∃ b s0, stackAlloc seedBlock s = .ok b s0 := ⟨_, _, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n : seedBlock.toNat = 184 := rfl
  rw [n] at e us
  have pd (o : UInt64) (l : o.toNat ≤ 4096) : (pool + 88 + o).toNat = pool.toNat + 88 + o.toNat := by
    have q : (pool + 88).toNat = pool.toNat + 88 := plus (by simp; omega)
    rw [plus (by omega), q]
  have pc := pd Pool.curve (by decide); have pe := pd Pool.epoch (by decide); have pb := pd Pool.bump (by decide)
  have mc : Pool.curve.toNat ≤ 4096 := by decide
  have me : Pool.epoch.toNat ≤ 4096 := by decide
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have two : (2 : UInt64).toNat = 2 := rfl
  obtain ⟨t, run⟩ := diff_goes (w := s0) (a := b) (key := pool + 88 + Pool.curve) (num := pool + 88 + Pool.epoch) (len := 2) (program := program)
    (target := pool + 8) (tag := poolTag) (bump := s0.readU8 (pool + 88 + Pool.bump)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by
      have k1 : readPubkey s0 (pool + 88 + Pool.curve) = readPubkey s (pool + 88 + Pool.curve) := us.key (by omega) (by omega)
      have k2 : readPubkey s0 (pool + 8) = readPubkey s (pool + 8) := us.key (by omega) (by omega)
      have k3 : readPubkey s0 program = readPubkey s program := us.key (by omega) (by omega)
      have k4 : s0.readBytes (pool + 88 + Pool.epoch) 2 = s.readBytes (pool + 88 + Pool.epoch) 2 :=
        SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) fun x h _ => us.mem x (by omega)
      have k5 : s0.readU8 (pool + 88 + Pool.bump) = s.readU8 (pool + 88 + Pool.bump) := us.mem _ (by omega)
      rw [two, k1, k2, k3, k4, k5]
      exact own)
  obtain ⟨_, _, p1, p2⟩ := bind_ok.mp (named_goes s0 b poolTag (s0.readU8 (pool + 88 + Pool.bump)) (pool + 88 + Pool.curve) (pool + 88 + Pool.epoch) 2)
  have flat : t.stackSp = b := (diff_wrote run (by decide) (by omega)).sp.trans ((named_wrote _ _ _ _ _ _ _ (by omega)).sp.trans sp)
  have use := (us.wrote (named_wrote _ _ _ _ _ _ _ (by omega)) (by omega)).wrote (a := b.toNat) (n := 184)
    ((diff_wrote run (by decide) (by omega)).wide (Nat.le_refl _) (by omega)) (by omega)
  refine ⟨t, ?_, use, by rw [flat]; omega⟩
  unfold lpPool
  refine bind_ok.mpr ⟨_, _, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨decide_eq_true i1, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, len_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨beq_iff_eq.mpr i2, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨beq_iff_eq.mpr (by rw [UInt64.add_zero]; exact i3), rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, p1, bind_ok.mpr ⟨_, _, p2, ?_⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_, _, run, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩

end PerpUpG0004.CheckGoes
