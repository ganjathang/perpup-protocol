/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A frozen curve opens again when somebody asks for it. The checks of the Curve pass what they are made for: a record at its own
  address, a clock, a list of different accounts. Here `reopen` is accepted, from the state that the loader makes.
-/
import PerpUpG0004.CurveRecordGoes
import PerpUpG0004.LoaderCurveJoined
import PerpUpG0004.CurvePlace

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveGoes

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve PerpUpG0004.CurveHandlers
open PerpUpG0004.MarketUse (seeds)
open PerpUpG0004.CurvePlace (words text digest_text text_wrote words_wrote half_copied unpack_tag unpack_bump offerAt)
open PerpUpG0004.AddressSearch (key_bytes)
open PerpUpG0004.CurveRecordGoes (after load_word store_word load_byte)

/-! ### The record at its own address -/

theorem ne_zero {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)

theorem half_ok {p o : UInt64} {v : UInt16} (s : SvmState) : storeU16 p o v s = .ok () (s.writeU16 (p + o) v) := rfl

/-- **An address that is the digest of its seeds is found equal.** The stack is aligned, as it is from the start. -/
theorem indexed_goes {key program target q : UInt64} {tag : UInt32} {bump : UInt8} {s : SvmState} (room : 168 < s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (nk : s.stackSp.toNat ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (nt : s.stackSp.toNat ≤ target.toNat ∧ target.toNat + 32 ≤ 2 ^ 64)
    (own : pdaDerive (seeds tag (readPubkey s key) (s.readBytes q 2) ++ [bump]) (pubkeyToBytes (readPubkey s program)) =
      pubkeyToBytes (readPubkey s target)) :
    ∃ t, indexedDiff (packTag tag bump) key (s.readU16 q) program target s = .ok 0 t ∧ t.stackSp.toNat + 168 = s.stackSp.toNat := by
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  obtain ⟨a, w, al⟩ : ∃ a w, stackAlloc 168 s = .ok a w := ⟨_, _, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n168 : (168 : UInt64).toNat = 168 := rfl
  rw [n168] at e us
  have at_ (o : UInt64) (l : o.toNat ≤ 168) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have e4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have e8 : (a + 8).toNat = a.toNat + 8 := at_ 8 (by decide)
  have e16 : (a + 16).toNat = a.toNat + 16 := at_ 16 (by decide)
  have e40 : (a + 40).toNat = a.toNat + 40 := at_ 40 (by decide)
  have e136 : (a + 136).toNat = a.toNat + 136 := at_ 136 (by decide)
  have msg := digest_text w a key program tag bump (s.readU16 q) (by omega) (by omega) (by omega)
  have out := (text_wrote w a tag bump (s.readU16 q) (by omega)).wide (a := a.toNat) (n := 136) (by omega) (by omega) |>.also
    ((words_wrote (text w a tag bump (s.readU16 q)) a key program (by omega)).wide (by omega) (by omega))
  have full : (words (text w a tag bump (s.readU16 q)) a key program).hasNullSlice (a + 40) (6 : UInt64).toNat = false := by
    have slices : let z := words (text w a tag bump (s.readU16 q)) a key program
        z.readU64 (a + 40) = a ∧ z.readU64 (a + 56) = key ∧ z.readU64 (a + 72) = a + 8 ∧ z.readU64 (a + 88) = a + 4 ∧
        z.readU64 (a + 104) = program ∧ z.readU64 (a + 120) = a + 16 := by
      intro z
      dsimp only [z, words]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp (disch := first | decide | (show a.toNat + 184 < 2 ^ 64; omega)) only [MarketUse.past64, SvmState.readU64_writeU64_same]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := slices
    have z {x : UInt64} (l : 0 < x.toNat) : (x == 0) = false := beq_false_of_ne (ne_zero l)
    simp only [show (6 : UInt64).toNat = 6 from rfl, SvmState.hasNullSlice, UInt64.add_assoc, UInt64.reduceAdd, h1, h2, h3, h4, h5, h6,
      z (by omega : 0 < a.toNat), z (by omega : 0 < key.toNat), z (by omega : 0 < (a + 8).toNat), z (by omega : 0 < (a + 4).toNat),
      z (by omega : 0 < program.toNat), z (by omega : 0 < (a + 16).toNat), Bool.and_false, Bool.or_false]
  obtain ⟨t, ok, digest, frame⟩ := (sysSha256_spec (a + 40) 6 (a + 136) (words (text w a tag bump (s.readU16 q)) a key program)).2
    (ne_zero (by omega)) (.inr ⟨ne_zero (by omega), by omega⟩) (by decide) full (by omega)
  rw [show (6 : UInt64).toNat = 6 from rfl, msg, half_copied w s _ q (by omega), us.key ng.1 ng.2, us.key nk.1 nk.2] at digest
  have still : readPubkey t target = readPubkey s target := key_same nt.2 fun x x1 x2 =>
    (frame x (.inr (by omega))).trans ((out.mem x (.inr (by omega))).trans (us.mem x (by omega)))
  have same : readPubkey t (a + 136) = readPubkey t target := by
    refine pubkeyToBytes_injective ?_
    rw [← key_bytes, digest, still, ← own]
    rfl
  have flat : t.stackSp = s.stackSp - 168 := by
    have h1 := (sha_wrote ok (by omega)).sp
    rw [h1, out.sp, sp]
    exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), n168]; omega)
  refine ⟨t, ?_, by rw [flat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), n168]; omega⟩
  unfold indexedDiff
  rw [unpack_tag, unpack_bump]
  refine bind_ok.mpr ⟨a, w, al, ?_⟩
  simp only [addressTail, Curve.part, GraduationMoney.store16_ok, bind_ok, store8_ok, store32_ok, store64_ok, UInt64.add_zero, exists_const,
    exists_eq_left]
  refine ⟨0, t, ?_, (), t, require_ok.mpr ⟨rfl, rfl⟩, _, t, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  · simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd]
    exact ok
  · rw [ite_eq_left (decide_eq_true same)]
    exact pure_ok.mpr ⟨rfl, rfl⟩

/-- **The record of a curve in use:** the account at `a` is the program's, has the length and the mark of a record, and its key is
    the address that the program derives from the offer, the epoch and the bump in the record. -/
structure IsCurve (s : SvmState) (a program : UInt64) : Prop where
  owner : readPubkey s (a + 40) = readPubkey s program
  size : s.readU64 (a + 80) = curveSize
  mark : s.readU64 (a + 88) = curveMagic
  place : pdaDerive (seeds curveTag (offerAt s a) (s.readBytes (a + 88 + Crv.epoch) 2) ++ [s.readU8 (a + 88 + Crv.bump)])
    (pubkeyToBytes (readPubkey s program)) = pubkeyToBytes (readPubkey s (a + 8))

/-- **The record passes.** -/
theorem curve_goes {a program : UInt64} {s : SvmState} (is : IsCurve s a program) (l : Account a) (room : 168 < s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) :
    ∃ t, curveRecord a program s = .ok (a + 88) t ∧ t.stackSp.toNat + 168 = s.stackSp.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have l1 := l.1; have l2 := l.2
  obtain ⟨i1, i2, i3, i4⟩ := is
  have em : (a + 88 + Crv.offer).toNat = a.toNat + 88 + Crv.offer.toNat := by
    rw [plus (by rw [plus (by simp; omega)]; simp [Crv.offer]; omega), plus (by simp; omega)]; rfl
  have m : Crv.offer.toNat = 576 := by decide
  have e8 : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
  obtain ⟨t, run, sp⟩ := indexed_goes (q := a + 88 + Crv.epoch) room top aligned ⟨by omega, by omega⟩ ng ⟨by omega, by omega⟩ i4
  refine ⟨t, ?_, sp⟩
  unfold curveRecord Curve.record
  refine bind_ok.mpr ⟨a + 88, s, ?_, ?_⟩
  · refine bind_ok.mpr ⟨_, _, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨decide_eq_true i1, rfl⟩, ?_⟩⟩
    refine bind_ok.mpr ⟨_, _, len_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨beq_iff_eq.mpr i2, rfl⟩, ?_⟩⟩
    exact bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨beq_iff_eq.mpr (by rw [UInt64.add_zero]; exact i3), rfl⟩,
      pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
  · refine bind_ok.mpr ⟨_, _, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, load16_ok.mpr ⟨rfl, rfl⟩, ?_⟩⟩
    exact bind_ok.mpr ⟨_, _, run, bind_ok.mpr ⟨(), _, require_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩

/-! ### The clock -/

theorem time_goes {s : SvmState} (room : 40 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0) :
    ∃ t, currentTime s = .ok s.unixTimestamp t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  obtain ⟨c, w, al⟩ : ∃ a w, stackAlloc 40 s = .ok a w := ⟨_, _, rfl⟩
  obtain ⟨e, -, -⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n : (40 : UInt64).toNat = 40 := rfl
  obtain ⟨t, run, -, -, -, -, unix⟩ := (sysGetClock_spec c w).2 (ne_zero (by omega)) (by omega) (by omega)
  refine ⟨t, ?_⟩
  unfold currentTime readClock
  refine bind_ok.mpr ⟨c, w, al, bind_ok.mpr ⟨(), t, bind_ok.mpr ⟨0, t, run, require_ok.mpr ⟨rfl, rfl⟩⟩, load64_ok.mpr ⟨?_, rfl⟩⟩⟩
  rw [unix]; exact (alloc_clock al).symm

/-- The flipped sign bit of a time after 1970. -/
theorem flipped {x : UInt64} (h : x.toNat < 2 ^ 63) : (x ^^^ signBit).toNat = x.toNat + 2 ^ 63 := by
  have n : signBit.toNat = 2 ^ 63 := rfl
  rw [UInt64.toNat_xor, n]
  have same : x.toNat ^^^ 2 ^ 63 = 2 ^ 63 ||| x.toNat := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases e : 63 = j
    · subst e; rw [Nat.testBit_lt_two_pow h]; simp
    · simp [e]
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this
  rw [same, ← this, Nat.add_comm]

/-! ### The reopening -/

/-- **A curve that may be reopened:** the record is in use, the curve is frozen, and 600 seconds have passed since it froze. -/
structure Reopens (s : SvmState) (a program : UInt64) : Prop where
  record : IsCurve s a program
  writes : s.readU8 (a + 2) ≠ 0
  frozen : s.readU8 (a + 88 + Crv.phase) = phaseFrozen
  waited : (s.readU64 (a + 88 + Crv.frozenAt)).toNat + 600 ≤ s.unixTimestamp.toNat
  time : s.unixTimestamp.toNat < 2 ^ 63

/-- **The reopening is accepted**, whoever asks for it, and whatever kind of curve it is. -/
theorem reopen_accepts {arr program : UInt64} {s : SvmState} (c : Reopens s (s.readU64 (arr + 8 * 0)) program) (inp : Input s arr 1)
    (room : 512 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) : ∃ t, reopen arr program s = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have a0 := inp.acc 0 (by decide)
  have nc : Near s (s.readU64 (arr + 8 * 0) + 88) := (near a0 (by omega)).2
  obtain ⟨t1, run1, sp1⟩ := curve_goes c.record a0 (by omega) top aligned ng
  obtain ⟨-, us1, clock⟩ := curve_ok run1 (by omega)
  obtain ⟨t2, run2⟩ := time_goes (s := t1) (by omega) (by omega) (by omega)
  have us2 := us1.trans (time_ok run2 (by omega) (by omega)).2
  rw [clock] at run2
  have ph : t1.readU8 (s.readU64 (arr + 8 * 0) + 88 + Crv.phase) = phaseFrozen := (us1.byte nc (by decide)).trans c.frozen
  have since : t2.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.frozenAt) = s.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.frozenAt) :=
    us2.word nc (by decide)
  have waited := c.waited
  have time := c.time
  have elapsed (err : UInt64) : requireElapsed s.unixTimestamp (t2.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.frozenAt))
      REOPEN_DELAY_SECONDS err t2 = .ok () t2 := by
    have f1 := flipped time
    rw [since]
    generalize s.readU64 (s.readU64 (arr + 8 * 0) + 88 + Crv.frozenAt) = z at waited
    have f2 := flipped (x := z) (by omega)
    have le : z ^^^ signBit ≤ s.unixTimestamp ^^^ signBit := UInt64.le_iff_toNat_le.mpr (by omega)
    have delay : REOPEN_DELAY_SECONDS.toNat = 600 := by decide
    unfold requireElapsed
    refine require_ok.mpr ⟨?_, rfl⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true le, decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)⟩
    rw [UInt64.toNat_sub_of_le _ _ le]; omega
  have write : Curve.requireWritable (s.readU64 (arr + 8 * 0)) s = .ok () s := by
    simp only [Curve.requireWritable, bind_ok, writable_ok, require_ok]
    exact ⟨_, _, ⟨rfl, rfl⟩, by simpa using c.writes, rfl⟩
  unfold reopen
  have first : Curve.acc arr 0 s = .ok (s.readU64 (arr + 8 * 0)) s := load64_ok.mpr ⟨rfl, rfl⟩
  rw [after first, after write, after run1, after (load_byte _ _ _), after (a := ()) (require_ok.mpr ⟨beq_iff_eq.mpr ph, rfl⟩), after run2,
    after (load_word _ _ _), after (elapsed _)]
  exact ⟨_, rfl⟩

end PerpUpG0004.CurveGoes
