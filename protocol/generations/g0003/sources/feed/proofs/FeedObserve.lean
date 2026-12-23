/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The missing lemmas of TH-33 about records: what `Observe` writes, and that no other instruction writes a
  record. The signature itself is checked by the Ed25519 program of the runtime; that its accepted
  instruction means a valid signature is an assumption.
-/
import FeedRound

namespace PerpUpG0003.FeedHandlers
open LeanSVM LeanSVM.Verify LeanSVM.CPI PerpUpG0003.Feed PerpUpG0003.Steps

/-! ### Values that a copy carries -/

/-- The first byte of a word. -/
theorem low_byte (s : SvmState) (a : UInt64) : (s.readU64 a).toUInt8 = s.readU8 a := by
  unfold SvmState.readU64 SvmState.readU32 SvmState.readU8
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp
  have z (x : BitVec 64) (k : Nat) (h : 8 ≤ k) : (x <<< k % 4294967296#64).getLsbD i = false := by
    have m : (4294967296#64).toNat = 2 ^ 32 := rfl
    have no : ¬ k ≤ i := by omega
    rw [BitVec.getLsbD, BitVec.toNat_umod, BitVec.toNat_shiftLeft, m, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft]
    simp [no]
  rw [z _ 8 (by omega), z _ 16 (by omega), z _ 24 (by omega)]
  simp

/-- `x` is the name of the address `a`. As a structure it stays out of `omega`, which would open the sum. -/
structure Named (a x : UInt64) : Prop where
  val : a = x

/-- `x` lies `k` bytes after `b`; closed like `Named`. -/
structure Off (x b : UInt64) (k : Nat) : Prop where
  off : x.toNat = b.toNat + k

/-- One `u64` field copied from the message at `m` into the record at `r`, and what follows. -/
theorem copy64 {β : Type} {m i r o : UInt64} {k : Unit → SolanaM β} {s t : SvmState} {b : β}
    (h : (loadU64 m i >>= fun v => storeU64 r o v >>= k) s = .ok b t) (w : (r + o).toNat + 8 < 2 ^ 64) :
    ∃ s1, Wrote (r + o).toNat 8 s s1 ∧ Still s s1 ∧ s1.readU64 (r + o) = s.readU64 (m + i) ∧ k () s1 = .ok b t := by
  obtain ⟨v, x, one, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ex⟩ := load64_ok.mp one
  rw [ex] at h
  obtain ⟨_, s1, two, h⟩ := bind_ok.mp h
  have e := store64_ok.mp two
  refine ⟨s1, ?_, ?_, ?_, h⟩
  · rw [e]; exact wrote64 s w
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [e]; exact SvmState.readU64_writeU64_same _ _ _

theorem copy32 {β : Type} {m i r o : UInt64} {k : Unit → SolanaM β} {s t : SvmState} {b : β}
    (h : (loadU32 m i >>= fun v => storeU32 r o v >>= k) s = .ok b t) (w : (r + o).toNat + 4 < 2 ^ 64) :
    ∃ s1, Wrote (r + o).toNat 4 s s1 ∧ Still s s1 ∧ s1.readU32 (r + o) = s.readU32 (m + i) ∧ k () s1 = .ok b t := by
  obtain ⟨v, x, one, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ex⟩ := load32_ok.mp one
  rw [ex] at h
  obtain ⟨_, s1, two, h⟩ := bind_ok.mp h
  have e := store32_ok.mp two
  refine ⟨s1, ?_, ?_, ?_, h⟩
  · rw [e]; exact wrote32 s w
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [e]; exact readU32_writeU32_same _ _ _

theorem copy16 {β : Type} {m i r o : UInt64} {k : Unit → SolanaM β} {s t : SvmState} {b : β}
    (h : (loadU16 m i >>= fun v => storeU16 r o v >>= k) s = .ok b t) (w : (r + o).toNat + 2 < 2 ^ 64) :
    ∃ s1, Wrote (r + o).toNat 2 s s1 ∧ Still s s1 ∧ s1.readU16 (r + o) = s.readU16 (m + i) ∧ k () s1 = .ok b t := by
  obtain ⟨v, x, one, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ex⟩ := load16_ok.mp one
  rw [ex] at h
  obtain ⟨_, s1, two, h⟩ := bind_ok.mp h
  have e := store16_ok.mp two
  refine ⟨s1, ?_, ?_, ?_, h⟩
  · rw [e]
    have n1 : (1 : UInt64).toNat = 1 := rfl
    have w1 : (r + o + 1).toNat = (r + o).toNat + 1 := plus (p := r + o) (n := 1) (by omega)
    exact ((wrote8 s (p := r + o)).wide (Nat.le_refl _) (by omega)).also ((wrote8 _ (p := r + o + 1)).wide (by omega) (by omega))
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [e]; exact readU16_writeU16_same _ _ _

theorem copy8 {β : Type} {m i r o : UInt64} {k : Unit → SolanaM β} {s t : SvmState} {b : β}
    (h : (loadU8 m i >>= fun v => storeU8 r o v >>= k) s = .ok b t) :
    ∃ s1, Wrote (r + o).toNat 1 s s1 ∧ Still s s1 ∧ s1.readU8 (r + o) = s.readU8 (m + i) ∧ k () s1 = .ok b t := by
  obtain ⟨v, x, one, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ex⟩ := load8_ok.mp one
  rw [ex] at h
  obtain ⟨_, s1, two, h⟩ := bind_ok.mp h
  have e := store8_ok.mp two
  refine ⟨s1, ?_, ?_, ?_, h⟩
  · rw [e]; exact wrote8 s
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [e]; exact readU8_writeU8_same _ _ _

theorem copyKey {dst src : UInt64} {u : Unit} {s t : SvmState} (h : pubkeyCopy dst src s = .ok u t) (w : dst.toNat + 32 < 2 ^ 64)
    (hs : src.toNat + 32 ≤ 2 ^ 64) (far : dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat) :
    Wrote dst.toNat 32 s t ∧ Still s t ∧ readPubkey t dst = readPubkey s src := by
  obtain ⟨wr, still⟩ := pubkeyCopy_wrote h w
  have n : (32 : UInt64).toNat = 32 := rfl
  have e := (pubkeyCopy_ok_iff dst src s t (by unfold spansDisjoint; omega) (by omega) hs).mp h
  refine ⟨wr, still, ?_⟩
  rw [e]; exact readPubkey_writePubkey_same _ _ _ (by omega)

/-- A later write above the bytes of an earlier one: together they stay below `top`. -/
theorem Wrote.above {a n b m top : Nat} {s t u : SvmState} (w : Wrote a n s t) (v : Wrote b m t u)
    (h : a + n ≤ b) (k : b + m ≤ top) : Wrote a (top - a) s u :=
  (w.wide (Nat.le_refl _) (by omega)).also (v.wide (by omega) (by omega))

/-! ### The record that `writeRecord` leaves -/

/-- The record at `r` holds the fields of the message at `m`, read in `s`, and the signer bit `bit`. -/
structure Copied (s t : SvmState) (r m : UInt64) (bit : UInt8) : Prop where
  mint : readPubkey t (r + Rec.mint) = readPubkey s (m + Msg.mint)
  pool : readPubkey t (r + Rec.pool) = readPubkey s (m + Msg.pool)
  peerPool : readPubkey t (r + Rec.peerPool) = readPubkey s (m + Msg.peerPool)
  venues : t.readU32 (r + Rec.venue) = s.readU32 (m + Msg.venue)
  decimals : t.readU16 (r + Rec.baseDecimals) = s.readU16 (m + Msg.baseDecimals)
  unit : t.readU8 (r + Rec.unit) = s.readU8 (m + Msg.unit)
  price : t.readU64 (r + Rec.price) = s.readU64 (m + Msg.price)
  conf : t.readU64 (r + Rec.conf) = s.readU64 (m + Msg.conf)
  depth : t.readU64 (r + Rec.depth) = s.readU64 (m + Msg.depth)
  obsSlot : t.readU64 (r + Rec.obsSlot) = s.readU64 (m + Msg.obsSlot)
  obsTime : t.readU64 (r + Rec.obsTime) = s.readU64 (m + Msg.obsTime)
  signedSlot : t.readU64 (r + Rec.signedSlot) = s.readU64 (m + Msg.signedSlot)
  signerMask : t.readU8 (r + Rec.signerMask) = bit
  flags : t.readU8 (r + Rec.flags) = s.readU8 (m + Msg.flags)
  digest : digestAt t (r + Rec.pairDigest) = digestAt s (m + Msg.pairDigest)

set_option hygiene false in
/-- `omega` after opening the offsets that the goal names. -/
macro "am" : tactic => `(tactic| ((try simp only [r8.off, r40.off, r72.off, r104.off, r108.off, r110.off, r112.off, r120.off, r128.off, r136.off, r144.off, r152.off, r160.off, r161.off, r168.off, m80.off, m112.off, m144.off, m176.off, m180.off, m182.off, m183.off, m184.off, m192.off, m200.off, m208.off, m216.off, m224.off, m232.off]); omega))

/-- `writeRecord` writes `Copied` and nothing outside the bytes 8 to 192 of the record. The message and the
    signer word lie apart from the record. -/
theorem writeRecord_ok {r m signer : UInt64} {u : Unit} {s t : SvmState} (h : writeRecord r m signer s = .ok u t)
    (big : r.toNat + 192 < 2 ^ 62) (top : m.toNat + 264 < 2 ^ 62) (far : r.toNat + 192 ≤ m.toNat ∨ m.toNat + 264 ≤ r.toNat)
    (away : r.toNat + 192 ≤ signer.toNat ∨ signer.toNat + 8 ≤ r.toNat) :
    Copied s t r m (s.readU8 signer) ∧ Wrote (r.toNat + 8) 184 s t ∧ Still s t := by
  have atR (o : UInt64) (l : o.toNat ≤ 192) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have atM (o : UInt64) (l : o.toNat ≤ 264) : (m + o).toNat = m.toNat + o.toNat := plus (by omega)
  -- each address as a variable: `omega` would otherwise open every sum of words
  obtain ⟨x8, e8, r8⟩ : ∃ x : UInt64, Named (r + Rec.mint) x ∧ Off x r 8 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x40, e40, r40⟩ : ∃ x : UInt64, Named (r + Rec.pool) x ∧ Off x r 40 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x72, e72, r72⟩ : ∃ x : UInt64, Named (r + Rec.peerPool) x ∧ Off x r 72 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x104, e104, r104⟩ : ∃ x : UInt64, Named (r + Rec.venue) x ∧ Off x r 104 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x108, e108, r108⟩ : ∃ x : UInt64, Named (r + Rec.baseDecimals) x ∧ Off x r 108 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x110, e110, r110⟩ : ∃ x : UInt64, Named (r + Rec.unit) x ∧ Off x r 110 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x112, e112, r112⟩ : ∃ x : UInt64, Named (r + Rec.price) x ∧ Off x r 112 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x120, e120, r120⟩ : ∃ x : UInt64, Named (r + Rec.conf) x ∧ Off x r 120 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x128, e128, r128⟩ : ∃ x : UInt64, Named (r + Rec.depth) x ∧ Off x r 128 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x136, e136, r136⟩ : ∃ x : UInt64, Named (r + Rec.obsSlot) x ∧ Off x r 136 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x144, e144, r144⟩ : ∃ x : UInt64, Named (r + Rec.obsTime) x ∧ Off x r 144 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x152, e152, r152⟩ : ∃ x : UInt64, Named (r + Rec.signedSlot) x ∧ Off x r 152 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x160, e160, r160⟩ : ∃ x : UInt64, Named (r + Rec.signerMask) x ∧ Off x r 160 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x161, e161, r161⟩ : ∃ x : UInt64, Named (r + Rec.flags) x ∧ Off x r 161 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨x168, e168, r168⟩ : ∃ x : UInt64, Named (r + Rec.pairDigest) x ∧ Off x r 168 := ⟨_, ⟨rfl⟩, ⟨atR _ (by decide)⟩⟩
  obtain ⟨y80, f80, m80⟩ : ∃ y : UInt64, Named (m + Msg.mint) y ∧ Off y m 80 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y112, f112, m112⟩ : ∃ y : UInt64, Named (m + Msg.pool) y ∧ Off y m 112 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y144, f144, m144⟩ : ∃ y : UInt64, Named (m + Msg.peerPool) y ∧ Off y m 144 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y176, f176, m176⟩ : ∃ y : UInt64, Named (m + Msg.venue) y ∧ Off y m 176 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y180, f180, m180⟩ : ∃ y : UInt64, Named (m + Msg.baseDecimals) y ∧ Off y m 180 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y182, f182, m182⟩ : ∃ y : UInt64, Named (m + Msg.unit) y ∧ Off y m 182 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y183, f183, m183⟩ : ∃ y : UInt64, Named (m + Msg.flags) y ∧ Off y m 183 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y184, f184, m184⟩ : ∃ y : UInt64, Named (m + Msg.price) y ∧ Off y m 184 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y192, f192, m192⟩ : ∃ y : UInt64, Named (m + Msg.conf) y ∧ Off y m 192 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y200, f200, m200⟩ : ∃ y : UInt64, Named (m + Msg.depth) y ∧ Off y m 200 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y208, f208, m208⟩ : ∃ y : UInt64, Named (m + Msg.obsSlot) y ∧ Off y m 208 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y216, f216, m216⟩ : ∃ y : UInt64, Named (m + Msg.obsTime) y ∧ Off y m 216 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y224, f224, m224⟩ : ∃ y : UInt64, Named (m + Msg.signedSlot) y ∧ Off y m 224 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  obtain ⟨y232, f232, m232⟩ : ∃ y : UInt64, Named (m + Msg.pairDigest) y ∧ Off y m 232 := ⟨_, ⟨rfl⟩, ⟨atM _ (by decide)⟩⟩
  clear atR atM
  unfold writeRecord at h
  rw [e8.val, e40.val, e72.val, e168.val, f80.val, f112.val, f144.val, f232.val] at h
  obtain ⟨_, s1, one, h⟩ := bind_ok.mp h
  obtain ⟨w1, q1, v1⟩ := copyKey one (by am) (by am) (by am)
  obtain ⟨_, s2, one, h⟩ := bind_ok.mp h
  obtain ⟨w2, q2, v2⟩ := copyKey one (by am) (by am) (by am)
  obtain ⟨_, s3, one, h⟩ := bind_ok.mp h
  obtain ⟨w3, q3, v3⟩ := copyKey one (by am) (by am) (by am)
  obtain ⟨s4, w4, q4, v4, h⟩ := copy32 h (by rw [e104.val]; am)
  rw [e104.val] at w4 v4
  rw [f176.val] at v4
  obtain ⟨s5, w5, q5, v5, h⟩ := copy16 h (by rw [e108.val]; am)
  rw [e108.val] at w5 v5
  rw [f180.val] at v5
  obtain ⟨s6, w6, q6, v6, h⟩ := copy8 h
  rw [e110.val] at w6 v6
  rw [f182.val] at v6
  obtain ⟨s7, w7, q7, v7, h⟩ := copy64 h (by rw [e112.val]; am)
  rw [e112.val] at w7 v7
  rw [f184.val] at v7
  obtain ⟨s8, w8, q8, v8, h⟩ := copy64 h (by rw [e120.val]; am)
  rw [e120.val] at w8 v8
  rw [f192.val] at v8
  obtain ⟨s9, w9, q9, v9, h⟩ := copy64 h (by rw [e128.val]; am)
  rw [e128.val] at w9 v9
  rw [f200.val] at v9
  obtain ⟨s10, w10, q10, v10, h⟩ := copy64 h (by rw [e136.val]; am)
  rw [e136.val] at w10 v10
  rw [f208.val] at v10
  obtain ⟨s11, w11, q11, v11, h⟩ := copy64 h (by rw [e144.val]; am)
  rw [e144.val] at w11 v11
  rw [f216.val] at v11
  obtain ⟨s12, w12, q12, v12, h⟩ := copy64 h (by rw [e152.val]; am)
  rw [e152.val] at w12 v12
  rw [f224.val] at v12
  obtain ⟨s13, w13, q13, v13, h⟩ := copy8 h
  rw [e160.val] at w13 v13
  obtain ⟨s14, w14, q14, v14, h⟩ := copy8 h
  rw [e161.val] at w14 v14
  rw [f183.val] at v14
  obtain ⟨w15, q15, v15⟩ := digestCopy_ok h (by am) (by am) (by am)
  rw [r8.off] at w1; rw [r40.off] at w2; rw [r72.off] at w3; rw [r104.off] at w4; rw [r108.off] at w5; rw [r110.off] at w6
  rw [r112.off] at w7; rw [r120.off] at w8; rw [r128.off] at w9; rw [r136.off] at w10; rw [r144.off] at w11; rw [r152.off] at w12
  rw [r160.off] at w13; rw [r161.off] at w14; rw [r168.off] at w15
  -- what is written after each field stays between it and the end of the record
  have a14 := Wrote.above (top := r.toNat + 192) w14 w15 (by am) (by am)
  have a13 := Wrote.above (top := r.toNat + 192) w13 a14 (by am) (by am)
  have a12 := Wrote.above (top := r.toNat + 192) w12 a13 (by am) (by am)
  have a11 := Wrote.above (top := r.toNat + 192) w11 a12 (by am) (by am)
  have a10 := Wrote.above (top := r.toNat + 192) w10 a11 (by am) (by am)
  have a9 := Wrote.above (top := r.toNat + 192) w9 a10 (by am) (by am)
  have a8 := Wrote.above (top := r.toNat + 192) w8 a9 (by am) (by am)
  have a7 := Wrote.above (top := r.toNat + 192) w7 a8 (by am) (by am)
  have a6 := Wrote.above (top := r.toNat + 192) w6 a7 (by am) (by am)
  have a5 := Wrote.above (top := r.toNat + 192) w5 a6 (by am) (by am)
  have a4 := Wrote.above (top := r.toNat + 192) w4 a5 (by am) (by am)
  have a3 := Wrote.above (top := r.toNat + 192) w3 a4 (by am) (by am)
  have a2 := Wrote.above (top := r.toNat + 192) w2 a3 (by am) (by am)
  have a1 := Wrote.above (top := r.toNat + 192) w1 a2 (by am) (by am)
  -- and what was written before a source is read left it alone
  have p1 : Wrote (r.toNat + 8) 184 s s1 := w1.wide (by am) (by am)
  have p2 := p1.also (w2.wide (by am) (by am))
  have p3 := p2.also (w3.wide (by am) (by am))
  have p4 := p3.also (w4.wide (by am) (by am))
  have p5 := p4.also (w5.wide (by am) (by am))
  have p6 := p5.also (w6.wide (by am) (by am))
  have p7 := p6.also (w7.wide (by am) (by am))
  have p8 := p7.also (w8.wide (by am) (by am))
  have p9 := p8.also (w9.wide (by am) (by am))
  have p10 := p9.also (w10.wide (by am) (by am))
  have p11 := p10.also (w11.wide (by am) (by am))
  have p12 := p11.also (w12.wide (by am) (by am))
  have p13 := p12.also (w13.wide (by am) (by am))
  have p14 := p13.also (w14.wide (by am) (by am))
  have p15 := p14.also (w15.wide (by am) (by am))
  have keep {x : SvmState} (p : Wrote (r.toNat + 8) 184 s x) (a : UInt64) (n : Nat) (l : m.toNat ≤ a.toNat)
      (e : a.toNat + n ≤ m.toNat + 264) : ∀ y : UInt64, a.toNat ≤ y.toNat → y.toNat < a.toNat + n → x.mem y = s.mem y :=
    fun y y1 y2 => p.mem y (by am)
  have later {x : SvmState} {lo : Nat} (a : Wrote lo (r.toNat + 192 - lo) x t) (f : UInt64) (n : Nat)
      (e : f.toNat + n ≤ lo) : ∀ y : UInt64, f.toNat ≤ y.toNat → y.toNat < f.toNat + n → t.mem y = x.mem y :=
    fun y y1 y2 => a.mem y (by am)
  have q : Still s t :=
    have q := fun {a b c : SvmState} (x : Still a b) (y : Still b c) => (⟨y.1.trans x.1, y.2.trans x.2⟩ : Still a c)
    q (q (q (q (q (q (q (q (q (q (q (q (q (q q1 q2) q3) q4) q5) q6) q7) q8) q9) q10) q11) q12) q13) q14) q15
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, p15, q⟩
  all_goals simp only [e8.val, e40.val, e72.val, e104.val, e108.val, e110.val, e112.val, e120.val, e128.val, e136.val, e144.val, e152.val, e160.val, e161.val, e168.val, f80.val, f112.val, f144.val, f176.val, f180.val, f182.val, f183.val, f184.val, f192.val, f200.val, f208.val, f216.val, f224.val, f232.val]
  · exact (key_same (by am) (later a2 _ 32 (by am))).trans v1
  · exact ((key_same (by am) (later a3 _ 32 (by am))).trans v2).trans (key_same (by am) (keep p1 _ 32 (by am) (by am)))
  · exact ((key_same (by am) (later a4 _ 32 (by am))).trans v3).trans (key_same (by am) (keep p2 _ 32 (by am) (by am)))
  · exact ((read32_same (by am) (later a5 _ 4 (by am))).trans v4).trans (read32_same (by am) (keep p3 _ 4 (by am) (by am)))
  · have half {x y : SvmState} {a : UInt64} (w : a.toNat + 2 ≤ 2 ^ 64)
        (e : ∀ z : UInt64, a.toNat ≤ z.toNat → z.toNat < a.toNat + 2 → x.mem z = y.mem z) : x.readU16 a = y.readU16 a := by
      have a1' : (a + 1).toNat = a.toNat + 1 := plus (by simp; omega)
      simp only [SvmState.readU16, e a (Nat.le_refl _) (by am), e (a + 1) (by am) (by am)]
    exact ((half (by am) (later a6 _ 2 (by am))).trans v5).trans (half (by am) (keep p4 _ 2 (by am) (by am)))
  · exact ((later a7 _ 1 (by am) _ (Nat.le_refl _) (by am)).trans v6).trans (keep p5 _ 1 (by am) (by am) _ (Nat.le_refl _) (by am))
  · exact ((read64_same (by am) (later a8 _ 8 (by am))).trans v7).trans (read64_same (by am) (keep p6 _ 8 (by am) (by am)))
  · exact ((read64_same (by am) (later a9 _ 8 (by am))).trans v8).trans (read64_same (by am) (keep p7 _ 8 (by am) (by am)))
  · exact ((read64_same (by am) (later a10 _ 8 (by am))).trans v9).trans (read64_same (by am) (keep p8 _ 8 (by am) (by am)))
  · exact ((read64_same (by am) (later a11 _ 8 (by am))).trans v10).trans (read64_same (by am) (keep p9 _ 8 (by am) (by am)))
  · exact ((read64_same (by am) (later a12 _ 8 (by am))).trans v11).trans (read64_same (by am) (keep p10 _ 8 (by am) (by am)))
  · exact ((read64_same (by am) (later a13 _ 8 (by am))).trans v12).trans (read64_same (by am) (keep p11 _ 8 (by am) (by am)))
  · refine ((later a14 _ 1 (by am) _ (Nat.le_refl _) (by am)).trans v13).trans ?_
    rw [UInt64.add_zero signer]
    exact p12.mem signer (by am)
  · exact ((w15.mem _ (by am)).trans v14).trans (keep p13 _ 1 (by am) (by am) _ (Nat.le_refl _) (by am))
  · refine v15.trans ?_
    have e (o : UInt64) (l : o.toNat ≤ 16) : (y232 + o).toNat = m.toNat + 232 + o.toNat := by
      rw [plus (by rw [m232.off]; omega), m232.off]
    have e8 := e 8 (by decide); have e16 := e 16 (by decide)
    have o8 : (8 : UInt64).toNat = 8 := rfl
    have o16 : (16 : UInt64).toNat = 16 := rfl
    simp only [digestAt]
    rw [read64_same (p := y232) (by am) (keep p14 _ 8 (by am) (by am)),
      read64_same (p := y232 + 8) (by am) (keep p14 _ 8 (by am) (by am)),
      read64_same (p := y232 + 16) (by am) (keep p14 _ 8 (by am) (by am))]

/-! ### What `Observe` accepts -/

/-- The 32 bytes at `p` are the four words, as `keyIs` compares them. -/
def keyMatches (s : SvmState) (p w0 w1 w2 w3 : UInt64) : Bool :=
  s.readU64 (p + 0) == w0 && s.readU64 (p + 8) == w1 && s.readU64 (p + 16) == w2 && s.readU64 (p + 24) == w3

theorem keyIs_val {p w0 w1 w2 w3 : UInt64} {b : Bool} {s t : SvmState} (h : keyIs p w0 w1 w2 w3 s = .ok b t) :
    t = s ∧ b = keyMatches s p w0 w1 w2 w3 := by
  unfold keyIs at h
  ld h; ld h; ld h; ld h
  obtain ⟨e, ex⟩ := pure_ok.mp h
  exact ⟨ex, e⟩

instance (a b c d e : UInt64) : Reads (keyIs a b c d e) := ⟨fun _ _ _ h => (keyIs_val h).1⟩
instance (a : UInt64) : Reads (AccountView.isWritable a) := ⟨fun _ _ _ h => (writable_ok.mp h).2⟩
instance (a i : UInt64) : Reads (acc a i) := by only_reads [acc]
instance (a : UInt64) : Reads (zeroKey a) := by only_reads [zeroKey]
instance (a : UInt64) : Reads (wsolKey a) := by only_reads [wsolKey]
instance (a : UInt64) : Reads (rawLoadU64 a) := ⟨fun _ _ _ h => (raw64_ok.mp h).2⟩
instance (a : UInt64) : Reads (rawLoadU8 a) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (a : UInt64) : Reads (Feed.requireWritable a) := by only_reads [Feed.requireWritable]
instance (a : UInt64) : Reads (requirePayer a) := by only_reads [requirePayer, Feed.requireWritable]
instance (a : UInt64) : Reads (requireSystem a) := by only_reads [requireSystem]
instance (a : UInt64) : Reads (absent a) := by only_reads [absent]
instance (a b : UInt64) : Reads (requireDomain a b) := by only_reads [requireDomain]
instance (a : UInt64) : Reads (requirePair a) := by only_reads [requirePair]
instance (a : UInt64) : Reads (requireVenues a) := by only_reads [requireVenues]
instance (a : UInt8) : Reads (requireUnit a) := by only_reads [requireUnit]
instance (a : UInt64) : Reads (requireNumbers a) := by only_reads [requireNumbers]
instance (a : UInt64) : Reads (requireSourceSlot a) := by only_reads [requireSourceSlot]

/-- The signed numbers passed the limit on the confidence. -/
theorem requireNumbers_conf {m : UInt64} {u : Unit} {s t : SvmState} (h : requireNumbers m s = .ok u t) :
    s.readU64 (m + Msg.conf) ≤ s.readU64 (m + Msg.price) / 20 := by
  unfold requireNumbers at h
  obtain ⟨_, x, a, h⟩ := bind_ok.mp h
  obtain ⟨_, ex⟩ := load8_ok.mp a
  rw [ex] at h
  obtain ⟨_, x, a, h⟩ := bind_ok.mp h
  have e := reads a; rw [e] at h
  obtain ⟨_, x, a, h⟩ := bind_ok.mp h
  obtain ⟨va, ex⟩ := load64_ok.mp a
  rw [ex, va] at h
  obtain ⟨_, x, a, h⟩ := bind_ok.mp h
  obtain ⟨_, ex⟩ := load8_ok.mp a
  rw [ex] at h
  split at h
  all_goals
    obtain ⟨_, x, a, h⟩ := bind_ok.mp h
    have e := reads a; rw [e] at h
    ld h
    obtain ⟨_, x, a, -⟩ := bind_ok.mp h
    exact of_decide_eq_true (require_ok.mp a).1

/-- A passed `requireMessage`: the signed time and slot are fresh at the clock of this transaction, the
    signed confidence is at most a twentieth of the signed price, and only new stack was written. -/
theorem requireMessage_ok {m : UInt64} {u : Unit} {s t : SvmState} (h : requireMessage m s = .ok u t)
    (room : 64 ≤ s.stackSp.toNat) (above : Acct s m) :
    Fresh (s.readU64 (m + Msg.signedSlot)) (s.readU64 (m + Msg.obsTime)) s.slot s.unixTimestamp ∧
      s.readU64 (m + Msg.conf) ≤ s.readU64 (m + Msg.price) / 20 ∧ Frame 0 0 56 s t := by
  unfold requireMessage at h
  ld h
  req _c h
  ld h; ld h; ld h
  req _c h
  obtain ⟨_, x, a, h⟩ := bind_ok.mp h
  have e := reads a; rw [e] at h
  obtain ⟨_, x, a, h⟩ := bind_ok.mp h
  have e := reads a; rw [e] at h
  obtain ⟨_, x, numbers, h⟩ := bind_ok.mp h
  have e := reads numbers; rw [e] at h
  have conf := requireNumbers_conf numbers
  obtain ⟨clock, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨ec, sp, f1⟩ := alloc_frame al (by decide) (by simp; omega)
  have n16 : (16 : UInt64).toNat = 16 := rfl
  rw [n16] at ec f1
  obtain ⟨_, s2, rc, h⟩ := bind_ok.mp h
  have lim := s.stackSp.toNat_lt
  have low : s.stackSp.toNat < 2 ^ 62 := by have := above.1; have := above.2; omega
  obtain ⟨slot, time, f2⟩ := readClock_ok rc (by rw [sp]; omega) (by rw [sp]; omega) (by omega)
  obtain ⟨_, x, a, h⟩ := bind_ok.mp h
  obtain ⟨va, ex⟩ := load64_ok.mp a
  rw [ex] at h
  obtain ⟨_, x, a2, h⟩ := bind_ok.mp h
  obtain ⟨vb, ex2⟩ := load64_ok.mp a2
  rw [ex2] at h
  obtain ⟨ex3, fresh⟩ := requireFresh_ok h
  have f : Frame 0 0 56 s s2 := by
    refine ⟨fun y y1 _ => ?_, Nat.le_trans f2.low f1.low, ?_, f2.slot.trans f1.slot, f2.time.trans f1.time⟩
    · rw [f2.mem y (by rw [sp]; omega) (Or.inr (by omega))]
      exact f1.mem y y1 (Or.inr (by omega))
    · have := f2.room; have := f1.room; omega
  have keep (o : UInt64) (l : o.toNat ≤ 4096) : s2.readU64 (m + o) = s.readU64 (m + o) := word f above l
  rw [va, vb, keep Msg.signedSlot (by decide), keep Msg.obsTime (by decide), slot, time, f1.slot, f1.time] at fresh
  rw [ex3]
  exact ⟨fresh, conf, f⟩

/-- The signer bit of the key at `p`, as `writeSigner` computes it from the compiled keys. -/
def signerOfKey (s : SvmState) (p : UInt64) : UInt64 :=
  signerBit PUBLISHER_COUNT (keyMatches s p PUBLISHER_1_0 PUBLISHER_1_1 PUBLISHER_1_2 PUBLISHER_1_3)
    (keyMatches s p PUBLISHER_2_0 PUBLISHER_2_1 PUBLISHER_2_2 PUBLISHER_2_3)
    (keyMatches s p PUBLISHER_3_0 PUBLISHER_3_1 PUBLISHER_3_2 PUBLISHER_3_3)

theorem writeSigner_ok {key signer : UInt64} {u : Unit} {s t : SvmState} (h : writeSigner key signer s = .ok u t) :
    signerOfKey s key ≠ 0 ∧ t = s.writeU64 (signer + 0) (signerOfKey s key) := by
  unfold writeSigner at h
  obtain ⟨a, x, one, h⟩ := bind_ok.mp h
  obtain ⟨ex, va⟩ := keyIs_val one
  rw [ex, va] at h
  obtain ⟨b, x, two, h⟩ := bind_ok.mp h
  obtain ⟨ex, vb⟩ := keyIs_val two
  rw [ex, vb] at h
  obtain ⟨c, x, three, h⟩ := bind_ok.mp h
  obtain ⟨ex, vc⟩ := keyIs_val three
  rw [ex, vc] at h
  obtain ⟨_, x, need, h⟩ := bind_ok.mp h
  obtain ⟨nz, ex⟩ := require_ok.mp need
  rw [ex] at h
  exact ⟨bne_iff_ne.mp nz, store64_ok.mp h⟩

/-- **The message `Observe` reads.** `a` is the instructions sysvar. The current instruction has an index of at
    least one, below the number of instructions; the one before it starts at `ix` and lies inside the sysvar. It
    takes no account, names the Ed25519 program, carries 368 bytes of data with the one accepted header, and the
    key it names is that of a compiled signer; the message is the 256 bytes at `m` in it. That this instruction
    verifies the signature is the Ed25519 program's work, which the runtime runs: an assumption. -/
structure SignedIn (s : SvmState) (a m : UInt64) : Prop where
  sysvar : keyMatches s (a + 8) INSTRUCTIONS_SYSVAR_0 INSTRUCTIONS_SYSVAR_1 INSTRUCTIONS_SYSVAR_2 INSTRUCTIONS_SYSVAR_3 = true
  inside : a.toNat + 236 ≤ m.toNat ∧ m.toNat + 256 ≤ a.toNat + 88 + (s.readU64 (a + 80)).toNat
  current : 4 ≤ s.readU64 (a + 80) ∧ 1 ≤ (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64 ∧
    (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64 < (s.readU16 (a + 88)).toUInt64 ∧
    2 + 2 * (s.readU16 (a + 88)).toUInt64 + 2 ≤ s.readU64 (a + 80)
  signed : ∃ ix : UInt64,
    (s.readU16 (a + 88 + 2 * (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64)).toUInt64 + ED_INSTRUCTION_LEN + 2
      ≤ s.readU64 (a + 80) ∧
    s.readU16 ix = 0 ∧ (s.readU16 (ix + 34)).toUInt64 = ED_DATA_LEN ∧
    ix = a + 88 + (s.readU16 (a + 88 + 2 * (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64)).toUInt64 ∧
    keyMatches s (ix + 2) ED25519_PROGRAM_0 ED25519_PROGRAM_1 ED25519_PROGRAM_2 ED25519_PROGRAM_3 = true ∧
    s.readU64 (ix + 36 + 0) = ED_HEADER_0 ∧ s.readU64 (ix + 36 + 8) = ED_HEADER_1 ∧
    m = ix + 36 + 112 ∧ signerOfKey s (ix + 36 + 16) ≠ 0

/-- The instructions sysvar lies above the stack and is of ordinary size. -/
def Sysvar (s : SvmState) (a : UInt64) : Prop :=
  s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 88 + (s.readU64 (a + 80)).toNat < 2 ^ 61

theorem signedMessage_ok {a signer m : UInt64} {s t : SvmState} (h : signedMessage a signer s = .ok m t)
    (sys : Sysvar s a) :
    SignedIn s a m ∧ ∃ ix : UInt64, m = ix + 36 + 112 ∧ t = s.writeU64 (signer + 0) (signerOfKey s (ix + 36 + 16)) := by
  unfold signedMessage at h
  obtain ⟨k, x, one, h⟩ := bind_ok.mp h
  obtain ⟨ex, vk⟩ := keyIs_val one
  rw [ex, vk] at h
  req sysKey h
  ld h
  req longEnough h
  ld h; ld h
  req cur h
  ld h
  req fits h
  ld h
  req noAccounts h
  obtain ⟨b, x, two, h⟩ := bind_ok.mp h
  obtain ⟨ex, vb⟩ := keyIs_val two
  rw [ex, vb] at h
  req ed h
  ld h
  req dataLen h
  ld h; ld h
  req header h
  obtain ⟨_, t1, ws, h⟩ := bind_ok.mp h
  obtain ⟨nz, et⟩ := writeSigner_ok ws
  obtain ⟨em, ex⟩ := pure_ok.mp h
  have n36 : AccountView.keyPtr a = a + 8 := rfl
  have nd : AccountView.dataPtr a = a + 88 := rfl
  have zero (p : UInt64) : p + 0 = p := UInt64.add_zero p
  simp only [n36, nd, zero] at sysKey longEnough cur fits noAccounts ed dataLen header nz et em
  generalize hix : a + 88 + (s.readU16 (a + 88 + 2 * (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64)).toUInt64 = ix
    at noAccounts ed dataLen header nz et em
  rw [Bool.and_eq_true] at header
  simp only [zero]
  simp only [Bool.and_eq_true] at cur
  have index : 4 ≤ s.readU64 (a + 80) ∧ 1 ≤ (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64 ∧
      (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64 < (s.readU16 (a + 88)).toUInt64 ∧
      2 + 2 * (s.readU16 (a + 88)).toUInt64 + 2 ≤ s.readU64 (a + 80) :=
    ⟨of_decide_eq_true longEnough, of_decide_eq_true cur.1.1, of_decide_eq_true cur.1.2, of_decide_eq_true cur.2⟩
  refine ⟨⟨sysKey, ?_, index, ix, of_decide_eq_true fits, beq_iff_eq.mp noAccounts, beq_iff_eq.mp dataLen, hix.symm, ed, ?_,
    beq_iff_eq.mp header.2, em, nz⟩, ix, em, ex.trans et⟩
  · have le := of_decide_eq_true fits
    have big := sys.2
    have len := UInt64.le_iff_toNat_le.mp le
    generalize (s.readU16 (a + 88 + 2 * (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64)) = start at hix len
    have st : start.toUInt64.toNat < 65536 := by simpa using start.toNat_lt
    have c : (ED_INSTRUCTION_LEN : UInt64).toNat = 404 := rfl
    have two : (2 : UInt64).toNat = 2 := rfl
    have sum : (start.toUInt64 + ED_INSTRUCTION_LEN + 2).toNat = start.toUInt64.toNat + 406 := by
      rw [UInt64.toNat_add, UInt64.toNat_add, c, two]; omega
    rw [sum] at len
    have i : ix.toNat = a.toNat + 88 + start.toUInt64.toNat := by
      have h88 : (a + 88).toNat = a.toNat + 88 := plus (by have : (88 : UInt64).toNat = 88 := rfl; omega)
      rw [← hix, plus (by rw [h88]; omega), h88]
    have h36 : (ix + 36).toNat = ix.toNat + 36 := plus (by have : (36 : UInt64).toNat = 36 := rfl; omega)
    have h112 : (ix + 36 + 112).toNat = ix.toNat + 148 := by
      rw [plus (by rw [h36]; have : (112 : UInt64).toNat = 112 := rfl; omega), h36]; rfl
    rw [em, h112, i]; omega
  · simpa using header.1

/-! ### `Observe` writes only what was signed -/

/-- `x` is not one of the `n` bytes at `p`. -/
def Outside (x p : UInt64) (n : Nat) : Prop := x.toNat < p.toNat ∨ p.toNat + n ≤ x.toNat

/-- ASSUMED RUNTIME RULE about the called programs `handler`, a hypothesis of the theorems that use it. Creating an
    account (`fundAddress`, `allocate`, `assign` by calls of the system program) changes no byte from the caller's
    stack pointer on outside the payer's header and the new account of `size` bytes of data. It is asked only for
    inputs the program passes: the list of accounts at or above the stack pointer, the payer and the new account
    there too, and a new account below 16 MiB. -/
def CreateKeeps (handler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : Prop :=
  ∀ (list fund size : UInt64) (s t : SvmState) (u : Unit), s.cpiHandler = handler → 512 ≤ s.stackSp.toNat →
    Acct s list → Acct s (s.readU64 (list + 0)) → Acct s (s.readU64 (list + 8)) → size.toNat < 2 ^ 24 →
    create list fund size s = .ok u t →
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (s.readU64 (list + 0)) 88 → Outside x (s.readU64 (list + 8)) (88 + size.toNat) →
      t.mem x = s.mem x

/-- The message and the sysvar it is in read the same in `t` as in `s`. -/
theorem Copied.back {s s' t : SvmState} {r m : UInt64} {bit : UInt8} (h : Copied s' t r m bit) (top : m.toNat + 264 < 2 ^ 62)
    (same : ∀ x : UInt64, m.toNat ≤ x.toNat → x.toNat < m.toNat + 264 → s'.mem x = s.mem x) : Copied s t r m bit := by
  have at' (o : UInt64) (l : o.toNat ≤ 264) : (m + o).toNat = m.toNat + o.toNat := plus (by omega)
  have key (o : UInt64) (l : o.toNat + 32 ≤ 264) : readPubkey s' (m + o) = readPubkey s (m + o) := by
    have e := at' o (by omega)
    exact key_same (by omega) fun x a b => same x (by omega) (by omega)
  have word (o : UInt64) (l : o.toNat + 8 ≤ 264) : s'.readU64 (m + o) = s.readU64 (m + o) := by
    have e := at' o (by omega)
    exact read64_same (by omega) fun x a b => same x (by omega) (by omega)
  have byte (o : UInt64) (l : o.toNat + 1 ≤ 264) : s'.readU8 (m + o) = s.readU8 (m + o) := by
    have e := at' o (by omega)
    exact same _ (by omega) (by omega)
  have venues : s'.readU32 (m + Msg.venue) = s.readU32 (m + Msg.venue) := by
    have e := at' Msg.venue (by decide)
    have c : Msg.venue.toNat = 176 := rfl
    exact read32_same (by omega) fun x a b => same x (by omega) (by omega)
  have decimals : s'.readU16 (m + Msg.baseDecimals) = s.readU16 (m + Msg.baseDecimals) := by
    have e := at' Msg.baseDecimals (by decide)
    have c : Msg.baseDecimals.toNat = 180 := rfl
    have e1 : (m + Msg.baseDecimals + 1).toNat = m.toNat + 181 := by
      rw [plus (by have : (1 : UInt64).toNat = 1 := rfl; omega), e, c]; rfl
    simp only [SvmState.readU16, same (m + Msg.baseDecimals) (by omega) (by omega),
      same (m + Msg.baseDecimals + 1) (by omega) (by omega)]
  have digest : digestAt s' (m + Msg.pairDigest) = digestAt s (m + Msg.pairDigest) := by
    have two (x y z : UInt64) : x + y + z = x + (y + z) := UInt64.add_assoc x y z
    simp only [digestAt, two]
    rw [word _ (by decide), word _ (by decide), word _ (by decide)]
  exact
    { mint := h.mint.trans (key _ (by decide)), pool := h.pool.trans (key _ (by decide)),
      peerPool := h.peerPool.trans (key _ (by decide)), venues := h.venues.trans venues,
      decimals := h.decimals.trans decimals, unit := h.unit.trans (byte _ (by decide)),
      price := h.price.trans (word _ (by decide)), conf := h.conf.trans (word _ (by decide)),
      depth := h.depth.trans (word _ (by decide)), obsSlot := h.obsSlot.trans (word _ (by decide)),
      obsTime := h.obsTime.trans (word _ (by decide)), signedSlot := h.signedSlot.trans (word _ (by decide)),
      signerMask := h.signerMask, flags := h.flags.trans (byte _ (by decide)), digest := h.digest.trans digest }

instance (u : UInt8) : Silent (requireUnit u) := by silent [requireUnit]
instance (m : UInt64) : Silent (requirePair m) := by silent [requirePair]
instance (m : UInt64) : Silent (requireVenues m) := by silent [requireVenues]
instance (m : UInt64) : Silent (requireNumbers m) := by silent [requireNumbers, inBand]
instance (c : UInt64) : Silent (readClock c) := by silent [readClock]
instance (a b c : UInt64) : Silent (requireFresh a b c) := by silent [requireFresh]
instance (m : UInt64) : Silent (requireMessage m) := by silent [requireMessage]
instance (a p e : UInt64) : Silent (mintRefOf a p e) := by silent [mintRefOf, owned, seedDiff, addressTail, part, requireCleanRef]

/-- What a successful `Observe` leaves at the record `r`, for the message `m` of the sysvar at `a`. -/
structure Observed (s t : SvmState) (a m r : UInt64) : Prop where
  signed : SignedIn s a m
  fresh : Fresh (s.readU64 (m + Msg.signedSlot)) (s.readU64 (m + Msg.obsTime)) s.slot s.unixTimestamp
  confidence : s.readU64 (m + Msg.conf) ≤ s.readU64 (m + Msg.price) / 20
  magic : t.readU64 (r + 0) = recordMagic
  copied : Copied s t r m (signerOfKey s (m - 96)).toUInt8

theorem SignedIn.back {s s1 : SvmState} {a m : UInt64} (h : SignedIn s1 a m) (sys : Sysvar s a)
    (same : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → s1.mem y = s.mem y) : SignedIn s a m := by
  have alow := sys.1
  have big := sys.2
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have alen : s1.readU64 (a + 80) = s.readU64 (a + 80) := by
    have e : (a + 80).toNat = a.toNat + 80 := plus (by omega)
    exact read64_same (by omega) fun z z1 _ => same z (by omega)
  have mlo : a.toNat + 236 ≤ m.toNat := h.inside.1
  have mhi : m.toNat + 256 ≤ a.toNat + 88 + (s.readU64 (a + 80)).toNat := by rw [← alen]; exact h.inside.2
  have signedIn := h
  have w (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) (k : y.toNat + 8 ≤ 2 ^ 64) : s1.readU64 y = s.readU64 y :=
    read64_same k fun z z1 _ => same z (by omega)
  have h16 (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) (k : y.toNat + 2 ≤ 2 ^ 64) : s1.readU16 y = s.readU16 y := by
    have k1 : (y + 1).toNat = y.toNat + 1 := plus (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    simp only [SvmState.readU16, same y l, same (y + 1) (by omega)]
  have keys (y w0 w1 w2 w3 : UInt64) (l : s.stackSp.toNat ≤ y.toNat) (k : y.toNat + 32 ≤ 2 ^ 63) :
      keyMatches s1 y w0 w1 w2 w3 = keyMatches s y w0 w1 w2 w3 := by
    have at' (o : UInt64) (lo : o.toNat ≤ 24) : (y + o).toNat = y.toNat + o.toNat := plus (by omega)
    have q (o : UInt64) (lo : o.toNat ≤ 24) : s1.readU64 (y + o) = s.readU64 (y + o) := by
      have e := at' o lo
      exact w _ (by omega) (by omega)
    simp only [keyMatches, q 0 (by decide), q 8 (by decide), q 16 (by decide), q 24 (by decide)]
  obtain ⟨sv, inside, index, ix', within, none_, size_, hix, ed, h0, h1, hm, nz⟩ := signedIn
  have add (z o : UInt64) (l : z.toNat + o.toNat < 2 ^ 64) : (z + o).toNat = z.toNat + o.toNat := plus l
  have c2 : (2 : UInt64).toNat = 2 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c36 : (36 : UInt64).toNat = 36 := rfl
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have c112 : (112 : UInt64).toNat = 112 := rfl
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have a8 := add a 8 (by omega)
  have a88 := add a 88 (by omega)
  have len := alen
  have lenBig : (s.readU64 (a + 80)).toNat < 2 ^ 61 := by omega
  rw [alen] at hix
  rw [alen] at index within
  -- the current instruction and the start of the one before it
  have len4 : 2 ≤ (s.readU64 (a + 80)).toNat := by omega
  have l2 : (s.readU64 (a + 80) - 2).toNat = (s.readU64 (a + 80)).toNat - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), c2]
  have atLast : (a + 88 + (s.readU64 (a + 80) - 2)).toNat = a.toNat + 88 + ((s.readU64 (a + 80)).toNat - 2) := by
    rw [add _ _ (by omega), a88, l2, c88]
  have cur : s1.readU16 (a + 88 + (s.readU64 (a + 80) - 2)) = s.readU16 (a + 88 + (s.readU64 (a + 80) - 2)) :=
    h16 _ (by omega) (by omega)
  rw [cur] at hix index within
  have count : s1.readU16 (a + 88) = s.readU16 (a + 88) := h16 _ (by omega) (by omega)
  rw [count] at index
  generalize hc : (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toUInt64 = current at hix index within
  have cb : current.toNat < 65536 := by rw [← hc]; simpa using (s.readU16 (a + 88 + (s.readU64 (a + 80) - 2))).toNat_lt
  have m2 : (2 * current).toNat = 2 * current.toNat := by rw [UInt64.toNat_mul, c2]; omega
  have atStart : (a + 88 + 2 * current).toNat = a.toNat + 88 + 2 * current.toNat := by rw [add _ _ (by omega), a88, m2, c88]
  have st : s1.readU16 (a + 88 + 2 * current) = s.readU16 (a + 88 + 2 * current) := h16 _ (by omega) (by omega)
  rw [st] at hix within
  have ixlo : a.toNat + 88 ≤ ix'.toNat ∧ ix'.toNat < 2 ^ 62 := by
    generalize (s.readU16 (a + 88 + 2 * current)) = start at hix
    have sb : start.toUInt64.toNat < 65536 := by simpa using start.toNat_lt
    have e : ix'.toNat = a.toNat + 88 + start.toUInt64.toNat := by rw [hix, add _ _ (by omega), a88, c88]
    omega
  have i2 := add ix' 2 (by omega)
  have i34 := add ix' 34 (by have : (34 : UInt64).toNat = 34 := rfl; omega)
  have c34 : (34 : UInt64).toNat = 34 := rfl
  rw [h16 ix' (by omega) (by omega)] at none_
  rw [h16 (ix' + 34) (by omega) (by omega)] at size_
  have i36 := add ix' 36 (by omega)
  have h00 := add (ix' + 36) 0 (by omega)
  have h08 := add (ix' + 36) 8 (by omega)
  have h16' := add (ix' + 36) 16 (by omega)
  refine ⟨?_, ⟨mlo, mhi⟩, by rw [hc]; exact index, ix', by rw [hc]; exact within, none_, size_, ?_, ?_, ?_, ?_, hm, ?_⟩
  · rwa [keys _ _ _ _ _ (by omega) (by omega)] at sv
  · rw [hc]; exact hix
  · rwa [keys _ _ _ _ _ (by omega) (by omega)] at ed
  · rwa [w _ (by omega) (by omega)] at h0
  · rwa [w _ (by omega) (by omega)] at h1
  · have q (w0 w1 w2 w3 : UInt64) :
        keyMatches s1 (ix' + 36 + 16) w0 w1 w2 w3 = keyMatches s (ix' + 36 + 16) w0 w1 w2 w3 :=
      keys _ _ _ _ _ (by omega) (by omega)
    simpa only [signerOfKey, q] using nz

/-- `signedMessage` run after writes to new stack only, told about the state before them. -/
theorem signedMessage_at {a signer m : UInt64} {s s1 s2 : SvmState} (h : signedMessage a signer s1 = .ok m s2)
    (sys : Sysvar s a) (low : s1.stackSp.toNat ≤ s.stackSp.toNat)
    (same : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → s1.mem y = s.mem y) :
    SignedIn s a m ∧ s2 = s1.writeU64 (signer + 0) (signerOfKey s (m - 96)) := by
  have alow := sys.1
  have big := sys.2
  have c80 : (80 : UInt64).toNat = 80 := rfl
  have alen : s1.readU64 (a + 80) = s.readU64 (a + 80) := by
    have e : (a + 80).toNat = a.toNat + 80 := plus (by omega)
    exact read64_same (by omega) fun z z1 _ => same z (by omega)
  have sys1 : Sysvar s1 a := ⟨Nat.le_trans low sys.1, by rw [alen]; exact sys.2⟩
  obtain ⟨signedIn, ix, em, e_s2⟩ := signedMessage_ok h sys1
  have mlo : a.toNat + 236 ≤ m.toNat := signedIn.inside.1
  have mhi : m.toNat + 256 ≤ a.toNat + 88 + (s.readU64 (a + 80)).toNat := by rw [← alen]; exact signedIn.inside.2
  refine ⟨signedIn.back sys same, ?_⟩
  clear h
  have ix96 : ix + 36 + 16 = m - 96 := by
    have e : ix + 36 + 112 = ix + 36 + 16 + 96 := by simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [em, e, UInt64.add_sub_cancel]
  have c96 : (96 : UInt64).toNat = 96 := rfl
  have le : (96 : UInt64) ≤ m := UInt64.le_iff_toNat_le.mpr (by omega)
  have kv : (ix + 36 + 16).toNat = m.toNat - 96 := by rw [ix96, UInt64.toNat_sub_of_le _ _ le, c96]
  have keys (w0 w1 w2 w3 : UInt64) :
      keyMatches s1 (ix + 36 + 16) w0 w1 w2 w3 = keyMatches s (ix + 36 + 16) w0 w1 w2 w3 := by
    have q (o : UInt64) (lo : o.toNat ≤ 24) : s1.readU64 (ix + 36 + 16 + o) = s.readU64 (ix + 36 + 16 + o) := by
      have e : (ix + 36 + 16 + o).toNat = (ix + 36 + 16).toNat + o.toNat := plus (by omega)
      exact read64_same (by omega) fun z z1 _ => same z (by omega)
    simp only [keyMatches, q 0 (by decide), q 8 (by decide), q 16 (by decide), q 24 (by decide)]
  have bit : signerOfKey s1 (ix + 36 + 16) = signerOfKey s (ix + 36 + 16) := by simp only [signerOfKey, keys]
  rw [e_s2, bit, ix96]

/-- The end of `Observe`: what it leaves at `r`, from a state `s7` that agrees with `s` from `top` on outside
    the new account `x` and the payer `p`. -/
def Ends (s t : SvmState) (r m signer x p : UInt64) (top : Nat) : Prop :=
  t.readU64 (r + 0) = recordMagic ∧ ∃ s7 : SvmState,
    (∀ y : UInt64, top ≤ y.toNat → Outside y x 280 → Outside y p 88 → s7.mem y = s.mem y) ∧
      Copied s7 t r m (s7.readU8 signer)

theorem update_ends {x program m signer p : UInt64} {u : Unit} {s t : SvmState} {top : Nat}
    (h : (do
      let r ← recordOf x program
      SolanaM.require ((← loadU64 m Msg.obsTime) > (← loadU64 r Rec.obsTime)) errNotNewer
      requireSourceSlot m
      writeRecord r m signer : SolanaM Unit) s = .ok u t)
    (room : 168 ≤ s.stackSp.toNat) (under : s.stackSp.toNat ≤ top) (rbig : (x + 88).toNat + 192 < 2 ^ 62)
    (mtop : m.toNat + 264 < 2 ^ 62) (far : (x + 88).toNat + 192 ≤ m.toNat ∨ m.toNat + 264 ≤ (x + 88).toNat)
    (away : (x + 88).toNat + 192 ≤ signer.toNat ∨ signer.toNat + 8 ≤ (x + 88).toNat)
    (stack : s.stackSp.toNat ≤ (x + 88).toNat) : Ends s t (x + 88) m signer x p top := by
  obtain ⟨r, s7, rec_, h⟩ := bind_ok.mp h
  obtain ⟨er, isof, f7⟩ := recordOf_ok rec_ room
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  rw [er] at h
  obtain ⟨copied, wr, -⟩ := writeRecord_ok h rbig mtop far away
  refine ⟨?_, s7, fun y l _ _ => f7.mem y (by omega) (Or.inr (by omega)), copied⟩
  have e0 : x + 88 + 0 = x + 88 := UInt64.add_zero _
  have kept : s7.readU64 (x + 88) = s.readU64 (x + 88) :=
    read64_same (by omega) fun z z1 _ => f7.mem z (by omega) (Or.inr (by omega))
  rw [e0, wr.r64 (p := x + 88) (by omega) (by omega), kept]
  exact isof.2.2

/-- `createAt` after the four words of its account list: it writes the list, the seed block and, through the
    calls that `CreateKeeps` speaks of, the payer's header and the new account. -/
theorem createAt_ok {β : Type} {lst seeds n fund size p x : UInt64} {k : UInt8 → SolanaM β} {s t : SvmState} {b : β}
    (h : (createAt lst seeds n fund size >>= k) s = .ok b t) (creates : CreateKeeps s.cpiHandler)
    (room : 512 ≤ s.stackSp.toNat)
    (order : lst.toNat + 40 ≤ seeds.toNat) (small : seeds.toNat + 176 < 2 ^ 62)
    (nb : (16 * n).toNat + 8 ≤ 160) (nb8 : (16 * n + 8).toNat + 8 ≤ 160)
    (payer : s.readU64 (lst + 0) = p) (new : s.readU64 (lst + 8) = x)
    (above : s.stackSp.toNat ≤ lst.toNat) (pa : Acct s p) (xa : Acct s x) (sized : size.toNat < 2 ^ 24) :
    ∃ (bump : UInt8) (s' : SvmState), k bump s' = .ok b t ∧
      ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → Outside y lst 40 → Outside y seeds 176 → Outside y p 88 →
        Outside y x (88 + size.toNat) → s'.mem y = s.mem y := by
  have at' (b o : UInt64) (l : b.toNat + o.toNat < 2 ^ 64) : (b + o).toNat = b.toNat + o.toNat := plus l
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c4 : (4 : UInt64).toNat = 4 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have c112 : (112 : UInt64).toNat = 112 := rfl
  have c120 : (120 : UInt64).toNat = 120 := rfl
  have l0 := at' lst 0 (by omega)
  have l8 := at' lst 8 (by omega)
  have l32 := at' lst 32 (by omega)
  have s4 := at' seeds 4 (by omega)
  have s16 := at' seeds 16 (by omega)
  have s112 := at' seeds 112 (by omega)
  have s120 := at' seeds 120 (by omega)
  have vec (o : UInt64) (l : o.toNat + 8 ≤ 160) : (seeds + 16 + o).toNat = seeds.toNat + 16 + o.toNat := by
    rw [at' (seeds + 16) o (by omega), s16, c16]
  have v1 := vec _ nb
  have v2 := vec _ nb8
  unfold createAt signerFor part at h
  simp only [bind_next] at h
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, c5, st5, h⟩ := bind_ok.mp h
  have w5 : Wrote seeds.toNat 176 s c5 := by
    rw [store8_ok.mp st5]; exact (wrote8 s).wide (by omega) (by omega)
  obtain ⟨_, c6, st6, h⟩ := bind_ok.mp h
  have w6 : Wrote seeds.toNat 176 s c6 := by
    rw [store64_ok.mp st6]; exact w5.also ((wrote64 c5 (by omega)).wide (by omega) (by omega))
  obtain ⟨_, c7, st7, h⟩ := bind_ok.mp h
  have w7 : Wrote seeds.toNat 176 s c7 := by
    rw [store64_ok.mp st7]; exact w6.also ((wrote64 c6 (by omega)).wide (by omega) (by omega))
  obtain ⟨_, c8', st8, h⟩ := bind_ok.mp h
  have w8 : Wrote seeds.toNat 176 s c8' := by
    rw [store64_ok.mp st8]; exact w7.also ((wrote64 c7 (by omega)).wide (by omega) (by omega))
  obtain ⟨_, c9, st9, h⟩ := bind_ok.mp h
  have w9 : Wrote seeds.toNat 176 s c9 := by
    rw [store64_ok.mp st9]; exact w8.also ((wrote64 c8' (by omega)).wide (by omega) (by omega))
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := (pure_ok.mp c).2; rw [es] at h; clear c es
  obtain ⟨_, c10, st10, h⟩ := bind_ok.mp h
  have w10 : Wrote (lst + 32).toNat 8 c9 c10 := by
    rw [store64_ok.mp st10]; exact wrote64 c9 (by omega)
  obtain ⟨_, c11, made, h⟩ := bind_ok.mp h
  have keptWord (o : UInt64) (l : (lst + o).toNat + 8 ≤ lst.toNat + 32) (m : lst.toNat ≤ (lst + o).toNat) :
      c10.readU64 (lst + o) = s.readU64 (lst + o) := by
    rw [w10.r64 (by omega) (by omega), w9.r64 (by omega) (by omega)]
  have called : c10.cpiHandler = s.cpiHandler := by
    rw [store64_ok.mp st10, store64_ok.mp st9, store64_ok.mp st8, store64_ok.mp st7, store64_ok.mp st6, store8_ok.mp st5]
    rfl
  have sp10 : c10.stackSp = s.stackSp := by rw [w10.sp, w9.sp]
  have word0 : c10.readU64 (lst + 0) = p := (keptWord 0 (by omega) (by omega)).trans payer
  have word8 : c10.readU64 (lst + 8) = x := (keptWord 8 (by omega) (by omega)).trans new
  have here {y : UInt64} (a : Acct s y) : Acct c10 y := by unfold Acct at a ⊢; rw [sp10]; exact a
  have kept := creates _ _ _ _ _ _ called (by rw [sp10]; exact room) (here ⟨above, by omega⟩) (word0 ▸ here pa) (word8 ▸ here xa)
    sized made
  rw [word0, word8, sp10] at kept
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := (pure_ok.mp c).2; rw [es] at h; clear c es
  refine ⟨_, c11, h, fun y l ol os op ox => ?_⟩
  unfold Outside at ol os
  rw [kept y l op ox, w10.mem y (by omega), w9.mem y (by omega)]

theorem create_ends {x program data system m signer p lst seeds : UInt64} {u : Unit} {s t : SvmState} {top : Nat}
    (h : (do
      requireSourceSlot m
      storeU64 lst 0 p
      storeU64 lst 8 x
      storeU64 lst 16 system
      storeU64 lst 24 program
      let bump ← createAt lst seeds 4 (← loadU64 data 1) recordSize
      let r := AccountView.dataPtr x
      storeU64 r 0 recordMagic
      storeU8 r Rec.bump bump
      writeRecord r m signer : SolanaM Unit) s = .ok u t)
    (creates : CreateKeeps s.cpiHandler) (room : 512 ≤ s.stackSp.toNat) (below : s.stackSp.toNat ≤ lst.toNat) (order : lst.toNat + 40 ≤ seeds.toNat)
    (under : seeds.toNat + 176 ≤ top) (small : top < 2 ^ 62) (rbig : (x + 88).toNat + 192 < 2 ^ 62)
    (mtop : m.toNat + 264 < 2 ^ 62) (far : (x + 88).toNat + 192 ≤ m.toNat ∨ m.toNat + 264 ≤ (x + 88).toNat)
    (away : (x + 88).toNat + 192 ≤ signer.toNat ∨ signer.toNat + 8 ≤ (x + 88).toNat) (xs : x.toNat < 2 ^ 62)
    (pa : Acct s p) (xa : Acct s x) :
    Ends s t (x + 88) m signer x p top := by
  have at' (b o : UInt64) (l : b.toNat + o.toNat < 2 ^ 64) : (b + o).toNat = b.toNat + o.toNat := plus l
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have c24 : (24 : UInt64).toNat = 24 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have l0 := at' lst 0 (by omega)
  have l8 := at' lst 8 (by omega)
  have l16 := at' lst 16 (by omega)
  have l24 := at' lst 24 (by omega)
  have l32 := at' lst 32 (by omega)
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, c1, st, h⟩ := bind_ok.mp h
  have e1 := store64_ok.mp st
  obtain ⟨_, c2, st2, h⟩ := bind_ok.mp h
  have e2 := store64_ok.mp st2
  obtain ⟨_, c3, st3, h⟩ := bind_ok.mp h
  have e3 := store64_ok.mp st3
  obtain ⟨_, c4, st4, h⟩ := bind_ok.mp h
  have e4 := store64_ok.mp st4
  have w1 : Wrote (lst + 0).toNat 8 s c1 := by rw [e1]; exact wrote64 s (by omega)
  have w2 : Wrote (lst + 8).toNat 8 c1 c2 := by rw [e2]; exact wrote64 c1 (by omega)
  have w3 : Wrote (lst + 16).toNat 8 c2 c3 := by rw [e3]; exact wrote64 c2 (by omega)
  have w4 : Wrote (lst + 24).toNat 8 c3 c4 := by rw [e4]; exact wrote64 c3 (by omega)
  have payer4 : c4.readU64 (lst + 0) = p := by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), e1]
    exact SvmState.readU64_writeU64_same _ _ _
  have new4 : c4.readU64 (lst + 8) = x := by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), e2]
    exact SvmState.readU64_writeU64_same _ _ _
  have w14 : Wrote lst.toNat 40 s c4 :=
    (((w1.wide (by omega) (by omega)).also (w2.wide (by omega) (by omega))).also (w3.wide (by omega) (by omega))).also
      (w4.wide (by omega) (by omega))
  have size : 88 + recordSize.toNat = 280 := rfl
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  have called : c4.cpiHandler = s.cpiHandler := by rw [e4, e3, e2, e1]; rfl
  obtain ⟨bump, c11, h, kept⟩ := createAt_ok h (called ▸ creates) (by rw [w14.sp]; exact room) order (by omega) (by decide) (by decide) payer4 new4
    (by rw [w14.sp]; exact below) (by unfold Acct at pa ⊢; rw [w14.sp]; exact pa) (by unfold Acct at xa ⊢; rw [w14.sp]; exact xa) (by decide)
  rw [w14.sp, size] at kept
  have rEq : AccountView.dataPtr x = x + 88 := rfl
  rw [rEq] at h
  have e0 : x + 88 + 0 = x + 88 := UInt64.add_zero _
  have n111 : (Rec.bump : UInt64).toNat = 111 := rfl
  have r111 : (x + 88 + Rec.bump).toNat = (x + 88).toNat + 111 := by rw [at' (x + 88) Rec.bump (by omega), n111]
  obtain ⟨_, c12, st12, h⟩ := bind_ok.mp h
  have w12 : Wrote (x + 88).toNat 8 c11 c12 := by
    rw [store64_ok.mp st12, e0]; exact wrote64 c11 (by omega)
  have magic12 : c12.readU64 (x + 88) = recordMagic := by
    rw [store64_ok.mp st12, e0]; exact SvmState.readU64_writeU64_same _ _ _
  obtain ⟨_, c13, st13, h⟩ := bind_ok.mp h
  have w13 : Wrote (x + 88 + Rec.bump).toNat 1 c12 c13 := by
    rw [store8_ok.mp st13]; exact wrote8 c12
  obtain ⟨copied, wr, -⟩ := writeRecord_ok h rbig mtop far away
  refine ⟨?_, c13, fun y l ox op => ?_, copied⟩
  · rw [e0, wr.r64 (p := x + 88) (by omega) (by omega),
      read64_same (p := x + 88) (by omega) fun z _ z2 => w13.mem z (by omega)]
    exact magic12
  · have xsmall : (x + 88).toNat = x.toNat + 88 := at' x 88 (by have : (88 : UInt64).toNat = 88 := rfl; omega)
    unfold Outside at ox
    have ol : Outside y lst 40 := Or.inr (by omega)
    have os : Outside y seeds 176 := Or.inr (by omega)
    rw [w13.mem y (by omega), w12.mem y (by omega), kept y (by omega) ol os op ox, w14.mem y (by omega)]

/-- The part of `Observe` that derives the record's address writes only its seed block, and then goes on
    with `A` for a new account or `B` for an existing one. -/
theorem seeds_ok {tag : UInt32} {m signer program target seeds : UInt64} {A B : SolanaM Unit} {u : Unit} {s5 t : SvmState}
    (h : (do
      seedTag seeds tag
      part (seeds + 16) 1 (m + Msg.mint) 32
      part (seeds + 16) 2 (m + Msg.pool) 32
      part (seeds + 16) 3 signer 1
      findSeeds seeds 4 program errAddress
      SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (seeds + 128)) errAddress
      if (← absent target) then A else B) s5 = .ok u t)
    (seedsBig : seeds.toNat + 176 < 2 ^ 64) :
    ∃ s6, Wrote seeds.toNat 176 s5 s6 ∧ s6.cpiHandler = s5.cpiHandler ∧ (A s6 = .ok u t ∨ B s6 = .ok u t) := by
  unfold seedTag part findSeeds at h
  simp only [bind_next, UInt64.reduceMul, UInt64.reduceAdd] at h
  have blk : Wrote seeds.toNat 176 s5 s5 := Wrote.none _ _ _
  have same : s5.cpiHandler = s5.cpiHandler := rfl
  repeat
    obtain ⟨_, next, one, h⟩ := bind_ok.mp h
    have kept : next.cpiHandler = s5.cpiHandler := (handler_ok one).trans same
    have grown : Wrote seeds.toNat 176 s5 next := by
      first
        | (rw [store32_ok] at one; rw [one]; exact more32 blk (by decide) seedsBig)
        | (rw [store64_ok] at one; rw [one]; simp only [UInt64.add_assoc, UInt64.reduceAdd]; exact more64 blk (by decide) seedsBig)
    clear one blk same
    have blk := grown
    have same := kept
    clear grown kept
  obtain ⟨rc, s6, found, h⟩ := bind_ok.mp h
  have w6 := find_wrote (m := 176) found ⟨by decide, by decide⟩ seedsBig
  refine ⟨s6, blk.also w6, (handler_ok found).trans same, ?_⟩
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  obtain ⟨isAbsent, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  cases isAbsent
  · exact Or.inr h
  · exact Or.inl h

/-- **`Observe` writes only what was signed** (the first missing lemma of TH-33). After a success the record
    (account 1) holds the fields of the message that the accepted Ed25519 instruction carries and the bit of
    the compiled key it names; the message was fresh and within the confidence limit. -/
theorem observe_writes {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : observe arr data program s = .ok u t)
    (creates : CreateKeeps s.cpiHandler) (room : 1024 ≤ s.stackSp.toNat) (list : Acct s arr)
    (sys : Sysvar s (s.readU64 (arr + 8 * 2))) (payer : Acct s (s.readU64 (arr + 8 * 0)))
    (target : s.stackSp.toNat ≤ (s.readU64 (arr + 8 * 1)).toNat ∧ (s.readU64 (arr + 8 * 1)).toNat + 280 < 2 ^ 62)
    (apart : (s.readU64 (arr + 8 * 1)).toNat + 280 ≤ (s.readU64 (arr + 8 * 2)).toNat ∨
      (s.readU64 (arr + 8 * 2)).toNat + 96 + (s.readU64 (s.readU64 (arr + 8 * 2) + 80)).toNat ≤ (s.readU64 (arr + 8 * 1)).toNat)
    (apartPayer : (s.readU64 (arr + 8 * 0)).toNat + 88 ≤ (s.readU64 (arr + 8 * 2)).toNat ∨
      (s.readU64 (arr + 8 * 2)).toNat + 96 + (s.readU64 (s.readU64 (arr + 8 * 2) + 80)).toNat ≤ (s.readU64 (arr + 8 * 0)).toNat) :
    ∃ m : UInt64, Observed s t (s.readU64 (arr + 8 * 2)) m (s.readU64 (arr + 8 * 1) + 88) := by
  have lim := s.stackSp.toNat_lt
  generalize ha : s.readU64 (arr + 8 * 2) = a at sys apart apartPayer ⊢
  generalize hx : s.readU64 (arr + 8 * 1) = x at target apart ⊢
  generalize hp : s.readU64 (arr + 8 * 0) = p at payer apartPayer
  unfold observe at h
  obtain ⟨v0, s0, a0, h⟩ := bind_ok.mp h
  unfold acc at a0
  obtain ⟨e0, es⟩ := load64_ok.mp a0
  rw [es, e0, hp] at h; clear a0 es e0
  obtain ⟨v1, s0, a1, h⟩ := bind_ok.mp h
  unfold acc at a1
  obtain ⟨e1, es⟩ := load64_ok.mp a1
  rw [es, e1, hx] at h; clear a1 es e1
  obtain ⟨v2, s0, a3, h⟩ := bind_ok.mp h
  have es := reads a3; rw [es] at h; clear a3 es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  -- the signer word
  obtain ⟨signer, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨es, sp1, f1⟩ := alloc_frame al (by decide) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  rw [n8] at es f1
  have q1 : s1.cpiHandler = s.cpiHandler := handler_ok al
  obtain ⟨v, s0, a2, h⟩ := bind_ok.mp h
  unfold acc at a2
  obtain ⟨e2, es2⟩ := load64_ok.mp a2
  have e2a : v = a := by rw [e2, word f1 list (by decide), ha]
  rw [es2, e2a] at h; clear a2 es2 e2 e2a al
  obtain ⟨m, s2, sm, h⟩ := bind_ok.mp h
  have same1 (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) : s1.mem y = s.mem y := f1.mem y l (Or.inr (by omega))
  obtain ⟨signedAt, e_s2⟩ := signedMessage_at sm sys f1.low same1
  clear sm
  have mlo : a.toNat + 236 ≤ m.toNat := signedAt.inside.1
  have mhi : m.toNat + 256 ≤ a.toNat + 88 + (s.readU64 (a + 80)).toNat := signedAt.inside.2
  have big := sys.2
  have alow := sys.1
  have mtop : m.toNat + 264 < 2 ^ 62 := by omega
  have c0 : signer + 0 = signer := UInt64.add_zero signer
  rw [c0] at e_s2
  have q2 : s2.cpiHandler = s.cpiHandler := by rw [e_s2]; exact q1
  have w2 : Wrote signer.toNat 8 s1 s2 := by rw [e_s2]; exact wrote64 s1 (by omega)
  have bit8 : s2.readU8 signer = (signerOfKey s (m - 96)).toUInt8 := by
    rw [e_s2, ← low_byte, SvmState.readU64_writeU64_same]
  have time2 : s2.slot = s.slot ∧ s2.unixTimestamp = s.unixTimestamp := by rw [e_s2]; exact ⟨f1.slot, f1.time⟩
  have sp2 : s2.stackSp.toNat = signer.toNat := by rw [w2.sp, sp1]
  have mem2 (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) : s2.mem y = s.mem y := by
    rw [w2.mem y (Or.inr (by omega))]; exact same1 y l
  clear e_s2 sp1 w2 same1 f1
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es' := reads c; rw [es'] at h; clear c es'
  obtain ⟨_, s3, msg, h⟩ := bind_ok.mp h
  have q3 : s3.cpiHandler = s.cpiHandler := (handler_ok msg).trans q2
  have macct : Acct s2 m := ⟨by omega, by omega⟩
  obtain ⟨fresh, conf, f3⟩ := requireMessage_ok msg (by omega) macct
  clear msg
  have mword (o : UInt64) (l : o.toNat + 8 ≤ 256) : s2.readU64 (m + o) = s.readU64 (m + o) := by
    have e : (m + o).toNat = m.toNat + o.toNat := plus (by omega)
    exact read64_same (by omega) fun z z1 _ => mem2 z (by omega)
  rw [mword Msg.signedSlot (by decide), mword Msg.obsTime (by decide), time2.1, time2.2] at fresh
  rw [mword Msg.conf (by decide), mword Msg.price (by decide)] at conf
  have r3 := f3.room
  have l3 := f3.low
  obtain ⟨seeds, s4, al4, h⟩ := bind_ok.mp h
  have n176 : seedBlock.toNat = 176 := rfl
  obtain ⟨e4, sp4, f4⟩ := alloc_frame al4 (by decide) (by omega)
  rw [n176] at e4 f4
  obtain ⟨lst, s5, al5, h⟩ := bind_ok.mp h
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have sp4n : s4.stackSp.toNat = seeds.toNat := by rw [sp4]
  obtain ⟨e5, sp5, f5⟩ := alloc_frame al5 (by decide) (by omega)
  rw [n40] at e5 f5
  have sp5n : s5.stackSp.toNat = lst.toNat := by rw [sp5]
  have f25 := (f3.trans f4).trans f5
  have q5 : s5.cpiHandler = s.cpiHandler := (handler_ok al5).trans ((handler_ok al4).trans q3)
  clear al4 al5 sp4 sp5
  obtain ⟨venue, s0, lv, h⟩ := bind_ok.mp h
  have es' := reads lv; rw [es'] at h; clear lv es'
  obtain ⟨s6, blk6, q6, h⟩ := seeds_ok h (by omega)
  -- from the start of the instruction to here
  have sp6 : s6.stackSp.toNat = lst.toNat := by rw [blk6.sp, sp5n]
  have mem6 (y : UInt64) (l : signer.toNat ≤ y.toNat) : s6.mem y = s2.mem y := by
    rw [blk6.mem y (Or.inr (by omega))]; exact f25.mem y (by omega) (Or.inr (by omega))
  have keep6 (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) : s6.mem y = s.mem y := (mem6 y (by omega)).trans (mem2 y l)
  have bit6 : s6.readU8 signer = (signerOfKey s (m - 96)).toUInt8 := by
    rw [← bit8]; exact mem6 signer (Nat.le_refl _)
  have xlow := target.1
  have xtop := target.2
  have x88 : (x + 88).toNat = x.toNat + 88 := plus (by have : (88 : UInt64).toNat = 88 := rfl; omega)
  have far : (x + 88).toNat + 192 ≤ m.toNat ∨ m.toNat + 264 ≤ (x + 88).toNat := by
    rcases apart with q | q
    · left; omega
    · right; omega
  have rbig : (x + 88).toNat + 192 < 2 ^ 62 := by omega
  have away : (x + 88).toNat + 192 ≤ signer.toNat ∨ signer.toNat + 8 ≤ (x + 88).toNat := Or.inr (by omega)
  have done : (∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → s6.mem y = s.mem y) →
      Ends s6 t (x + 88) m signer x p signer.toNat → Observed s t a m (x + 88) := by
    intro same ⟨magic, s7, keep, copied⟩
    have bit7 : s7.readU8 signer = (signerOfKey s (m - 96)).toUInt8 := by
      rw [← bit6]
      exact keep signer (by omega) (Or.inl (by omega)) (Or.inl (by have := payer.1; omega))
    rw [bit7] at copied
    refine ⟨signedAt, fresh, conf, magic, copied.back mtop fun y y1 y2 => ?_⟩
    have ylow : s.stackSp.toNat ≤ y.toNat := by omega
    rw [keep y (by omega) ?_ ?_]
    · exact keep6 y ylow
    · unfold Outside
      rcases apart with q | q
      · right; omega
      · left; omega
    · unfold Outside
      rcases apartPayer with q | q
      · right; omega
      · left; omega
  have sp6n : s6.stackSp.toNat = lst.toNat := sp6
  rcases h with h | h
  · have e := create_ends h ((q6.trans q5) ▸ creates) (by omega) (by omega) (by omega) (top := signer.toNat) (by omega) (by omega) rbig mtop far away (by omega)
      ⟨by have := payer.1; omega, payer.2⟩ ⟨by omega, by omega⟩
    exact ⟨m, done keep6 e⟩
  · have e := update_ends h (by omega) (top := signer.toNat) (by omega) rbig mtop far away (by omega) (p := p)
    exact ⟨m, done keep6 e⟩

/-! ### No other instruction makes or changes a record

`Aggregate` and `Publish` write one account each, which `aggregate_accepts` and `publish_shows` pin down.
The two instructions that create accounts are below: outside the payer's header and the new account they
change nothing above the stack, and what they create does not have the magic of a record. -/

/-- `InitMintRef` (opcode 3): the new account is a mint reference, not a record. -/
theorem init_mint_ref_writes {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : initMintRef arr data program s = .ok u t) (creates : CreateKeeps s.cpiHandler) (room : 1024 ≤ s.stackSp.toNat)
    (payer : Acct s (s.readU64 (arr + 8 * 0))) (target : Acct s (s.readU64 (arr + 8 * 1))) :
    (∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → Outside y (s.readU64 (arr + 8 * 0)) 88 →
        Outside y (s.readU64 (arr + 8 * 1)) (88 + 224) → t.mem y = s.mem y) ∧
      t.readU64 (s.readU64 (arr + 8 * 1) + 88) = mintRefMagic ∧ mintRefMagic ≠ recordMagic := by
  have lim := s.stackSp.toNat_lt
  have under : s.stackSp.toNat < 2 ^ 62 := by have := payer.1; have := payer.2; omega
  generalize hx : s.readU64 (arr + 8 * 1) = x at target ⊢
  generalize hp : s.readU64 (arr + 8 * 0) = p at payer ⊢
  unfold initMintRef at h
  obtain ⟨v0, s0, a0, h⟩ := bind_ok.mp h
  unfold acc at a0
  obtain ⟨e0, es⟩ := load64_ok.mp a0
  rw [es, e0, hp] at h; clear a0 es e0
  obtain ⟨v1, s0, a1, h⟩ := bind_ok.mp h
  unfold acc at a1
  obtain ⟨e1, es⟩ := load64_ok.mp a1
  rw [es, e1, hx] at h; clear a1 es e1
  obtain ⟨system, s0, a2, h⟩ := bind_ok.mp h
  have es := reads a2; rw [es] at h; clear a2 es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨seeds, s4, al4, h⟩ := bind_ok.mp h
  have n176 : seedBlock.toNat = 176 := rfl
  obtain ⟨e4, sp4, f4⟩ := alloc_frame al4 (by decide) (by omega)
  rw [n176] at e4 f4
  obtain ⟨lst, s5, al5, h⟩ := bind_ok.mp h
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have sp4n : s4.stackSp.toNat = seeds.toNat := by rw [sp4]
  obtain ⟨e5, sp5, f5⟩ := alloc_frame al5 (by decide) (by omega)
  rw [n40] at e5 f5
  have sp5n : s5.stackSp.toNat = lst.toNat := by rw [sp5]
  have f25 := f4.trans f5
  have q5 : s5.cpiHandler = s.cpiHandler := (handler_ok al5).trans (handler_ok al4)
  clear al4 al5 sp4 sp5
  have seedsBig : seeds.toNat + 176 < 2 ^ 64 := by omega
  unfold seedTag part findSeeds at h
  simp only [bind_next, UInt64.reduceMul, UInt64.reduceAdd] at h
  have blk : Wrote seeds.toNat 176 s5 s5 := Wrote.none _ _ _
  have same : s5.cpiHandler = s5.cpiHandler := rfl
  repeat
    obtain ⟨_, next, one, h⟩ := bind_ok.mp h
    have kept : next.cpiHandler = s5.cpiHandler := (handler_ok one).trans same
    have grown : Wrote seeds.toNat 176 s5 next := by
      first
        | (rw [store32_ok] at one; rw [one]; exact more32 blk (by decide) seedsBig)
        | (rw [store64_ok] at one; rw [one]; simp only [UInt64.add_assoc, UInt64.reduceAdd]; exact more64 blk (by decide) seedsBig)
    clear one blk same
    have blk := grown
    have same := kept
    clear grown kept
  obtain ⟨rc, s6, found, h⟩ := bind_ok.mp h
  have w6 := find_wrote (m := 176) found ⟨by decide, by decide⟩ seedsBig
  have blk6 := blk.also w6
  have q6 : s6.cpiHandler = s.cpiHandler := (handler_ok found).trans (same.trans q5)
  clear found w6 blk
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  have sp6n : s6.stackSp.toNat = lst.toNat := by rw [blk6.sp, sp5n]
  have keep6 (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) : s6.mem y = s.mem y := by
    rw [blk6.mem y (Or.inr (by omega))]; exact f25.mem y (by omega) (Or.inr (by omega))
  have at' (b o : UInt64) (l : b.toNat + o.toNat < 2 ^ 64) : (b + o).toNat = b.toNat + o.toNat := plus l
  have l0 := at' lst 0 (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  have l8 := at' lst 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have l16 := at' lst 16 (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have l24 := at' lst 24 (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have c24 : (24 : UInt64).toNat = 24 := rfl
  obtain ⟨_, c1, st, h⟩ := bind_ok.mp h
  have e1 := store64_ok.mp st
  obtain ⟨_, c2, st2, h⟩ := bind_ok.mp h
  have e2 := store64_ok.mp st2
  obtain ⟨_, c3, st3, h⟩ := bind_ok.mp h
  have e3 := store64_ok.mp st3
  obtain ⟨_, c4, st4, h⟩ := bind_ok.mp h
  have e4' := store64_ok.mp st4
  have w1 : Wrote (lst + 0).toNat 8 s6 c1 := by rw [e1]; exact wrote64 s6 (by omega)
  have w2 : Wrote (lst + 8).toNat 8 c1 c2 := by rw [e2]; exact wrote64 c1 (by omega)
  have w3 : Wrote (lst + 16).toNat 8 c2 c3 := by rw [e3]; exact wrote64 c2 (by omega)
  have w4 : Wrote (lst + 24).toNat 8 c3 c4 := by rw [e4']; exact wrote64 c3 (by omega)
  have payer4 : c4.readU64 (lst + 0) = p := by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), e1]
    exact SvmState.readU64_writeU64_same _ _ _
  have new4 : c4.readU64 (lst + 8) = x := by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), e2]
    exact SvmState.readU64_writeU64_same _ _ _
  have w14 : Wrote lst.toNat 40 s6 c4 :=
    (((w1.wide (by omega) (by omega)).also (w2.wide (by omega) (by omega))).also (w3.wide (by omega) (by omega))).also
      (w4.wide (by omega) (by omega))
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  have called : c4.cpiHandler = s.cpiHandler := by rw [e4', e3, e2, e1]; exact q6
  obtain ⟨bump, c11, h, kept⟩ := createAt_ok h (called ▸ creates) (by rw [w14.sp]; omega) (by omega) (by omega) (by decide)
    (by decide) payer4 new4
    (by rw [w14.sp]; omega) (by unfold Acct at payer ⊢; rw [w14.sp]; exact ⟨by have := payer.1; omega, payer.2⟩)
    (by unfold Acct at target ⊢; rw [w14.sp]; exact ⟨by have := target.1; omega, target.2⟩) (by decide)
  have size : 88 + mintRefSize.toNat = 312 := rfl
  rw [w14.sp, size] at kept
  have xlow := target.1
  have xtop := target.2
  have x88 : (x + 88).toNat = x.toNat + 88 := at' x 88 (by have : (88 : UInt64).toNat = 88 := rfl; omega)
  have rEq : AccountView.dataPtr x = x + 88 := rfl
  rw [rEq] at h
  have e0 : x + 88 + 0 = x + 88 := UInt64.add_zero _
  have r8 : (x + 88 + Ref.bump).toNat = (x + 88).toNat + 8 := at' (x + 88) Ref.bump (by have : Ref.bump.toNat = 8 := rfl; omega)
  have r16 : (x + 88 + Ref.mint).toNat = (x + 88).toNat + 16 :=
    at' (x + 88) Ref.mint (by have : Ref.mint.toNat = 16 := rfl; omega)
  obtain ⟨_, c12, st12, h⟩ := bind_ok.mp h
  have w12 : Wrote (x + 88).toNat 8 c11 c12 := by
    rw [store64_ok.mp st12, e0]; exact wrote64 c11 (by omega)
  have magic12 : c12.readU64 (x + 88) = mintRefMagic := by
    rw [store64_ok.mp st12, e0]; exact SvmState.readU64_writeU64_same _ _ _
  obtain ⟨_, c13, st13, h⟩ := bind_ok.mp h
  have w13 : Wrote (x + 88 + Ref.bump).toNat 1 c12 c13 := by
    rw [store8_ok.mp st13]; exact wrote8 c12
  obtain ⟨w15, -⟩ := pubkeyCopy_wrote h (by omega)
  refine ⟨fun y l op ox => ?_, ?_, by decide⟩
  · have ol : Outside y lst 40 := Or.inr (by omega)
    have os : Outside y seeds 176 := Or.inr (by omega)
    unfold Outside at ox
    rw [w15.mem y (by omega), w13.mem y (by omega), w12.mem y (by omega), kept y (by omega) ol os op ox,
      w14.mem y (by omega), keep6 y l]
  · rw [w15.r64 (p := x + 88) (by omega) (by omega),
      read64_same (p := x + 88) (by omega) fun z _ z2 => w13.mem z (by omega)]
    exact magic12

/-- `bindPrice` writes inside the new price account only and leaves its discriminator in front. -/
theorem bind_price_ok {d reference program : UInt64} {unit bump : UInt8} {u : Unit} {s t : SvmState}
    (h : bindPrice d reference program unit bump s = .ok u t) (w : d.toNat + 304 < 2 ^ 64) :
    t.readU64 d = priceDiscriminator ∧ Wrote d.toNat 304 s t := by
  unfold bindPrice at h
  have e0 : d + 0 = d := UInt64.add_zero _
  have in' (o : UInt64) (l : o.toNat ≤ 288) : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  have o1 : (d + Price.authority).toNat = d.toNat + 8 := in' _ (by decide)
  have o2 : (d + Price.verification).toNat = d.toNat + 40 := in' _ (by decide)
  have o3 : (d + Price.feedId).toNat = d.toNat + 41 := in' _ (by decide)
  have o4 : (d + Price.exponent).toNat = d.toNat + 89 := in' _ (by decide)
  have o5 : (d + Price.mintRef).toNat = d.toNat + 136 := in' _ (by decide)
  have o6 : (d + Price.unit).toNat = d.toNat + 232 := in' _ (by decide)
  have o7 : (d + Price.bump).toNat = d.toNat + 233 := in' _ (by decide)
  have o8 : (d + Price.layoutVersion).toNat = d.toNat + 288 := in' _ (by decide)
  obtain ⟨_, d1, st1, h⟩ := bind_ok.mp h
  have w21 : Wrote d.toNat 8 s d1 := by
    rw [store64_ok.mp st1, e0]; exact wrote64 s (by omega)
  have magic1 : d1.readU64 d = priceDiscriminator := by
    rw [store64_ok.mp st1, e0]; exact SvmState.readU64_writeU64_same _ _ _
  -- every later write is inside the account and behind the discriminator
  have blk : Wrote (d.toNat + 8) 296 d1 d1 := Wrote.none _ _ _
  obtain ⟨_, d2, st2, h⟩ := bind_ok.mp h
  have b2 := blk.also ((pubkeyCopy_wrote st2 (by omega)).1.wide (by omega) (by omega))
  obtain ⟨_, d3, st3, h⟩ := bind_ok.mp h
  have b3 : Wrote (d.toNat + 8) 296 d1 d3 := by
    rw [store8_ok.mp st3]; exact b2.also ((wrote8 d2).wide (by omega) (by omega))
  obtain ⟨_, d4, st4, h⟩ := bind_ok.mp h
  have b4 := b3.also ((pubkeyCopy_wrote st4 (by omega)).1.wide (by omega) (by omega))
  obtain ⟨_, d5, st5, h⟩ := bind_ok.mp h
  have b5 : Wrote (d.toNat + 8) 296 d1 d5 := by
    rw [store32_ok.mp st5]; exact b4.also ((wrote32 d4 (by omega)).wide (by omega) (by omega))
  obtain ⟨_, d6, st6, h⟩ := bind_ok.mp h
  have b6 := b5.also ((pubkeyCopy_wrote st6 (by omega)).1.wide (by omega) (by omega))
  obtain ⟨_, d7, st7, h⟩ := bind_ok.mp h
  have b7 : Wrote (d.toNat + 8) 296 d1 d7 := by
    rw [store8_ok.mp st7]; exact b6.also ((wrote8 d6).wide (by omega) (by omega))
  obtain ⟨_, d8, st8, h⟩ := bind_ok.mp h
  have b8 : Wrote (d.toNat + 8) 296 d1 d8 := by
    rw [store8_ok.mp st8]; exact b7.also ((wrote8 d7).wide (by omega) (by omega))
  have b9 : Wrote (d.toNat + 8) 296 d1 t := by
    rw [store16_ok.mp h]
    have w16 := more16 (p := d + Price.layoutVersion) (o := 0) (n := 2) (s := d8) (u := d8) (v := priceLayoutVersion)
      (Wrote.none _ _ _) (by decide) (by omega)
    rw [UInt64.add_zero] at w16
    exact b8.also (w16.wide (by omega) (by omega))
  exact ⟨(b9.r64 (p := d) (by omega) (by omega)).trans magic1,
    (w21.wide (by omega) (by omega)).also (b9.wide (by omega) (by omega))⟩

/-- `InitPrice` (opcode 4): the new account is a price account, not a record. -/
theorem init_price_writes {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : initPrice arr data program s = .ok u t) (creates : CreateKeeps s.cpiHandler) (room : 1024 ≤ s.stackSp.toNat)
    (payer : Acct s (s.readU64 (arr + 8 * 0))) (target : Acct s (s.readU64 (arr + 8 * 1))) :
    (∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → Outside y (s.readU64 (arr + 8 * 0)) 88 →
        Outside y (s.readU64 (arr + 8 * 1)) (88 + 304) → t.mem y = s.mem y) ∧
      t.readU64 (s.readU64 (arr + 8 * 1) + 88) = priceDiscriminator ∧ priceDiscriminator ≠ recordMagic := by
  have lim := s.stackSp.toNat_lt
  have under : s.stackSp.toNat < 2 ^ 62 := by have := payer.1; have := payer.2; omega
  generalize hx : s.readU64 (arr + 8 * 1) = x at target ⊢
  generalize hp : s.readU64 (arr + 8 * 0) = p at payer ⊢
  unfold initPrice at h
  obtain ⟨v0, s0, a0, h⟩ := bind_ok.mp h
  unfold acc at a0
  obtain ⟨e0, es⟩ := load64_ok.mp a0
  rw [es, e0, hp] at h; clear a0 es e0
  obtain ⟨v1, s0, a1, h⟩ := bind_ok.mp h
  unfold acc at a1
  obtain ⟨e1, es⟩ := load64_ok.mp a1
  rw [es, e1, hx] at h; clear a1 es e1
  obtain ⟨reference, s0, a2, h⟩ := bind_ok.mp h
  have es := reads a2; rw [es] at h; clear a2 es
  obtain ⟨system, s0, a3, h⟩ := bind_ok.mp h
  have es := reads a3; rw [es] at h; clear a3 es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨unit, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨q, s1, rf, h⟩ := bind_ok.mp h
  obtain ⟨-, -, f1⟩ := mintRefOf_ok rf (by omega)
  have rf0 : s1.cpiHandler = s.cpiHandler := handler_ok rf
  clear rf
  have r1 := f1.room
  have l1 := f1.low
  have m1 (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) : s1.mem y = s.mem y := f1.mem y l (Or.inr (by omega))
  obtain ⟨seeds, s4, al4, h⟩ := bind_ok.mp h
  have n176 : seedBlock.toNat = 176 := rfl
  obtain ⟨e4, sp4, f4⟩ := alloc_frame al4 (by decide) (by omega)
  rw [n176] at e4 f4
  obtain ⟨lst, s5, al5, h⟩ := bind_ok.mp h
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have sp4n : s4.stackSp.toNat = seeds.toNat := by rw [sp4]
  obtain ⟨e5, sp5, f5⟩ := alloc_frame al5 (by decide) (by omega)
  rw [n40] at e5 f5
  have sp5n : s5.stackSp.toNat = lst.toNat := by rw [sp5]
  have f25 := f4.trans f5
  have q5 : s5.cpiHandler = s.cpiHandler :=
    (handler_ok al5).trans ((handler_ok al4).trans rf0)
  clear al4 al5 sp4 sp5
  have seedsBig : seeds.toNat + 176 < 2 ^ 64 := by omega
  unfold seedTag part findSeeds at h
  simp only [bind_next, UInt64.reduceMul, UInt64.reduceAdd] at h
  have blk : Wrote seeds.toNat 176 s5 s5 := Wrote.none _ _ _
  have same : s5.cpiHandler = s5.cpiHandler := rfl
  repeat
    obtain ⟨_, next, one, h⟩ := bind_ok.mp h
    have kept : next.cpiHandler = s5.cpiHandler := (handler_ok one).trans same
    have grown : Wrote seeds.toNat 176 s5 next := by
      first
        | (rw [store32_ok] at one; rw [one]; exact more32 blk (by decide) seedsBig)
        | (rw [store64_ok] at one; rw [one]; simp only [UInt64.add_assoc, UInt64.reduceAdd]; exact more64 blk (by decide) seedsBig)
    clear one blk same
    have blk := grown
    have same := kept
    clear grown kept
  obtain ⟨rc, s6, found, h⟩ := bind_ok.mp h
  have w6 := find_wrote (m := 176) found ⟨by decide, by decide⟩ seedsBig
  have blk6 := blk.also w6
  have q6 : s6.cpiHandler = s.cpiHandler := (handler_ok found).trans (same.trans q5)
  clear found w6 blk
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at h; clear c es
  have sp6n : s6.stackSp.toNat = lst.toNat := by rw [blk6.sp, sp5n]
  have keep6 (y : UInt64) (l : s.stackSp.toNat ≤ y.toNat) : s6.mem y = s.mem y := by
    rw [blk6.mem y (Or.inr (by omega)), f25.mem y (by omega) (Or.inr (by omega))]; exact m1 y l
  have at' (b o : UInt64) (l : b.toNat + o.toNat < 2 ^ 64) : (b + o).toNat = b.toNat + o.toNat := plus l
  have l0 := at' lst 0 (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  have l8 := at' lst 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have l16 := at' lst 16 (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have l24 := at' lst 24 (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c16 : (16 : UInt64).toNat = 16 := rfl
  have c24 : (24 : UInt64).toNat = 24 := rfl
  obtain ⟨_, c1, st, h⟩ := bind_ok.mp h
  have e1 := store64_ok.mp st
  obtain ⟨_, c2, st2, h⟩ := bind_ok.mp h
  have e2 := store64_ok.mp st2
  obtain ⟨_, c3, st3, h⟩ := bind_ok.mp h
  have e3 := store64_ok.mp st3
  obtain ⟨_, c4, st4, h⟩ := bind_ok.mp h
  have e4' := store64_ok.mp st4
  have w1 : Wrote (lst + 0).toNat 8 s6 c1 := by rw [e1]; exact wrote64 s6 (by omega)
  have w2 : Wrote (lst + 8).toNat 8 c1 c2 := by rw [e2]; exact wrote64 c1 (by omega)
  have w3 : Wrote (lst + 16).toNat 8 c2 c3 := by rw [e3]; exact wrote64 c2 (by omega)
  have w4 : Wrote (lst + 24).toNat 8 c3 c4 := by rw [e4']; exact wrote64 c3 (by omega)
  have payer4 : c4.readU64 (lst + 0) = p := by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), e1]
    exact SvmState.readU64_writeU64_same _ _ _
  have new4 : c4.readU64 (lst + 8) = x := by
    rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), e2]
    exact SvmState.readU64_writeU64_same _ _ _
  have w14 : Wrote lst.toNat 40 s6 c4 :=
    (((w1.wide (by omega) (by omega)).also (w2.wide (by omega) (by omega))).also (w3.wide (by omega) (by omega))).also
      (w4.wide (by omega) (by omega))
  obtain ⟨_, s0, c, h⟩ := bind_ok.mp h
  have es := reads c; rw [es] at h; clear c es
  have called : c4.cpiHandler = s.cpiHandler := by rw [e4', e3, e2, e1]; exact q6
  obtain ⟨bump, c11, h, kept⟩ := createAt_ok h (called ▸ creates) (by rw [w14.sp]; omega) (by omega) (by omega) (by decide)
    (by decide) payer4 new4
    (by rw [w14.sp]; omega) (by unfold Acct at payer ⊢; rw [w14.sp]; exact ⟨by have := payer.1; omega, payer.2⟩)
    (by unfold Acct at target ⊢; rw [w14.sp]; exact ⟨by have := target.1; omega, target.2⟩) (by decide)
  have size : 88 + priceSize.toNat = 392 := rfl
  rw [w14.sp, size] at kept
  have xlow := target.1
  have xtop := target.2
  have x88 : (x + 88).toNat = x.toNat + 88 := at' x 88 (by have : (88 : UInt64).toNat = 88 := rfl; omega)
  have rEq : AccountView.dataPtr x = x + 88 := rfl
  rw [rEq] at h
  obtain ⟨magic, w9⟩ := bind_price_ok h (by omega)
  refine ⟨fun y l op ox => ?_, magic, by decide⟩
  have ol : Outside y lst 40 := Or.inr (by omega)
  have os : Outside y seeds 176 := Or.inr (by omega)
  unfold Outside at ox
  rw [w9.mem y (by omega), kept y (by omega) ol os op ox, w14.mem y (by omega), keep6 y l]

/-! ### The assumed runtime rule can be met

Called programs that propose no change satisfy `CreateKeeps`, so the theorems above that assume it are not
vacuous: everything else `create` writes lies in buffers below the caller's stack pointer. -/

instance (a b : UInt64) : Silent (pubkeyCopy a b) := by silent [pubkeyCopy]
instance (a : UInt64) : Reads (AccountView.lamports a) := by only_reads [AccountView.lamports]

/-- `t` has the bytes of `s` from `top` on. -/
def Over (top : Nat) (s t : SvmState) : Prop := ∀ x : UInt64, top ≤ x.toNat → t.mem x = s.mem x

theorem Over.trans {top : Nat} {s t u : SvmState} (a : Over top s t) (b : Over top t u) : Over top s u :=
  fun x l => (b x l).trans (a x l)

theorem Over.of {a n top : Nat} {s t : SvmState} (w : Wrote a n s t) (l : a + n ≤ top) : Over top s t :=
  fun x k => w.mem x (Or.inr (by omega))

/-- A call to programs that propose no change changes no byte. -/
theorem idle_call {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t)
    (idle : s.cpiHandler = fun m _ => (0, m)) (top : Nat) : Over top s t ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler :=
  ⟨fun _ _ => call_same h (by rw [idle]), (sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ h).1, call_handler h⟩

/-- What one helper of `create` leaves: the bytes from `top` on, the handler, and a stack pointer at most
    `used` lower. -/
structure Quietly (top used : Nat) (s t : SvmState) : Prop where
  mem : Over top s t
  handler : t.cpiHandler = s.cpiHandler
  low : s.stackSp.toNat ≤ t.stackSp.toNat + used
  high : t.stackSp.toNat ≤ s.stackSp.toNat

theorem transfer_quiet {system payer target amount : UInt64} {u : Unit} {s t : SvmState} {top : Nat}
    (h : systemTransfer system payer target amount s = .ok u t) (idle : s.cpiHandler = fun m _ => (0, m))
    (room : 200 ≤ s.stackSp.toNat) (under : s.stackSp.toNat ≤ top) : Quietly top 200 s t := by
  have lim := s.stackSp.toNat_lt
  unfold systemTransfer at h
  obtain ⟨buf, s1, al, h⟩ := bind_ok.mp h
  have n : (200 : UInt64).toNat = 200 := rfl
  obtain ⟨e, sp1, f1⟩ := alloc_frame al (by decide) (by omega)
  rw [n] at e
  have q1 : s1.cpiHandler = s.cpiHandler := handler_ok al
  have at' (o : UInt64) (l : o.toNat ≤ 200) : (buf + o).toNat = buf.toNat + o.toNat := plus (by omega)
  have c40 : (40 : UInt64).toNat = 40 := rfl
  have c72 : (72 : UInt64).toNat = 72 := rfl
  have c184 : (184 : UInt64).toNat = 184 := rfl
  have o40 := at' 40 (by omega)
  have o72 := at' 72 (by omega)
  have o184 := at' 184 (by omega)
  have m16 : (buf + 40 + 16).toNat = buf.toNat + 56 := by
    have : (16 : UInt64).toNat = 16 := rfl
    rw [plus (by omega), o40]; omega
  have i56 : (buf + 72 + 56).toNat = buf.toNat + 128 := by
    have : (56 : UInt64).toNat = 56 := rfl
    rw [plus (by omega), o72]; omega
  have d0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by rw [UInt64.add_zero, o184, c184]
  have d4 : (buf + 184 + 4).toNat = buf.toNat + 188 := by
    have : (4 : UInt64).toNat = 4 := rfl
    rw [plus (by omega), o184]; omega
  obtain ⟨_, s2, st1, h⟩ := bind_ok.mp h
  have w2 : Over top s1 s2 := by
    rw [store32_ok.mp st1]; exact Over.of (wrote32 s1 (by omega)) (by omega)
  have q2 : s2.cpiHandler = s1.cpiHandler := handler_ok st1
  have p2 : s2.stackSp = s1.stackSp := by rw [store32_ok.mp st1]; exact (wrote32 s1 (by omega)).sp
  obtain ⟨_, s3, st2, h⟩ := bind_ok.mp h
  have w3 : Over top s2 s3 := by
    rw [store64_ok.mp st2]; exact Over.of (wrote64 s2 (by omega)) (by omega)
  have q3 : s3.cpiHandler = s2.cpiHandler := handler_ok st2
  have p3 : s3.stackSp = s2.stackSp := by rw [store64_ok.mp st2]; exact (wrote64 s2 (by omega)).sp
  obtain ⟨_, s4, m1, h⟩ := bind_ok.mp h
  have w4 := (entry_ok m1 (by omega)).2
  obtain ⟨_, s5, m2, h⟩ := bind_ok.mp h
  have w5 := (entry_ok m2 (by omega)).2
  obtain ⟨_, s6, i1, h⟩ := bind_ok.mp h
  have w6 := (info_ok i1 (by omega)).2
  obtain ⟨_, s7, i2, h⟩ := bind_ok.mp h
  have w7 := (info_ok i2 (by omega)).2
  obtain ⟨_, s8, ins, h⟩ := bind_ok.mp h
  have w8 := (head_ok ins (by omega)).2
  have q8 : s8.cpiHandler = s.cpiHandler :=
    (handler_ok ins).trans ((handler_ok i2).trans ((handler_ok i1).trans ((handler_ok m2).trans
      ((handler_ok m1).trans (q3.trans (q2.trans q1))))))
  obtain ⟨rc, s9, call, h⟩ := bind_ok.mp h
  obtain ⟨w9, p9, q9⟩ := idle_call call (q8.trans idle) top
  obtain ⟨_, es⟩ := require_ok.mp h
  have p8 : s8.stackSp = buf := by
    rw [w8.sp, w7.sp, w6.sp, w5.sp, w4.sp, p3, p2, sp1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [es]
    have w1 : Over top s s1 := fun x l => f1.mem x (by omega) (Or.inr (by omega))
    exact w1.trans <| w2.trans <| w3.trans <|
      (Over.of w4 (by omega)).trans <| (Over.of w5 (by omega)).trans <| (Over.of w6 (by omega)).trans <|
      (Over.of w7 (by omega)).trans <| (Over.of w8 (by omega)).trans w9
  · rw [es]; exact q9.trans q8
  · rw [es, p9, p8]; omega
  · rw [es, p9, p8]; omega

theorem allocate_quiet {system target size seeds : UInt64} {u : Unit} {s t : SvmState} {top : Nat}
    (h : allocateSigned system target size seeds s = .ok u t) (idle : s.cpiHandler = fun m _ => (0, m))
    (room : 128 ≤ s.stackSp.toNat) (under : s.stackSp.toNat ≤ top) : Quietly top 128 s t := by
  have lim := s.stackSp.toNat_lt
  unfold allocateSigned at h
  obtain ⟨buf, s1, al, h⟩ := bind_ok.mp h
  have n : (128 : UInt64).toNat = 128 := rfl
  obtain ⟨e, sp1, f1⟩ := alloc_frame al (by decide) (by omega)
  rw [n] at e
  have q1 : s1.cpiHandler = s.cpiHandler := handler_ok al
  have at' (o : UInt64) (l : o.toNat ≤ 128) : (buf + o).toNat = buf.toNat + o.toNat := plus (by omega)
  have o40 : (buf + 40).toNat = buf.toNat + 40 := at' 40 (by decide)
  have o56 : (buf + 56).toNat = buf.toNat + 56 := at' 56 (by decide)
  have o112 : (buf + 112).toNat = buf.toNat + 112 := at' 112 (by decide)
  have o116 : (buf + 116).toNat = buf.toNat + 116 := at' 116 (by decide)
  obtain ⟨_, s2, m1, h⟩ := bind_ok.mp h
  have w2 := (entry_ok m1 (by omega)).2
  obtain ⟨_, s3, i1, h⟩ := bind_ok.mp h
  have w3 := (info_ok i1 (by omega)).2
  obtain ⟨_, s4, st1, h⟩ := bind_ok.mp h
  have w4 : Over top s3 s4 := by
    rw [store32_ok.mp st1]; exact Over.of (wrote32 s3 (by omega)) (by omega)
  have p4 : s4.stackSp = s3.stackSp := by
    rw [store32_ok.mp st1]; exact (wrote32 s3 (by omega)).sp
  obtain ⟨_, s5, st2, h⟩ := bind_ok.mp h
  have w5 : Over top s4 s5 := by
    rw [store64_ok.mp st2]; exact Over.of (wrote64 s4 (by omega)) (by omega)
  have p5 : s5.stackSp = s4.stackSp := by
    rw [store64_ok.mp st2]; exact (wrote64 s4 (by omega)).sp
  obtain ⟨_, s6, ins, h⟩ := bind_ok.mp h
  have w6 := (head_ok ins (by omega)).2
  have q6 : s6.cpiHandler = s.cpiHandler :=
    (handler_ok ins).trans ((handler_ok st2).trans ((handler_ok st1).trans ((handler_ok i1).trans ((handler_ok m1).trans q1))))
  obtain ⟨rc, s7, call, h⟩ := bind_ok.mp h
  obtain ⟨w7, p7, q7⟩ := idle_call call (q6.trans idle) top
  obtain ⟨_, es⟩ := require_ok.mp h
  have p6 : s6.stackSp = buf := by rw [w6.sp, p5, p4, w3.sp, w2.sp, sp1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [es]
    have w1 : Over top s s1 := fun x l => f1.mem x (by omega) (Or.inr (by omega))
    exact w1.trans <| (Over.of w2 (by omega)).trans <|
      (Over.of w3 (by omega)).trans <| w4.trans <| w5.trans <| (Over.of w6 (by omega)).trans w7
  · rw [es]; exact q7.trans q6
  · rw [es, p7, p6]; omega
  · rw [es, p7, p6]; omega

theorem assign_quiet {system target owner seeds : UInt64} {u : Unit} {s t : SvmState} {top : Nat}
    (h : assignSigned system target owner seeds s = .ok u t) (idle : s.cpiHandler = fun m _ => (0, m))
    (room : 152 ≤ s.stackSp.toNat) (under : s.stackSp.toNat ≤ top) : Quietly top 152 s t := by
  have lim := s.stackSp.toNat_lt
  unfold assignSigned at h
  obtain ⟨buf, s1, al, h⟩ := bind_ok.mp h
  have n : (152 : UInt64).toNat = 152 := rfl
  obtain ⟨e, sp1, f1⟩ := alloc_frame al (by decide) (by omega)
  rw [n] at e
  have q1 : s1.cpiHandler = s.cpiHandler := handler_ok al
  have at' (o : UInt64) (l : o.toNat ≤ 152) : (buf + o).toNat = buf.toNat + o.toNat := plus (by omega)
  have o40 : (buf + 40).toNat = buf.toNat + 40 := at' 40 (by decide)
  have o56 : (buf + 56).toNat = buf.toNat + 56 := at' 56 (by decide)
  have o112 : (buf + 112).toNat = buf.toNat + 112 := at' 112 (by decide)
  have o116 : (buf + 116).toNat = buf.toNat + 116 := at' 116 (by decide)
  obtain ⟨_, s2, m1, h⟩ := bind_ok.mp h
  have w2 := (entry_ok m1 (by omega)).2
  obtain ⟨_, s3, i1, h⟩ := bind_ok.mp h
  have w3 := (info_ok i1 (by omega)).2
  obtain ⟨_, s4, st1, h⟩ := bind_ok.mp h
  have w4 : Over top s3 s4 := by
    rw [store32_ok.mp st1]; exact Over.of (wrote32 s3 (by omega)) (by omega)
  have p4 : s4.stackSp = s3.stackSp := by
    rw [store32_ok.mp st1]; exact (wrote32 s3 (by omega)).sp
  obtain ⟨_, s5, st2, h⟩ := bind_ok.mp h
  have w5' := (pubkeyCopy_wrote st2 (by omega)).1
  obtain ⟨_, s6, ins, h⟩ := bind_ok.mp h
  have w6 := (head_ok ins (by omega)).2
  have q6 : s6.cpiHandler = s.cpiHandler :=
    (handler_ok ins).trans ((handler_ok st2).trans ((handler_ok st1).trans ((handler_ok i1).trans ((handler_ok m1).trans q1))))
  obtain ⟨rc, s7, call, h⟩ := bind_ok.mp h
  obtain ⟨w7, p7, q7⟩ := idle_call call (q6.trans idle) top
  obtain ⟨_, es⟩ := require_ok.mp h
  have p6 : s6.stackSp = buf := by rw [w6.sp, w5'.sp, p4, w3.sp, w2.sp, sp1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [es]
    have w1 : Over top s s1 := fun x l => f1.mem x (by omega) (Or.inr (by omega))
    exact w1.trans <| (Over.of w2 (by omega)).trans <|
      (Over.of w3 (by omega)).trans <| w4.trans <| (Over.of w5' (by omega)).trans <| (Over.of w6 (by omega)).trans w7
  · rw [es]; exact q7.trans q6
  · rw [es, p7, p6]; omega
  · rw [es, p7, p6]; omega

/-- **The assumption is not empty.** It holds for called programs that propose no change. -/
theorem create_keeps_idle : CreateKeeps (fun m _ => (0, m)) := by
  intro list fund size s t u idle room _ _ _ _ h x lx _ _
  unfold create at h
  obtain ⟨target, s0, a, h⟩ := bind_ok.mp h
  have es := reads a; rw [es] at h; clear a es
  obtain ⟨system, s0, a, h⟩ := bind_ok.mp h
  have es := reads a; rw [es] at h; clear a es
  obtain ⟨seeds, s0, a, h⟩ := bind_ok.mp h
  have es := reads a; rw [es] at h; clear a es
  obtain ⟨payer, s0, a, h⟩ := bind_ok.mp h
  have es := reads a; rw [es] at h; clear a es
  obtain ⟨_, s1, fa, h⟩ := bind_ok.mp h
  have q1 : Quietly s.stackSp.toNat 200 s s1 := by
    unfold fundAddress at fa
    obtain ⟨held, s0, a, fa⟩ := bind_ok.mp fa
    have es := reads a; rw [es] at fa; clear a es
    obtain ⟨_, s0, c, fa⟩ := bind_ok.mp fa
    obtain ⟨_, es⟩ := require_ok.mp c; rw [es] at fa; clear c es
    split at fa
    · exact transfer_quiet fa idle (by omega) (Nat.le_refl _)
    · obtain ⟨-, es⟩ := pure_ok.mp fa
      rw [es]; exact ⟨fun _ _ => rfl, rfl, by omega, Nat.le_refl _⟩
  obtain ⟨_, s2, al, h⟩ := bind_ok.mp h
  have l1 := q1.low
  have h1 := q1.high
  have q2 := allocate_quiet (top := s.stackSp.toNat) al (q1.handler.trans idle) (by omega) h1
  obtain ⟨owner, s0, a, h⟩ := bind_ok.mp h
  have es := reads a; rw [es] at h; clear a es
  have l2 := q2.low
  have h2 := q2.high
  have q3 := assign_quiet (top := s.stackSp.toNat) h (q2.handler.trans (q1.handler.trans idle)) (by omega) (by omega)
  exact (q1.mem.trans (q2.mem.trans q3.mem)) x lx

/-! ### A creation the assumption speaks about

`CreateKeeps` is asked only of runs of `create` that succeed on the inputs named in it. One such run exists: a
payer with 1,000 lamports creates an account of 8 bytes funded with 10, by the three calls of the system program. -/

/-- The list of accounts at 0x3000, a payer and a new account that both sign and are writable, and called
    programs that propose no change. -/
def creationStart : SvmState :=
  ({ mem := fun _ => 0, stackSp := 0x2000, cpiHandler := fun m _ => (0, m) } : SvmState)
    |>.writeU64 0x3000 0x400000000 |>.writeU64 0x3008 0x400001000 |>.writeU64 0x3010 0x400002000 |>.writeU64 0x3018 0x400003000
    |>.writeU64 0x3020 0x3100 |>.writeU64 0x3100 0x3200 |>.writeU64 0x3108 0
    |>.writeU8 0x400000001 1 |>.writeU8 0x400000002 1 |>.writeU8 0x400000008 1 |>.writeU64 0x400000048 1000
    |>.writeU8 0x400001001 1 |>.writeU8 0x400001002 1 |>.writeU8 0x400001008 2

/-- The run succeeds and makes three calls. -/
def creationRuns : Bool :=
  match create 0x3000 10 8 creationStart with
  | .ok _ t => t.cpiTrace.length == 3
  | .err _ _ => false

theorem creation_succeeds :
    creationStart.cpiHandler = (fun m _ => (0, m)) ∧ 512 ≤ creationStart.stackSp.toNat ∧ Acct creationStart 0x3000 ∧
      Acct creationStart (creationStart.readU64 (0x3000 + 0)) ∧ Acct creationStart (creationStart.readU64 (0x3000 + 8)) ∧
      ∃ t, create 0x3000 10 8 creationStart = .ok () t := by
  have runs : creationRuns = true := by decide +kernel
  have payer : creationStart.readU64 (0x3000 + 0) = 0x400000000 := by decide +kernel
  have new : creationStart.readU64 (0x3000 + 8) = 0x400001000 := by decide +kernel
  refine ⟨rfl, by decide +kernel, ⟨by decide +kernel, by decide⟩, ?_, ?_, ?_⟩
  · rw [payer]; exact ⟨by decide +kernel, by decide⟩
  · rw [new]; exact ⟨by decide +kernel, by decide⟩
  · unfold creationRuns at runs
    split at runs
    · next t made => exact ⟨t, made⟩
    · cases runs

end PerpUpG0003.FeedHandlers
