/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A payment out of an escrow of a curve is accepted. `transferByCurve` lays out the call and the seeds of the curve's address, the
  runtime finds the curve's signature, and the Token program takes the transfer (`TokenTakes`).
-/
import PerpUpG0004.TransferAccepts
import PerpUpG0004.CurvePlace

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurvePays

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.MarketUse PerpUpG0004.TokenTakes PerpUpG0004.TransferAccepts
open PerpUpG0004.AddressSearch (key_bytes)
open PerpUpG0004.CurvePlace (offerAt)
open PerpUpG0004.Curve (curveTag curveSigner transferByCurve)

/-- **The curve lies at its own address:** its key is the address that this program derives from the offer, the epoch and the bump in
    its record. -/
def OwnCurve (s : SvmState) (curve : UInt64) : Prop :=
  let d := pdaDerive (seeds curveTag (offerAt s curve) (s.readBytes (curve + 88 + Curve.Crv.epoch) 2) ++
    [s.readU8 (curve + 88 + Curve.Crv.bump)]) s.callerProgramId
  d = pubkeyToBytes (readPubkey s (curve + 8)) ∧ Ed25519.isOffCurveBytes d = true

/-- The block as `curveSigner` lays it: the tag, the first three seeds, the bump as last seed, the list of the one signer. -/
def three (w : SvmState) (a : UInt64) (tag : UInt32) (key num : UInt64) : SvmState :=
  ((((((w.writeU32 a tag).writeU64 (a + 16) a).writeU64 (a + 24) 4).writeU64 (a + 32) key).writeU64 (a + 40) 32).writeU64 (a + 48)
    num).writeU64 (a + 56) 2
def block (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (key num : UInt64) : SvmState :=
  ((((((three w a tag key num).writeU8 (a + 4) bump).writeU64 (a + 64) (a + 4)).writeU64 (a + 72) 1).writeU64 (a + 112)
    (a + 16))).writeU64 (a + 120) 4

theorem three_wrote (w : SvmState) (a : UInt64) (tag : UInt32) (key num : UInt64) (fit : a.toNat + 184 < 2 ^ 64) :
    Wrote a.toNat 128 w (three w a tag key num) := by
  have fit : a.toNat + 128 < 2 ^ 64 := by omega
  exact ((((((wrote32 w (p := a) (v := tag) (by omega)).wide (by omega) (by omega)).also (in64 (o := 16) (by decide) fit)).also
    (in64 (o := 24) (by decide) fit)).also (in64 (o := 32) (by decide) fit)).also (in64 (o := 40) (by decide) fit)).also
    (in64 (o := 48) (by decide) fit) |>.also (in64 (o := 56) (by decide) fit)

theorem block_wrote (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (key num : UInt64) (fit : a.toNat + 184 < 2 ^ 64) :
    Wrote a.toNat 128 w (block w a tag bump key num) := by
  have first := three_wrote w a tag key num fit
  have fit : a.toNat + 128 < 2 ^ 64 := by omega
  exact ((((first.also (in8 (o := 4) (by decide) fit)).also (in64 (o := 64) (by decide) fit)).also (in64 (o := 72) (by decide) fit)).also
    (in64 (o := 112) (by decide) fit)).also (in64 (o := 120) (by decide) fit)

theorem signer_goes (w : SvmState) (a c : UInt64) (far : (three w a curveTag (c + Curve.Crv.offer) (c + Curve.Crv.epoch)).readU8
    (c + Curve.Crv.bump) = w.readU8 (c + Curve.Crv.bump)) :
    curveSigner a c w = .ok (a + 112) (block w a curveTag (w.readU8 (c + Curve.Crv.bump)) (c + Curve.Crv.offer) (c + Curve.Crv.epoch)) := by
  rw [← far]
  asks [curveSigner, Curve.seedKey, Curve.part, Curve.signerFor]
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero]
  simp [three, block]

/-- **The runtime finds the signature** of the address whose seeds the block names. -/
theorem signs {w : SvmState} {a key num target : UInt64} {tag : UInt32} {bump : UInt8} (fit : a.toNat + 184 < 2 ^ 64) (pos : 0 < a.toNat)
    (nk : a.toNat + 184 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (nn : a.toNat + 184 ≤ num.toNat ∧ num.toNat + 2 ≤ 2 ^ 64)
    (nt : a.toNat + 184 ≤ target.toNat ∧ target.toNat + 32 ≤ 2 ^ 64) (prog : w.callerProgramId.length = 32)
    (own : let d := pdaDerive (seeds tag (readPubkey w key) (w.readBytes num 2) ++ [bump]) w.callerProgramId
      d = pubkeyToBytes (readPubkey w target) ∧ Ed25519.isOffCurveBytes d = true) :
    let u := block w a tag bump key num
    cpiSignedBySeeds u.mem u.callerProgramId target (a + 112) 1 = true := by
  intro u
  have at_ (o : UInt64) (l : o.toNat ≤ 184) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o112 : (a + 112).toNat = a.toNat + 112 := at_ 112 (by decide)
  have o16 : (a + 16).toNat = a.toNat + 16 := at_ 16 (by decide)
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have words : u.readU64 (a + 16) = a ∧ u.readU64 (a + 24) = 4 ∧ u.readU64 (a + 32) = key ∧ u.readU64 (a + 40) = 32 ∧
      u.readU64 (a + 48) = num ∧ u.readU64 (a + 56) = 2 ∧ u.readU64 (a + 64) = a + 4 ∧ u.readU64 (a + 72) = 1 ∧
      u.readU64 (a + 112) = a + 16 ∧ u.readU64 (a + 120) = 4 := by
    dsimp only [u, block, three]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | exact fit) only [past64, past8, SvmState.readU64_writeU64_same]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := words
  have both : Wrote a.toNat 128 w u := block_wrote w a tag bump key num fit
  have high {x v : UInt64} {y : SvmState} (l : 16 ≤ x.toNat) (l' : x.toNat + 8 ≤ 128) :
      Wrote (a.toNat + 16) 112 y (y.writeU64 (a + x) v) := by
    have := at_ x (by omega)
    exact (wrote64 y (p := a + x) (v := v) (by omega)).wide (by omega) (by omega)
  have low : Wrote (a.toNat + 16) 112 (w.writeU32 a tag) (three w a tag key num) :=
    ((((high (x := 16) (by decide) (by decide)).also (high (x := 24) (by decide) (by decide))).also
      (high (x := 32) (by decide) (by decide))).also (high (x := 40) (by decide) (by decide))).also
      (high (x := 48) (by decide) (by decide)) |>.also (high (x := 56) (by decide) (by decide))
  have upper : Wrote (a.toNat + 16) 112 ((three w a tag key num).writeU8 (a + 4) bump) u :=
    ((high (x := 64) (by decide) (by decide)).also (high (x := 72) (by decide) (by decide))).also
      (high (x := 112) (by decide) (by decide)) |>.also (high (x := 120) (by decide) (by decide))
  have t : u.readBytes a 4 = u32ToLeBytes tag := by
    rw [far_bytes upper (by omega) (by omega),
      far_bytes (wrote8 (three w a tag key num) (p := a + 4) (v := bump)) (by omega) (by omega), far_bytes low (by omega) (by omega),
      SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w a tag)
  have b : u.readBytes (a + 4) 1 = [bump] := by
    rw [far_bytes upper (by omega) (by omega)]
    simp [SvmState.readBytes, SvmState.readU8, SvmState.writeU8]
  have k1 := far_bytes both (x := key) (k := 32) nk.2 (.inr (by omega))
  have k2 := far_bytes both (x := num) (k := 2) nn.2 (.inr (by omega))
  have j (x y z : UInt64) (e : x + y = z) : a + x + y = a + z := by rw [UInt64.add_assoc, e]
  have g3 : SeedGroupReady u (a + 64) 1 (u.readBytes (a + 4) 1 ++ []) := by
    have h := SeedGroupReady.cons (part := ⟨a + 4, 1⟩) s6 (by rw [j 64 8 72 rfl]; exact s7) (show (1 : UInt64) ≤ MAX_PDA_SEED_LEN by decide) (fun _ => ne (by omega : 0 < (a + 4).toNat))
      (SeedGroupReady.nil u (a + 64 + 16))
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g2 : SeedGroupReady u (a + 48) 2 (u.readBytes num 2 ++ (u.readBytes (a + 4) 1 ++ [])) := by
    have h := SeedGroupReady.cons (part := ⟨num, 2⟩) s4 (by rw [j 48 8 56 rfl]; exact s5) (show (2 : UInt64) ≤ MAX_PDA_SEED_LEN by decide) (fun _ => ne (by omega : 0 < num.toNat))
      (by rw [j 48 16 64 rfl]; exact g3)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g1 : SeedGroupReady u (a + 32) 3 (u.readBytes key 32 ++ (u.readBytes num 2 ++ (u.readBytes (a + 4) 1 ++ []))) := by
    have h := SeedGroupReady.cons (part := ⟨key, 32⟩) s2 (by rw [j 32 8 40 rfl]; exact s3) (show (32 : UInt64) ≤ MAX_PDA_SEED_LEN by decide) (fun _ => ne (by omega : 0 < key.toNat))
      (by rw [j 32 16 48 rfl]; exact g2)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g0 : SeedGroupReady u (a + 16) 4 (u.readBytes a 4 ++ (u.readBytes key 32 ++ (u.readBytes num 2 ++ (u.readBytes (a + 4) 1 ++ [])))) := by
    have h := SeedGroupReady.cons (part := ⟨a, 4⟩) s0 (by rw [j 16 8 24 rfl]; exact s1) (show (4 : UInt64) ≤ MAX_PDA_SEED_LEN by decide) (fun _ => ne pos)
      (by rw [j 16 16 32 rfl]; exact g1)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  rw [t, b, k1, k2, key_bytes, List.append_nil] at g0
  have all : u32ToLeBytes tag ++ (pubkeyToBytes (readPubkey w key) ++ (w.readBytes num 2 ++ [bump])) =
      seeds tag (readPubkey w key) (w.readBytes num 2) ++ [bump] := by simp only [seeds, List.append_assoc]
  rw [all] at g0
  have who : u.callerProgramId = w.callerProgramId := rfl
  have tk : memReadBytes u.mem target 32 = pubkeyToBytes (readPubkey w target) := by
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes (key_same nt.2 fun x x1 _ => both.mem x (.inr (by omega)))
  exact cpiSignedBySeeds_of_decoded (numSeeds := 4) (seedsArr := a + 16) (ne (by omega)) (by decide) (fun _ => ne (by omega)) (by rw [who]; exact prog) s8
    (by rw [show a + 112 + 8 = a + 120 from j 112 8 120 rfl]; exact s9) g0 (by rw [who, tk]; exact own.1) (by rw [who]; exact own.2)

/-- The curve signs the call that `transferByCurve` lays out. `s9` is the state before the seeds are laid. -/
theorem curve_signs {curve b : UInt64} {s s9 : SvmState} (own : OwnCurve s curve) (a4 : Account curve) (prog : s.callerProgramId.length = 32)
    (e : b.toNat + 528 = s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (up9 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s9.mem x = s.mem x) (who9 : s9.callerProgramId = s.callerProgramId) :
    let u := block s9 (b + 344) curveTag (s9.readU8 (curve + 88 + Curve.Crv.bump)) (curve + 88 + Curve.Crv.offer) (curve + 88 + Curve.Crv.epoch)
    cpiSignedBySeeds u.mem u.callerProgramId (curve + 8) (b + 344 + 112) 1 = true := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have b344 : (b + 344).toNat = b.toNat + 344 := plus (by simp; omega)
  have p1 := a4.1; have p2 := a4.2
  have pd (o : UInt64) (l : o.toNat ≤ 4096) : (curve + 88 + o).toNat = curve.toNat + 88 + o.toNat := by
    have q : (curve + 88).toNat = curve.toNat + 88 := plus (by simp; omega)
    rw [plus (by omega), q]
  have pc : (curve + 88 + Curve.Crv.offer).toNat = curve.toNat + 88 + 576 := pd _ (by decide)
  have pe : (curve + 88 + Curve.Crv.epoch).toNat = curve.toNat + 88 + 12 := pd _ (by decide)
  have pb : (curve + 88 + Curve.Crv.bump).toNat = curve.toNat + 88 + 9 := pd _ (by decide)
  have pk : (curve + 8).toNat = curve.toNat + 8 := plus (by simp; omega)
  exact signs (w := s9) (a := b + 344) (key := curve + 88 + Curve.Crv.offer) (num := curve + 88 + Curve.Crv.epoch) (target := curve + 8)
    (tag := curveTag) (bump := s9.readU8 (curve + 88 + Curve.Crv.bump)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [who9]; exact prog) (by
      have k1 : readPubkey s9 (curve + 88 + Curve.Crv.offer) = offerAt s curve := key_same (by omega) fun x l _ => up9 x (by omega)
      have k2 : readPubkey s9 (curve + 8) = readPubkey s (curve + 8) := key_same (by omega) fun x l _ => up9 x (by omega)
      have k3 : s9.readBytes (curve + 88 + Curve.Crv.epoch) 2 = s.readBytes (curve + 88 + Curve.Crv.epoch) 2 :=
        SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) fun x l _ => up9 x (by omega)
      have k4 : s9.readU8 (curve + 88 + Curve.Crv.bump) = s.readU8 (curve + 88 + Curve.Crv.bump) := up9 _ (by omega)
      dsimp only
      rw [k1, k2, k3, k4, who9]
      exact own)

/-- **A payment out of an escrow of a curve is accepted.** The transfer can be made (`Can`), its four accounts are different accounts of
    the instruction (`Four`, `Reach`), and the curve lies at its own address. Then only new stack and
    the two balances change. -/
theorem curve_pays {token source mint dest curve amount args : UInt64} {s : SvmState} (hm : s.readU64 args = mint)
    (hn : s.readU64 (args + 8) = amount) (can : Can s ⟨token, source, mint, dest, curve, amount⟩)
    (four : Four s ⟨token, source, mint, dest, curve, amount⟩) (reach : Reach s ⟨token, source, mint, dest, curve, amount⟩)
    (own : OwnCurve s curve) (answers : TokenAnswers s.cpiHandler) (room : 528 < s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) :
    ∃ t, transferByCurve token source dest curve args s = .ok () t ∧
      (∀ y, s.stackSp.toNat ≤ y.toNat → Beyond ⟨token, source, mint, dest, curve, amount⟩ y → t.mem y = s.mem y) ∧
      Shifted ⟨token, source, mint, dest, curve, amount⟩ s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have a1 : Account source := four.all _ (by simp [views])
  have a2 : Account mint := four.all _ (by simp [views])
  have a3 : Account dest := four.all _ (by simp [views])
  have a4 : Account curve := four.all _ (by simp [views])
  obtain ⟨b, s0, al⟩ : ∃ b s0, stackAlloc 528 s = .ok b s0 := ⟨_, _, rfl⟩
  have r0 : s0.mem = s.mem ∧ Rest { s with stackSp := b } s0 := by cases al; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n528 : (528 : UInt64).toNat = 528 := rfl
  rw [n528] at e us
  have at_ (o : UInt64) (l : o.toNat ≤ 511) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have b56 : (b + 56).toNat = b.toNat + 56 := at_ 56 (by decide)
  have b72 : (b + 72).toNat = b.toNat + 72 := at_ 72 (by decide)
  have b88 : (b + 88).toNat = b.toNat + 88 := at_ 88 (by decide)
  have b104 : (b + 104).toNat = b.toNat + 104 := at_ 104 (by decide)
  have b160 : (b + 160).toNat = b.toNat + 160 := at_ 160 (by decide)
  have b216 : (b + 216).toNat = b.toNat + 216 := at_ 216 (by decide)
  have b272 : (b + 272).toNat = b.toNat + 272 := at_ 272 (by decide)
  have b328 : (b + 328).toNat = b.toNat + 328 := at_ 328 (by decide)
  have b344 : (b + 344).toNat = b.toNat + 344 := at_ 344 (by decide)
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  obtain ⟨s1, m1⟩ : ∃ t, writeMeta (b + 40) source 1 0 s0 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s2, i1⟩ : ∃ t, writeAccountInfo (b + 104) source s1 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s3, m2⟩ : ∃ t, writeMeta (b + 56) mint 0 0 s2 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s4, i2⟩ : ∃ t, writeAccountInfo (b + 160) mint s3 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s5, m3⟩ : ∃ t, writeMeta (b + 72) dest 1 0 s4 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s6, i3⟩ : ∃ t, writeAccountInfo (b + 216) dest s5 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s7, m4⟩ : ∃ t, writeMeta (b + 88) curve 0 1 s6 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s8, i4⟩ : ∃ t, writeAccountInfo (b + 272) curve s7 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s9, hd⟩ : ∃ t, writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10
      (((s8.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6) = .ok () t := ⟨_, rfl⟩
  have o9 : OnlyMem s8 s9 := by cases hd; rfl
  obtain ⟨o1, -⟩ := meta_ m1 (by omega)
  obtain ⟨o2, -⟩ := info_ i1 (by omega)
  obtain ⟨o3, -⟩ := meta_ m2 (by omega)
  obtain ⟨o4, -⟩ := info_ i2 (by omega)
  obtain ⟨o5, -⟩ := meta_ m3 (by omega)
  obtain ⟨o6, -⟩ := info_ i3 (by omega)
  obtain ⟨o7, -⟩ := meta_ m4 (by omega)
  obtain ⟨o8, -⟩ := info_ i4 (by omega)
  have wb : b.toNat + 512 < 2 ^ 64 := by omega
  clear b40 b56 b72 b88 b104 b160 b216 b272
  obtain ⟨laid, t8⟩ := laid_ok (c := ⟨token, source, mint, dest, curve, amount⟩) wb m1 i1 m2 i2 m3 i3 m4 i4
  obtain ⟨head, dat, t9⟩ := data_ok wb hd
  have up8 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : s8.mem x = s.mem x := (t8.mem x (by omega)).trans (us.mem x l)
  have up9 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : s9.mem x = s.mem x := (t9.mem x (by omega)).trans (up8 x l)
  have pb : (curve + 88 + Curve.Crv.bump).toNat = curve.toNat + 88 + 9 := by
    have p2 := a4.2
    have nb : Curve.Crv.bump.toNat = 9 := by decide
    rw [plus (by rw [plus (by simp; omega)]; simp; omega), plus (by simp; omega), nb]; rfl
  have p1 := a4.1
  have block_ := signer_goes s9 (b + 344) (curve + 88)
    ((three_wrote s9 (b + 344) curveTag (curve + 88 + Curve.Crv.offer) (curve + 88 + Curve.Crv.epoch) (by omega)).mem _ (.inr (by omega)))
  have w10 := block_wrote s9 (b + 344) curveTag (s9.readU8 (curve + 88 + Curve.Crv.bump)) (curve + 88 + Curve.Crv.offer) (curve + 88 + Curve.Crv.epoch) (by omega)
  have o10 : OnlyMem s9 (block s9 (b + 344) curveTag (s9.readU8 (curve + 88 + Curve.Crv.bump)) (curve + 88 + Curve.Crv.offer) (curve + 88 + Curve.Crv.epoch)) := rfl
  have o09 : OnlyMem s0 s9 := ((((((((o1.trans o2).trans o3).trans o4).trans o5).trans o6).trans o7).trans o8).trans o9)
  have who9 : s9.callerProgramId = s.callerProgramId := o09.rest.caller.trans r0.2.caller
  have signed := curve_signs own a4 reach.prog e low up9 who9
  dsimp only at signed
  generalize hu : block s9 (b + 344) curveTag (s9.readU8 (curve + 88 + Curve.Crv.bump)) (curve + 88 + Curve.Crv.offer) (curve + 88 + Curve.Crv.epoch) = u
    at signed block_ w10 o10
  have r := (o09.trans o10).rest
  have t10 := (w10.wide (a := b.toNat + 344) (n := 144) (by omega) (by omega)).touched
  obtain ⟨laid', head', code, far', late⟩ := settled wb laid t8 head dat t9 t10
  have far (x : UInt64) (l : x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat) : u.mem x = s0.mem x := far' x (by omega)
  have frame : CpiScratchFrame b s.stackSp s u := {
    sp := r.sp.trans sp
    handler := r.handler.trans r0.2.handler
    caller := r.caller.trans r0.2.caller
    txAlloc := r.txAlloc.trans r0.2.txAlloc
    slot := r.slot.trans r0.2.slot
    trace := r.trace.trans r0.2.trace
    privileges := r.privileges.trans r0.2.privileges
    origDataLens := r.lens.trans r0.2.lens
    sysvars := r.sysvars.trans r0.2.sysvars
    outside := fun x l => (far x l).trans (congrFun r0.1 x) }
  have infos := list_ready (token := token) (amount := amount) (by omega) a1 a2 a3 a4 m1 i1 m2 i2 m3 i3 m4 i4 (fun x l => us.mem x (by omega)) late
  obtain ⟨t, go, kept, moved⟩ := goes_out (g := b + 344 + 112) (k := 1) (n := 528) can four reach answers e (by decide) low (by omega) frame laid' head' code infos
    (.inr signed) (cpiSignerSeedsValid_of_signedOne _ _ (curve + 8) rfl signed) (r.linked.trans (r0.2.linked.trans reach.linked))
    (r.baseline.trans (r0.2.baseline.trans reach.baseline))
  refine ⟨t, ?_, fun y l f => (kept y f).trans ((far y (.inr l)).trans (congrFun r0.1 y)), moved⟩
  have v8 : ((s8.writeU8 (b + 328) 12)).readU64 (args + 8) = amount := by
    have q : s8.readU64 (args + 8) = s.readU64 (args + 8) := read64_same (by omega) fun x l _ => up8 x (by omega)
    rw [(wrote8 s8 (p := b + 328) (v := 12)).r64 (by omega) (by omega), q]; exact hn
  unfold transferByCurve
  refine bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨(hm.symm.trans (by rw [UInt64.add_zero]; exact (us.r64 (p := args) (by omega) (by omega)).symm)), rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, _, m1, bind_ok.mpr ⟨_, _, i1, bind_ok.mpr ⟨_, _, m2, bind_ok.mpr ⟨_, _, i2, ?_⟩⟩⟩⟩
  refine bind_ok.mpr ⟨_, _, m3, bind_ok.mpr ⟨_, _, i3, bind_ok.mpr ⟨_, _, m4, bind_ok.mpr ⟨_, _, i4, ?_⟩⟩⟩⟩
  refine bind_ok.mpr ⟨(), _, store8_ok.mpr rfl, bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨v8.symm, rfl⟩, bind_ok.mpr ⟨(), _, store64_ok.mpr rfl,
    bind_ok.mpr ⟨(), _, store8_ok.mpr rfl, bind_ok.mpr ⟨_, _, hd, ?_⟩⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_, _, block_, go⟩

end PerpUpG0004.CurvePays
