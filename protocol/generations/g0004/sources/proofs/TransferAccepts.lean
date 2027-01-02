/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A payment out of an escrow is accepted. `transferSigned` lays out the call and the seeds of the pool's address, the runtime finds
  the pool's signature, and the Token program takes the transfer (`TokenTakes`).
-/
import PerpUpG0004.TokenTakes
import PerpUpG0004.CheckGoes

set_option autoImplicit false

namespace PerpUpG0004.TransferAccepts

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.MarketUse PerpUpG0004.TokenTakes
open PerpUpG0004.AddressSearch (key_bytes)

/-! ### The pool's signature -/

/-- **The pool lies at its own address:** its key is the address that this program derives from the curve account, the epoch and
    the bump in its record. -/
def OwnAddress (s : SvmState) (pool : UInt64) : Prop :=
  let d := pdaDerive (seeds poolTag (readPubkey s (pool + 88 + Pool.curve)) (s.readBytes (pool + 88 + Pool.epoch) 2) ++
    [s.readU8 (pool + 88 + Pool.bump)]) s.callerProgramId
  d = pubkeyToBytes (readPubkey s (pool + 8)) ∧ Ed25519.isOffCurveBytes d = true

/-- The block of seeds with the bump as last seed and the list of the one signer behind it. -/
def sealed_ (y : SvmState) (a : UInt64) : SvmState :=
  (((y.writeU64 (a + 80) (a + 4)).writeU64 (a + 88) 1).writeU64 (a + 128) (a + 32)).writeU64 (a + 136) 4

theorem seal_goes (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (key num len : UInt64) :
    (seedStart a tag bump key >>= fun _ => part (a + 32) 2 num len >>= fun _ => signerFor a 3) w =
      .ok (a + 128) (sealed_ (named w a tag bump key num len) a) := by
  asks [seedStart, signerFor, part]
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero]
  simp [named, sealed_]

theorem sealed_wrote (y : SvmState) (a : UInt64) (fit : a.toNat + 184 < 2 ^ 64) : Wrote a.toNat 144 y (sealed_ y a) := by
  have fit : a.toNat + 144 < 2 ^ 64 := by omega
  exact (((in64 (o := 80) (by decide) fit).also (in64 (o := 88) (by decide) fit)).also (in64 (o := 128) (by decide) fit)).also
    (in64 (o := 136) (by decide) fit)

theorem signs {w : SvmState} {a key num len target : UInt64} {tag : UInt32} {bump : UInt8} (fit : a.toNat + 184 < 2 ^ 64) (pos : 0 < a.toNat)
    (nk : a.toNat + 184 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (nn : a.toNat + 184 ≤ num.toNat ∧ num.toNat + len.toNat ≤ 2 ^ 64)
    (nt : a.toNat + 184 ≤ target.toNat ∧ target.toNat + 32 ≤ 2 ^ 64) (short : len ≤ 32) (prog : w.callerProgramId.length = 32)
    (own : let d := pdaDerive (seeds tag (readPubkey w key) (w.readBytes num len.toNat) ++ [bump]) w.callerProgramId
      d = pubkeyToBytes (readPubkey w target) ∧ Ed25519.isOffCurveBytes d = true) :
    let u := sealed_ (named w a tag bump key num len) a
    cpiSignedBySeeds u.mem u.callerProgramId target (a + 128) 1 = true := by
  intro u
  have at_ (o : UInt64) (l : o.toNat ≤ 184) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o128 : (a + 128).toNat = a.toNat + 128 := at_ 128 (by decide)
  have o32 : (a + 32).toNat = a.toNat + 32 := at_ 32 (by decide)
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have words : u.readU64 (a + 32) = a ∧ u.readU64 (a + 40) = 4 ∧ u.readU64 (a + 48) = key ∧ u.readU64 (a + 56) = 32 ∧
      u.readU64 (a + 64) = num ∧ u.readU64 (a + 72) = len ∧ u.readU64 (a + 80) = a + 4 ∧ u.readU64 (a + 88) = 1 ∧
      u.readU64 (a + 128) = a + 32 ∧ u.readU64 (a + 136) = 4 := by
    dsimp only [u, sealed_, named]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | exact fit) only [past64, SvmState.readU64_writeU64_same]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := words
  have both : Wrote a.toNat 184 w u := (named_wrote w a tag bump key num len fit).also ((sealed_wrote _ a fit).wide (by omega) (by omega))
  have high {x v : UInt64} {y : SvmState} (l : 32 ≤ x.toNat) (l' : x.toNat + 8 ≤ 184) :
      Wrote (a.toNat + 32) 152 y (y.writeU64 (a + x) v) := by
    have := at_ x (by omega)
    exact (wrote64 y (p := a + x) (v := v) (by omega)).wide (by omega) (by omega)
  have upper : Wrote (a.toNat + 32) 152 ((w.writeU32 a tag).writeU8 (a + 4) bump) u :=
    ((((((((high (x := 32) (by decide) (by decide)).also (high (x := 40) (by decide) (by decide))).also
      (high (x := 48) (by decide) (by decide))).also (high (x := 56) (by decide) (by decide))).also
      (high (x := 64) (by decide) (by decide))).also (high (x := 72) (by decide) (by decide))).also
      (high (x := 80) (by decide) (by decide))).also (high (x := 88) (by decide) (by decide))).also
      (high (x := 128) (by decide) (by decide)) |>.also (high (x := 136) (by decide) (by decide))
  have t : u.readBytes a 4 = u32ToLeBytes tag := by
    rw [far_bytes upper (by omega) (by omega),
      far_bytes (wrote8 (w.writeU32 a tag) (p := a + 4) (v := bump)) (by omega) (by omega), SvmState.readBytes_eq_memReadBytes,
      memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w a tag)
  have b : u.readBytes (a + 4) 1 = [bump] := by
    rw [far_bytes upper (by omega) (by omega)]
    simp [SvmState.readBytes, SvmState.readU8, SvmState.writeU8]
  have k1 := far_bytes both (x := key) (k := 32) nk.2 (.inr nk.1)
  have k2 := far_bytes both (x := num) (k := len.toNat) nn.2 (.inr nn.1)
  have j (x y z : UInt64) (e : x + y = z) : a + x + y = a + z := by rw [UInt64.add_assoc, e]
  have g3 : SeedGroupReady u (a + 80) 1 (u.readBytes (a + 4) 1 ++ []) := by
    have h := SeedGroupReady.cons (part := ⟨a + 4, 1⟩) s6 (by rw [j 80 8 88 rfl]; exact s7) (show (1 : UInt64) ≤ MAX_PDA_SEED_LEN by decide) (fun _ => ne (by omega : 0 < (a + 4).toNat))
      (SeedGroupReady.nil u (a + 80 + 16))
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g2 : SeedGroupReady u (a + 64) 2 (u.readBytes num len.toNat ++ (u.readBytes (a + 4) 1 ++ [])) := by
    have h := SeedGroupReady.cons (part := ⟨num, len⟩) s4 (by rw [j 64 8 72 rfl]; exact s5) short (fun _ => ne (by omega : 0 < num.toNat))
      (by rw [j 64 16 80 rfl]; exact g3)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g1 : SeedGroupReady u (a + 48) 3 (u.readBytes key 32 ++ (u.readBytes num len.toNat ++ (u.readBytes (a + 4) 1 ++ []))) := by
    have h := SeedGroupReady.cons (part := ⟨key, 32⟩) s2 (by rw [j 48 8 56 rfl]; exact s3) (show (32 : UInt64) ≤ MAX_PDA_SEED_LEN by decide) (fun _ => ne (by omega : 0 < key.toNat))
      (by rw [j 48 16 64 rfl]; exact g2)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  have g0 : SeedGroupReady u (a + 32) 4 (u.readBytes a 4 ++ (u.readBytes key 32 ++ (u.readBytes num len.toNat ++ (u.readBytes (a + 4) 1 ++ [])))) := by
    have h := SeedGroupReady.cons (part := ⟨a, 4⟩) s0 (by rw [j 32 8 40 rfl]; exact s1) (show (4 : UInt64) ≤ MAX_PDA_SEED_LEN by decide) (fun _ => ne pos)
      (by rw [j 32 16 48 rfl]; exact g1)
    rwa [← SvmState.readBytes_eq_memReadBytes] at h
  rw [t, b, k1, k2, key_bytes, List.append_nil] at g0
  have all : u32ToLeBytes tag ++ (pubkeyToBytes (readPubkey w key) ++ (w.readBytes num len.toNat ++ [bump])) =
      seeds tag (readPubkey w key) (w.readBytes num len.toNat) ++ [bump] := by simp only [seeds, List.append_assoc]
  rw [all] at g0
  have who : u.callerProgramId = w.callerProgramId := rfl
  have tk : memReadBytes u.mem target 32 = pubkeyToBytes (readPubkey w target) := by
    rw [memReadBytes_32_eq_pubkeyToBytes]
    exact congrArg pubkeyToBytes (key_same nt.2 fun x x1 _ => both.mem x (.inr (by omega)))
  exact cpiSignedBySeeds_of_decoded (numSeeds := 4) (seedsArr := a + 32) (ne (by omega)) (by decide) (fun _ => ne (by omega)) (by rw [who]; exact prog) s8
    (by rw [show a + 128 + 8 = a + 136 from j 128 8 136 rfl]; exact s9) g0 (by rw [who, tk]; exact own.1) (by rw [who]; exact own.2)

/-! ### The call as it is laid out -/

/-- `t` differs from `s` in memory only. -/
def OnlyMem (s t : SvmState) : Prop := t = { s with mem := t.mem }
theorem OnlyMem.trans {s t u : SvmState} (a : OnlyMem s t) (b : OnlyMem t u) : OnlyMem s u := by
  unfold OnlyMem at *; rw [b, a]

/-- What such a step leaves as it was, besides the memory. -/
structure Rest (s t : SvmState) : Prop where
  sp : t.stackSp = s.stackSp
  handler : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  txAlloc : t.txDataAllocated = s.txDataAllocated
  slot : t.slot = s.slot
  trace : t.cpiTrace = s.cpiTrace
  privileges : t.callerSlotPrivileges = s.callerSlotPrivileges
  lens : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens
  sysvars : t.sysvars = s.sysvars
  linked : t.linkedCalleeProgs = s.linkedCalleeProgs
  baseline : t.cpiBaselineMem = s.cpiBaselineMem
theorem OnlyMem.rest {s t : SvmState} (h : OnlyMem s t) : Rest s t := by
  unfold OnlyMem at h
  generalize t.mem = m at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem meta_ {p a : UInt64} {w g : UInt8} {u : Unit} {s t : SvmState} (h : writeMeta p a w g s = .ok u t) (n : p.toNat + 16 < 2 ^ 64) :
    OnlyMem s t ∧ Wrote p.toNat 16 s t := by
  have only : OnlyMem s t := by cases h; rfl
  refine ⟨only, ⟨fun x l => (writeMeta_ok_spec p a w g s t (by omega) h).2.2.2.2.2.2.2 x ?_, only.rest.sp, only.rest.trace⟩⟩
  unfold inSpanNat; omega

theorem info_ {p a : UInt64} {u : Unit} {s t : SvmState} (h : writeAccountInfo p a s = .ok u t) (n : p.toNat + 56 < 2 ^ 64) :
    OnlyMem s t ∧ Wrote p.toNat 56 s t := by
  have only : OnlyMem s t := by cases h; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, far⟩ := writeAccountInfo_ok_spec p a s t (by omega) h
  refine ⟨only, ⟨fun x l => far x ?_, only.rest.sp, only.rest.trace⟩⟩
  unfold inSpanNat; omega

/-- One entry of the list of accounts is read back as the account stood at the start. -/
theorem info_ready {p a : UInt64} {s0 s t : SvmState} (h : writeAccountInfo p a s = .ok () t) (n : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (l : Account a)
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x) : InfosReady s0 t p [a] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := l.1; have h2 := l.2
  exact .of_write n (fun x m => by obtain rfl := List.mem_singleton.mp m; exact ⟨by omega, by omega⟩) agree (bind_ok.mpr ⟨(), t, h, rfl⟩)

/-- What the loader's setting gives a call: the four accounts are the instruction's, two of them may be written, and the state has
    called nothing that would limit it. -/
structure Reach (s : SvmState) (c : Transfer) : Prop where
  callers : ∀ a ∈ views c, CallerAccount s a
  slots : ∀ e ∈ entries c, AgaveAuto.CallerSlotConsistent s e.1 (e.2.1 != 0)
  writes : SplTokenSpecs.accCallerWritable s c.source = true ∧ SplTokenSpecs.accCallerWritable s c.dest = true
  linked : s.linkedCalleeProgs = []
  baseline : s.cpiBaselineMem = none
  allocated : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  prog : s.callerProgramId.length = 32

theorem named_144 (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (key num len : UInt64)
    (fit : a.toNat + 144 < 2 ^ 64) : Wrote a.toNat 144 w (named w a tag bump key num len) := by
  have first : Wrote a.toNat 144 w (w.writeU32 a tag) := (wrote32 w (p := a) (v := tag) (by omega)).wide (by omega) (by omega)
  exact (((((((first.also (in8 (o := 4) (by decide) fit)).also (in64 (o := 32) (by decide) fit)).also
    (in64 (o := 40) (by decide) fit)).also (in64 (o := 48) (by decide) fit)).also (in64 (o := 56) (by decide) fit)).also
    (in64 (o := 64) (by decide) fit)).also (in64 (o := 72) (by decide) fit))

/-- The pool signs the call that `transferSigned` lays out. `w` is the state before the seeds are laid. -/
theorem pool_signs {pool b : UInt64} {s s9 : SvmState} (own : OwnAddress s pool) (a4 : Account pool) (prog : s.callerProgramId.length = 32)
    (e : b.toNat + 512 = s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (up9 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s9.mem x = s.mem x) (who9 : s9.callerProgramId = s.callerProgramId) :
    let u := sealed_ (named s9 (b + 344) poolTag (s9.readU8 (pool + 88 + Pool.bump)) (pool + 88 + Pool.curve) (pool + 88 + Pool.epoch) 2) (b + 344)
    cpiSignedBySeeds u.mem u.callerProgramId (pool + 8) (b + 344 + 128) 1 = true := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have b344 : (b + 344).toNat = b.toNat + 344 := plus (by simp; omega)
  have p1 := a4.1; have p2 := a4.2
  have pd (o : UInt64) (l : o.toNat ≤ 4096) : (pool + 88 + o).toNat = pool.toNat + 88 + o.toNat := by
    have q : (pool + 88).toNat = pool.toNat + 88 := plus (by simp; omega)
    rw [plus (by omega), q]
  have pc : (pool + 88 + Pool.curve).toNat = pool.toNat + 88 + Pool.curve.toNat := pd _ (by decide)
  have pe : (pool + 88 + Pool.epoch).toNat = pool.toNat + 88 + Pool.epoch.toNat := pd _ (by decide)
  have pb : (pool + 88 + Pool.bump).toNat = pool.toNat + 88 + Pool.bump.toNat := pd _ (by decide)
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by simp; omega)
  have mc : Pool.curve.toNat ≤ 4096 := by decide
  have me : Pool.epoch.toNat ≤ 4096 := by decide
  have two : (2 : UInt64).toNat = 2 := rfl
  exact signs (w := s9) (a := b + 344) (key := pool + 88 + Pool.curve) (num := pool + 88 + Pool.epoch) (len := 2) (target := pool + 8)
    (tag := poolTag) (bump := s9.readU8 (pool + 88 + Pool.bump)) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    (by rw [who9]; exact prog) (by
      have k1 : readPubkey s9 (pool + 88 + Pool.curve) = readPubkey s (pool + 88 + Pool.curve) := key_same (by omega) fun x l _ => up9 x (by omega)
      have k2 : readPubkey s9 (pool + 8) = readPubkey s (pool + 8) := key_same (by omega) fun x l _ => up9 x (by omega)
      have k3 : s9.readBytes (pool + 88 + Pool.epoch) 2 = s.readBytes (pool + 88 + Pool.epoch) 2 :=
        SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) fun x l _ => up9 x (by omega)
      have k4 : s9.readU8 (pool + 88 + Pool.bump) = s.readU8 (pool + 88 + Pool.bump) := up9 _ (by omega)
      dsimp only
      rw [two, k1, k2, k3, k4, who9]
      exact own)

/-- A description is read back as it was written, if its bytes stay. -/
theorem read_back {p a : UInt64} {s t u : SvmState} (r : InfosReady s t p [a])
    (f : ∀ x : UInt64, p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 56 → u.mem x = t.mem x) : decodeCpiInfos u.mem p 1 = [expectedCpiInfo s p a] := by
  have bound := r.1
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  simp only [List.length_singleton] at bound
  exact (decodeCpiInfos_congr p 1 (by omega) fun x hx => f x (by have h1 := hx.1; have h2 := hx.2; omega)).trans r.2

/-- Four descriptions, each read back, are the list of the call. -/
theorem four_ready {token source mint dest pool amount b : UInt64} {s u : SvmState} (bound : b.toNat + 328 ≤ STACK_MEM_HI.toNat)
    (k1 : decodeCpiInfos u.mem (b + 104) 1 = [expectedCpiInfo s (b + 104) source]) (k2 : decodeCpiInfos u.mem (b + 160) 1 = [expectedCpiInfo s (b + 160) mint])
    (k3 : decodeCpiInfos u.mem (b + 216) 1 = [expectedCpiInfo s (b + 216) dest]) (k4 : decodeCpiInfos u.mem (b + 272) 1 = [expectedCpiInfo s (b + 272) pool]) :
    InfosReady s u (b + 104) (views ⟨token, source, mint, dest, pool, amount⟩) := by
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have b104 : (b + 104).toNat = b.toNat + 104 := plus (by simp; omega)
  have q1 : b + 104 + 56 = b + 160 := by rw [UInt64.add_assoc]; rfl
  have q2 : b + 160 + 56 = b + 216 := by rw [UInt64.add_assoc]; rfl
  have q3 : b + 216 + 56 = b + 272 := by rw [UInt64.add_assoc]; rfl
  refine ⟨by simp [views]; omega, ?_⟩
  simp only [views, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, expectedCpiInfosList, q1, q2, q3]
  simp only [decodeCpiInfos, q1, q2, q3, List.cons.injEq, and_true] at k1 k2 k3 k4 ⊢
  exact ⟨k1, k2, k3, k4⟩

/-- Laying out the list writes the block only: above the stack every state shows what stood there at the start. -/
theorem list_above {source mint dest pool b : UInt64} {s s0 s1 s2 s3 s4 s5 s6 s7 : SvmState} (bound : b.toNat + 512 ≤ STACK_MEM_HI.toNat)
    (m1 : writeMeta (b + 40) source 1 0 s0 = .ok () s1) (i1 : writeAccountInfo (b + 104) source s1 = .ok () s2)
    (m2 : writeMeta (b + 56) mint 0 0 s2 = .ok () s3) (i2 : writeAccountInfo (b + 160) mint s3 = .ok () s4)
    (m3 : writeMeta (b + 72) dest 1 0 s4 = .ok () s5) (i3 : writeAccountInfo (b + 216) dest s5 = .ok () s6)
    (m4 : writeMeta (b + 88) pool 0 1 s6 = .ok () s7)
    (hi0 : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = s.mem x) :
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧ (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s.mem x) ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s5.mem x = s.mem x) ∧ ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s7.mem x = s.mem x := by
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (by simp; omega)
  have b56 : (b + 56).toNat = b.toNat + 56 := plus (by simp; omega)
  have b72 : (b + 72).toNat = b.toNat + 72 := plus (by simp; omega)
  have b88 : (b + 88).toNat = b.toNat + 88 := plus (by simp; omega)
  have b104 : (b + 104).toNat = b.toNat + 104 := plus (by simp; omega)
  have b160 : (b + 160).toNat = b.toNat + 160 := plus (by simp; omega)
  have b216 : (b + 216).toNat = b.toNat + 216 := plus (by simp; omega)
  have h2 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s1.mem x = s.mem x := ((meta_ m1 (by omega)).2.mem x (by omega)).trans (hi0 x l)
  have h4 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s3.mem x = s.mem x :=
    ((meta_ m2 (by omega)).2.mem x (by omega)).trans (((info_ i1 (by omega)).2.mem x (by omega)).trans (h2 x l))
  have h6 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s5.mem x = s.mem x :=
    ((meta_ m3 (by omega)).2.mem x (by omega)).trans (((info_ i2 (by omega)).2.mem x (by omega)).trans (h4 x l))
  exact ⟨h2, h4, h6, fun x l => ((meta_ m4 (by omega)).2.mem x (by omega)).trans (((info_ i3 (by omega)).2.mem x (by omega)).trans (h6 x l))⟩

/-- What is laid out after a description leaves its bytes. -/
theorem list_kept {mint dest pool b : UInt64} {s2 s3 s4 s5 s6 s7 s8 : SvmState} (bound : b.toNat + 512 ≤ STACK_MEM_HI.toNat)
    (m2 : writeMeta (b + 56) mint 0 0 s2 = .ok () s3) (i2 : writeAccountInfo (b + 160) mint s3 = .ok () s4)
    (m3 : writeMeta (b + 72) dest 1 0 s4 = .ok () s5) (i3 : writeAccountInfo (b + 216) dest s5 = .ok () s6)
    (m4 : writeMeta (b + 88) pool 0 1 s6 = .ok () s7) (i4 : writeAccountInfo (b + 272) pool s7 = .ok () s8) :
    (∀ x : UInt64, b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 160 → s8.mem x = s2.mem x) ∧
      (∀ x : UInt64, b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 216 → s8.mem x = s4.mem x) ∧
      ∀ x : UInt64, b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 272 → s8.mem x = s6.mem x := by
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have b56 : (b + 56).toNat = b.toNat + 56 := plus (by simp; omega)
  have b72 : (b + 72).toNat = b.toNat + 72 := plus (by simp; omega)
  have b88 : (b + 88).toNat = b.toNat + 88 := plus (by simp; omega)
  have b160 : (b + 160).toNat = b.toNat + 160 := plus (by simp; omega)
  have b216 : (b + 216).toNat = b.toNat + 216 := plus (by simp; omega)
  have b272 : (b + 272).toNat = b.toNat + 272 := plus (by simp; omega)
  have k3 (x : UInt64) (l : b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 272) : s8.mem x = s6.mem x :=
    ((info_ i4 (by omega)).2.mem x (by omega)).trans ((meta_ m4 (by omega)).2.mem x (by omega))
  have k2 (x : UInt64) (l : b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 216) : s8.mem x = s4.mem x :=
    (k3 x (by omega)).trans (((info_ i3 (by omega)).2.mem x (by omega)).trans ((meta_ m3 (by omega)).2.mem x (by omega)))
  exact ⟨fun x l => (k2 x (by omega)).trans (((info_ i2 (by omega)).2.mem x (by omega)).trans ((meta_ m2 (by omega)).2.mem x (by omega))), k2, k3⟩

/-- The list of accounts in the block is read back as the accounts stood at the start. -/
theorem list_ready {token source mint dest pool amount b : UInt64} {s s0 s1 s2 s3 s4 s5 s6 s7 s8 u : SvmState} (bound : b.toNat + 512 ≤ STACK_MEM_HI.toNat)
    (a1 : Account source) (a2 : Account mint) (a3 : Account dest) (a4 : Account pool)
    (m1 : writeMeta (b + 40) source 1 0 s0 = .ok () s1) (i1 : writeAccountInfo (b + 104) source s1 = .ok () s2)
    (m2 : writeMeta (b + 56) mint 0 0 s2 = .ok () s3) (i2 : writeAccountInfo (b + 160) mint s3 = .ok () s4)
    (m3 : writeMeta (b + 72) dest 1 0 s4 = .ok () s5) (i3 : writeAccountInfo (b + 216) dest s5 = .ok () s6)
    (m4 : writeMeta (b + 88) pool 0 1 s6 = .ok () s7) (i4 : writeAccountInfo (b + 272) pool s7 = .ok () s8)
    (hi0 : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = s.mem x)
    (late : ∀ x : UInt64, b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 328 → u.mem x = s8.mem x) :
    InfosReady s u (b + 104) (views ⟨token, source, mint, dest, pool, amount⟩) := by
  obtain ⟨h2, h4, h6, h8⟩ := list_above bound m1 i1 m2 i2 m3 i3 m4 hi0
  obtain ⟨j1, j2, j3⟩ := list_kept bound m2 i2 m3 i3 m4 i4
  clear m1 m2 m3 m4
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have b104 : (b + 104).toNat = b.toNat + 104 := plus (by simp; omega)
  have b160 : (b + 160).toNat = b.toNat + 160 := plus (by simp; omega)
  have b216 : (b + 216).toNat = b.toNat + 216 := plus (by simp; omega)
  have b272 : (b + 272).toNat = b.toNat + 272 := plus (by simp; omega)
  have k4 := read_back (info_ready i4 (by omega) a4 h8) fun x l => late x (by omega)
  have k3 := read_back (info_ready i3 (by omega) a3 h6) fun x l => (late x (by omega)).trans (j3 x (by omega))
  have k2 := read_back (info_ready i2 (by omega) a2 h4) fun x l => (late x (by omega)).trans (j2 x (by omega))
  have k1 := read_back (info_ready i1 (by omega) a1 h2) fun x l => (late x (by omega)).trans (j1 x (by omega))
  exact four_ready (by omega) k1 k2 k3 k4

/-- **What is laid out goes out:** the runtime takes the call and the Token program answers it. The authority signed the instruction,
    or the `k` lists of seeds at `g` sign for it; the block lies in the `n` bytes below the stack in use. -/
theorem goes_out {token source mint dest pool amount b g k : UInt64} {n : Nat} {s u : SvmState} (can : Can s ⟨token, source, mint, dest, pool, amount⟩)
    (four : Four s ⟨token, source, mint, dest, pool, amount⟩) (reach : Reach s ⟨token, source, mint, dest, pool, amount⟩) (answers : TokenAnswers s.cpiHandler)
    (e : b.toNat + n = s.stackSp.toNat) (big : 344 ≤ n) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (pos : 0 < b.toNat)
    (frame : CpiScratchFrame b s.stackSp s u) (laid' : Laid u b ⟨token, source, mint, dest, pool, amount⟩) (head' : Head u b (token + 8) (b + 40) 4 (b + 328) 10)
    (code : u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6)
    (infos : InfosReady s u (b + 104) (views ⟨token, source, mint, dest, pool, amount⟩))
    (signed : SplTokenSpecs.accCallerSigner s pool = true ∨ cpiSignedBySeeds u.mem u.callerProgramId (pool + 8) g k = true)
    (valid : cpiSignerSeedsValid u.mem ((⟨b, b + 104, 4, g, k⟩ : CpiCallArgs).inv u) = true)
    (linked : u.linkedCalleeProgs = []) (baseline : u.cpiBaselineMem = none) :
    ∃ t, (do
      let rc ← sysInvokeSignedC b (b + 104) 4 g k
      SolanaM.require (rc == 0) rc) u = .ok () t ∧
      (∀ y, Beyond ⟨token, source, mint, dest, pool, amount⟩ y → t.mem y = u.mem y) ∧ Shifted ⟨token, source, mint, dest, pool, amount⟩ s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (by simp; omega)
  have b104 : (b + 104).toNat = b.toNat + 104 := plus (by simp; omega)
  obtain ⟨ask, -, -⟩ := laid'.send (seeds := g) (k := k) head' code (by omega)
    ⟨four.all _ (by simp [views]), four.all _ (by simp [views]), four.all _ (by simp [views]), four.all _ (by simp [views])⟩
  have metas : MetasReady u (b + 40) (entries ⟨token, source, mint, dest, pool, amount⟩) := by
    refine ⟨by simp [entries]; omega, ?_⟩
    have h := ask.2.2.2.1
    rw [show (callOf u b (b + 104) 4 g k).metasPtr = b + 40 from head'.2.1] at h
    exact h
  have hdr : IxHdrReady u b (AccountView.keyPtr token) (b + 40) 4 (b + 328) 10 := ⟨by omega, head'⟩
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have wire : CpiInvokeSpec s u ⟨b, b + 104, 4, g, k⟩ token ⟨b + 328, 10⟩ (entries ⟨token, source, mint, dest, pool, amount⟩) (views ⟨token, source, mint, dest, pool, amount⟩) := CpiInvokeSpec.of_slices (L := ⟨b, b + 40, b + 104, entries ⟨token, source, mint, dest, pool, amount⟩,
    views ⟨token, source, mint, dest, pool, amount⟩, g, k⟩) (program := token) (ix := ⟨b + 328, 10⟩) frame metas infos hdr
  have window {a : UInt64} (l : Account a) : AccWindow a := by have := l.1; have := l.2; exact ⟨by omega, by omega⟩
  obtain ⟨admitted, kept, moved⟩ := takes (call := ⟨b, b + 104, 4, g, k⟩) can four answers wire low ⟨code.1, code.2.1, code.2.2⟩ rfl
    (fun z => ne (by omega : 0 < (b + 40).toNat) (head'.2.1.symm.trans z)) reach.writes signed reach.allocated
    linked
  obtain ⟨⟨e1, e2, e3, e4⟩, -⟩ := laid'
  obtain ⟨t, go, spec⟩ := CpiMarshalForward.of_slices_forward (err := id) (reserve := n) (L := ⟨b, b + 40, b + 104, entries ⟨token, source, mint, dest, pool, amount⟩,
    views ⟨token, source, mint, dest, pool, amount⟩, g, k⟩) (program := token) (ix := ⟨b + 328, 10⟩)
    { ixBounds := by dsimp only; omega
      metasBounds := by simp only [entries, List.length_cons, List.length_nil]; omega
      infosBounds := by simp only [views, List.length_cons, List.length_nil]; omega
      stackLimit := low
      disjIxMetas := by simp only [entries, List.length_cons, List.length_nil]; omega
      disjIxInfos := by simp only [views, List.length_cons, List.length_nil]; omega
      disjMetasInfos := by simp only [entries, views, List.length_cons, List.length_nil]; omega
      metasCount := by simp [entries]
      viewsCount := by simp [views] }
    frame metas infos hdr (by omega) (ne (by omega)) (fun _ => ne (by omega : 0 < (b + 40).toNat)) (fun _ => ne (by omega : 0 < (b + 104).toNat))
    valid
    (by
      show cpiMetaFlagsValid u.mem (u.readU64 (b + 8)) (u.readU64 (b + 16)).toNat = true
      rw [head'.2.1, head'.2.2.1]
      have q1 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc]; rfl
      have q2 : b + 56 + 16 = b + 72 := by rw [UInt64.add_assoc]; rfl
      have q3 : b + 72 + 16 = b + 88 := by rw [UInt64.add_assoc]; rfl
      rw [show (4 : UInt64).toNat = 4 from rfl]
      simp only [cpiMetaFlagsValid, q1, q2, q3, e1.2.1, e1.2.2, e2.2.1, e2.2.2, e3.2.1, e3.2.2, e4.2.1, e4.2.2]
      decide)
    (fun x m => window (four.all _ (by
      simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl <;> simp [views])))
    (fun x m => window (four.all x m)) four.names
    (fun x m => ⟨x.1, by
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl <;> simp [views], rfl, reach.slots x m, by
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl
        · exact fun _ => reach.writes.1
        · exact fun z => absurd rfl z
        · exact fun _ => reach.writes.2
        · exact fun z => absurd rfl z, by
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl
        · exact fun z => absurd rfl z
        · exact fun z => absurd rfl z
        · exact fun z => absurd rfl z
        · exact fun _ => signed⟩)
    (fun z => by rw [show u.cpiBaselineMem = none from baseline] at z; cases z) admitted reach.callers
  refine ⟨t, go, fun y f => ?_, moved t spec.ok⟩
  have k := kept y f
  rw [← frame.handler] at k
  refine (spec.ok.writeback y).trans ?_
  split
  · exact k
  · rfl

/-- The same with one list of seeds that signs for the authority, in a block of 512 bytes. -/
theorem goes_out_signed {token source mint dest pool amount b : UInt64} {s u : SvmState} (can : Can s ⟨token, source, mint, dest, pool, amount⟩)
    (four : Four s ⟨token, source, mint, dest, pool, amount⟩) (reach : Reach s ⟨token, source, mint, dest, pool, amount⟩) (answers : TokenAnswers s.cpiHandler)
    (e : b.toNat + 512 = s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (pos : 0 < b.toNat)
    (frame : CpiScratchFrame b s.stackSp s u) (laid' : Laid u b ⟨token, source, mint, dest, pool, amount⟩) (head' : Head u b (token + 8) (b + 40) 4 (b + 328) 10)
    (code : u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6)
    (infos : InfosReady s u (b + 104) (views ⟨token, source, mint, dest, pool, amount⟩))
    (signed : cpiSignedBySeeds u.mem u.callerProgramId (pool + 8) (b + 344 + 128) 1 = true)
    (linked : u.linkedCalleeProgs = []) (baseline : u.cpiBaselineMem = none) :
    ∃ t, (do
      let rc ← sysInvokeSignedC b (b + 104) 4 (b + 344 + 128) 1
      SolanaM.require (rc == 0) rc) u = .ok () t ∧
      (∀ y, Beyond ⟨token, source, mint, dest, pool, amount⟩ y → t.mem y = u.mem y) ∧ Shifted ⟨token, source, mint, dest, pool, amount⟩ s t :=
  goes_out can four reach answers e (Nat.le_of_ble_eq_true rfl) low pos frame laid' head' code infos (.inr signed)
    (cpiSignerSeedsValid_of_signedOne _ _ (pool + 8) rfl signed) linked baseline

/-- What the block says once the seeds stand behind it: the call, its data, and the rest of the memory as it was. -/
theorem settled {b key list amount : UInt64} {c : Transfer} {s0 s8 s9 u : SvmState} (wb : b.toNat + 512 < 2 ^ 64) (laid : Laid s8 b c)
    (t8 : Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 328) s0 s8) (head : Head s9 b key list 4 (b + 328) 10)
    (dat : s9.readU8 (b + 328) = 12 ∧ s9.readU64 (b + 328 + 1) = amount ∧ s9.readU8 (b + 328 + 9) = 6)
    (t9 : Touched (fun x => x < b.toNat + 40 ∧ b.toNat ≤ x ∨ b.toNat + 328 ≤ x ∧ x < b.toNat + 338) s8 s9)
    (t10 : Touched (fun x => b.toNat + 344 ≤ x ∧ x < b.toNat + 344 + 144) s9 u) :
    Laid u b c ∧ Head u b key list 4 (b + 328) 10 ∧ (u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6) ∧
      (∀ x : UInt64, x.toNat < b.toNat ∨ b.toNat + 512 ≤ x.toNat → u.mem x = s0.mem x) ∧
      ∀ x : UInt64, b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 328 → u.mem x = s8.mem x := by
  have at_ (o : UInt64) (l : o.toNat ≤ 511) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b0 : (b + 328).toNat = b.toNat + 328 := at_ 328 (by decide)
  have b1 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [UInt64.add_assoc]; exact at_ 329 (by decide)
  have b9 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [UInt64.add_assoc]; exact at_ 337 (by decide)
  clear at_
  refine ⟨(laid.keep t9 wb (fun x z => by omega)).keep t10 wb (fun x z => by omega), head.keep t10 (by omega) (fun x z => by omega), ?_, ?_, ?_⟩
  · exact ⟨(t10.mem _ (by omega)).trans dat.1, t10.word dat.2.1 (by omega) (fun x z => by omega), (t10.mem _ (by omega)).trans dat.2.2⟩
  · exact fun x l => (t10.mem x (by omega)).trans ((t9.mem x (by omega)).trans (t8.mem x (by omega)))
  · exact fun x l => (t10.mem x (by omega)).trans (t9.mem x (by omega))

/-- **A payment out of an escrow is accepted.** The transfer can be made (`Can`), its four accounts are different accounts of the
    instruction (`Four`, `Reach`), and the pool lies at its own address. Then the call goes out signed and the Token program takes it. -/
theorem transfer_goes {token source mint dest pool amount args : UInt64} {s : SvmState} (hm : s.readU64 args = mint)
    (hn : s.readU64 (args + 8) = amount) (can : Can s ⟨token, source, mint, dest, pool, amount⟩)
    (four : Four s ⟨token, source, mint, dest, pool, amount⟩) (reach : Reach s ⟨token, source, mint, dest, pool, amount⟩)
    (own : OwnAddress s pool) (answers : TokenAnswers s.cpiHandler) (room : 512 < s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) :
    ∃ t, transferSigned token source dest pool args s = .ok () t ∧
      ∀ y, s.stackSp.toNat ≤ y.toNat → Beyond ⟨token, source, mint, dest, pool, amount⟩ y → t.mem y = s.mem y := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have a1 : Account source := four.all _ (by simp [views])
  have a2 : Account mint := four.all _ (by simp [views])
  have a3 : Account dest := four.all _ (by simp [views])
  have a4 : Account pool := four.all _ (by simp [views])
  obtain ⟨b, s0, al⟩ : ∃ b s0, stackAlloc 512 s = .ok b s0 := ⟨_, _, rfl⟩
  have r0 : s0.mem = s.mem ∧ Rest { s with stackSp := b } s0 := by cases al; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n512 : (512 : UInt64).toNat = 512 := rfl
  rw [n512] at e us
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
  -- the call is laid out: every step is a write to the block
  obtain ⟨s1, m1⟩ : ∃ t, writeMeta (b + 40) source 1 0 s0 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s2, i1⟩ : ∃ t, writeAccountInfo (b + 104) source s1 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s3, m2⟩ : ∃ t, writeMeta (b + 56) mint 0 0 s2 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s4, i2⟩ : ∃ t, writeAccountInfo (b + 160) mint s3 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s5, m3⟩ : ∃ t, writeMeta (b + 72) dest 1 0 s4 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s6, i3⟩ : ∃ t, writeAccountInfo (b + 216) dest s5 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s7, m4⟩ : ∃ t, writeMeta (b + 88) pool 0 1 s6 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s8, i4⟩ : ∃ t, writeAccountInfo (b + 272) pool s7 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s9, hd⟩ : ∃ t, writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10
      (((s8.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6) = .ok () t := ⟨_, rfl⟩
  have o9 : OnlyMem s8 s9 := by cases hd; rfl
  obtain ⟨o1, w1⟩ := meta_ m1 (by omega)
  obtain ⟨o2, w2⟩ := info_ i1 (by omega)
  obtain ⟨o3, w3⟩ := meta_ m2 (by omega)
  obtain ⟨o4, w4⟩ := info_ i2 (by omega)
  obtain ⟨o5, w5⟩ := meta_ m3 (by omega)
  obtain ⟨o6, w6⟩ := info_ i3 (by omega)
  obtain ⟨o7, w7⟩ := meta_ m4 (by omega)
  obtain ⟨o8, w8⟩ := info_ i4 (by omega)
  have wb : b.toNat + 512 < 2 ^ 64 := by omega
  clear b40 b56 b72 b88 b104 b160 b216 b272 b328
  obtain ⟨laid, t8⟩ := laid_ok (c := ⟨token, source, mint, dest, pool, amount⟩) wb m1 i1 m2 i2 m3 i3 m4 i4
  obtain ⟨head, dat, t9⟩ := data_ok wb hd
  have block := seal_goes s9 (b + 344) poolTag (s9.readU8 (pool + 88 + Pool.bump)) (pool + 88 + Pool.curve) (pool + 88 + Pool.epoch) 2
  have w10 := (named_144 s9 (b + 344) poolTag (s9.readU8 (pool + 88 + Pool.bump)) (pool + 88 + Pool.curve) (pool + 88 + Pool.epoch) 2 (by omega)).also
    (sealed_wrote (named s9 (b + 344) poolTag (s9.readU8 (pool + 88 + Pool.bump)) (pool + 88 + Pool.curve) (pool + 88 + Pool.epoch) 2) (b + 344) (by omega))
  have o10 : OnlyMem s9 (sealed_ (named s9 (b + 344) poolTag (s9.readU8 (pool + 88 + Pool.bump)) (pool + 88 + Pool.curve) (pool + 88 + Pool.epoch) 2) (b + 344)) := rfl
  -- the pool signs
  have up9 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : s9.mem x = s.mem x :=
    (t9.mem x (by omega)).trans ((t8.mem x (by omega)).trans (us.mem x l))
  have o09 : OnlyMem s0 s9 := ((((((((o1.trans o2).trans o3).trans o4).trans o5).trans o6).trans o7).trans o8).trans o9)
  have who9 : s9.callerProgramId = s.callerProgramId := o09.rest.caller.trans r0.2.caller
  have signed := pool_signs own a4 reach.prog e low up9 who9
  dsimp only at signed
  generalize hu : sealed_ (named s9 (b + 344) poolTag (s9.readU8 (pool + 88 + Pool.bump)) (pool + 88 + Pool.curve) (pool + 88 + Pool.epoch) 2) (b + 344) = u
    at signed block w10 o10
  have r := (o09.trans o10).rest
  have t10 := w10.touched
  rw [b344] at t10
  -- what the call finds in the block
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
  obtain ⟨t, go, kept, -⟩ := goes_out_signed can four reach answers e low (by omega) frame laid' head' code infos signed (r.linked.trans (r0.2.linked.trans reach.linked))
    (r.baseline.trans (r0.2.baseline.trans reach.baseline))
  obtain ⟨_, _, p1', q⟩ := bind_ok.mp block
  obtain ⟨_, _, p2', p3'⟩ := bind_ok.mp q
  refine ⟨t, ?_, fun y l f => (kept y f).trans ((far y (.inr l)).trans (congrFun r0.1 y))⟩
  unfold transferSigned
  refine bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨(hn.symm.trans (us.r64 (p := args + 8) (by omega) (by omega)).symm), rfl⟩,
    bind_ok.mpr ⟨_, _, load64_ok.mpr ⟨(hm.symm.trans (by rw [UInt64.add_zero]; exact (us.r64 (p := args) (by omega) (by omega)).symm)), rfl⟩, ?_⟩⟩⟩
  refine bind_ok.mpr ⟨_, _, m1, bind_ok.mpr ⟨_, _, i1, bind_ok.mpr ⟨_, _, m2, bind_ok.mpr ⟨_, _, i2, ?_⟩⟩⟩⟩
  refine bind_ok.mpr ⟨_, _, m3, bind_ok.mpr ⟨_, _, i3, bind_ok.mpr ⟨_, _, m4, bind_ok.mpr ⟨_, _, i4, ?_⟩⟩⟩⟩
  refine bind_ok.mpr ⟨(), _, store8_ok.mpr rfl, bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, bind_ok.mpr ⟨(), _, store8_ok.mpr rfl, bind_ok.mpr ⟨_, _, hd, ?_⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_, _, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, p1', bind_ok.mpr ⟨_, _, p2', bind_ok.mpr ⟨_, _, p3', go⟩⟩⟩⟩

end PerpUpG0004.TransferAccepts
