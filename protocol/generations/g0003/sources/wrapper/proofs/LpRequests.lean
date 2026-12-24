/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A deposit request of a pool owner: what `requestDeposit` locks, and what it writes down.
-/
import PerpUpG0003.LpCreate
import PerpUpG0003.Wrapper.LpRequest

namespace PerpUpG0003.LpRequests

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpCreate PerpUpG0003.Wrapper
open PerpUpG0003.LpReturn (raise_ok)

/-! ### The transfer of the library, as the request makes it -/

theorem widen {A C : Nat → Prop} {s t : SvmState} (c : Touched A s t) (h : ∀ x, A x → C x) : Touched C s t :=
  ⟨fun x k => c.mem x (fun a => k (h _ a)), c.sp, c.calls⟩

/-- What the library's transfer does once the four accounts are noted, written out because it is private there. -/
def transferBody (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source    ← loadU64 accs4Ptr 0
  let mint      ← loadU64 accs4Ptr 8
  let dest      ← loadU64 accs4Ptr 16
  let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

/-- The four entries that the library's transfer notes first. -/
theorem quad_entries {b p1 p2 p3 p4 : UInt64} {v1 v2 v3 v4 : Unit} {s0 s1 s2 s3 s4 : SvmState} (w : b.toNat + 344 < 2 ^ 64)
    (m1 : writeMeta (b + 40) p1 1 0 s0 = .ok v1 s1) (m2 : writeMeta (b + 56) p2 0 0 s1 = .ok v2 s2)
    (m3 : writeMeta (b + 72) p3 1 0 s2 = .ok v3 s3) (m4 : writeMeta (b + 88) p4 0 1 s3 = .ok v4 s4) :
    (Entry s4 (b + 40) (p1 + 8) 1 0 ∧ Entry s4 (b + 56) (p2 + 8) 0 0 ∧ Entry s4 (b + 72) (p3 + 8) 1 0 ∧ Entry s4 (b + 88) (p4 + 8) 0 1) ∧
      Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 104) s0 s4 := by
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have e40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have e56 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
  have e72 : (b + 72).toNat = b.toNat + 72 := ad 72 (by decide)
  have e88 : (b + 88).toNat = b.toNat + 88 := ad 88 (by decide)
  obtain ⟨g1, x1⟩ := entry_ok m1 (by omega)
  obtain ⟨g2, x2⟩ := entry_ok m2 (by omega)
  obtain ⟨g3, x3⟩ := entry_ok m3 (by omega)
  obtain ⟨g4, x4⟩ := entry_ok m4 (by omega)
  have x1 := x1.touched; have x2 := x2.touched; have x3 := x3.touched; have x4 := x4.touched
  rw [e40] at x1; rw [e56] at x2; rw [e72] at x3; rw [e88] at x4
  have c3 : Touched (fun x => b.toNat + 72 ≤ x ∧ x < b.toNat + 104) s2 s4 := widen (x3.trans x4) fun x h => by omega
  have c2 : Touched (fun x => b.toNat + 56 ≤ x ∧ x < b.toNat + 104) s1 s4 := widen (x2.trans c3) fun x h => by omega
  have all : Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 104) s0 s4 := widen (x1.trans c2) fun x h => by omega
  exact ⟨⟨g1.keep c2 (by omega) (fun x h => by omega), g2.keep c3 (by omega) (fun x h => by omega),
    g3.keep x4 (by omega) (fun x h => by omega), g4⟩, all⟩

/-- The four accounts that the library's transfer notes next. -/
theorem quad_infos {b p1 p2 p3 p4 : UInt64} {v1 v2 v3 v4 : Unit} {s0 s1 s2 s3 s4 : SvmState} (w : b.toNat + 344 < 2 ^ 64)
    (i1 : writeAccountInfo (b + 104) p1 s0 = .ok v1 s1) (i2 : writeAccountInfo (b + 160) p2 s1 = .ok v2 s2)
    (i3 : writeAccountInfo (b + 216) p3 s2 = .ok v3 s3) (i4 : writeAccountInfo (b + 272) p4 s3 = .ok v4 s4) :
    (s4.readU64 (b + 104 + 8) = p1 + 72 ∧ s4.readU64 (b + 160 + 8) = p2 + 72 ∧ s4.readU64 (b + 216 + 8) = p3 + 72 ∧ s4.readU64 (b + 272 + 8) = p4 + 72) ∧
      Touched (fun x => b.toNat + 104 ≤ x ∧ x < b.toNat + 328) s0 s4 := by
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have e104 : (b + 104).toNat = b.toNat + 104 := ad 104 (by decide)
  have e160 : (b + 160).toNat = b.toNat + 160 := ad 160 (by decide)
  have e216 : (b + 216).toNat = b.toNat + 216 := ad 216 (by decide)
  have e272 : (b + 272).toNat = b.toNat + 272 := ad 272 (by decide)
  have d1 : (b + 104 + 8).toNat = b.toNat + 112 := by
    rw [UInt64.add_assoc, show (104 : UInt64) + 8 = 112 from rfl]; exact ad 112 (by decide)
  have d2 : (b + 160 + 8).toNat = b.toNat + 168 := by
    rw [UInt64.add_assoc, show (160 : UInt64) + 8 = 168 from rfl]; exact ad 168 (by decide)
  have d3 : (b + 216 + 8).toNat = b.toNat + 224 := by
    rw [UInt64.add_assoc, show (216 : UInt64) + 8 = 224 from rfl]; exact ad 224 (by decide)
  obtain ⟨f1, y1⟩ := info_ok i1 (by omega)
  obtain ⟨f2, y2⟩ := info_ok i2 (by omega)
  obtain ⟨f3, y3⟩ := info_ok i3 (by omega)
  obtain ⟨f4, y4⟩ := info_ok i4 (by omega)
  have y1 := y1.touched; have y2 := y2.touched; have y3 := y3.touched; have y4 := y4.touched
  rw [e104] at y1; rw [e160] at y2; rw [e216] at y3; rw [e272] at y4
  have c3 : Touched (fun x => b.toNat + 216 ≤ x ∧ x < b.toNat + 328) s2 s4 := widen (y3.trans y4) fun x h => by omega
  have c2 : Touched (fun x => b.toNat + 160 ≤ x ∧ x < b.toNat + 328) s1 s4 := widen (y2.trans c3) fun x h => by omega
  have all : Touched (fun x => b.toNat + 104 ≤ x ∧ x < b.toNat + 328) s0 s4 := widen (y1.trans c2) fun x h => by omega
  exact ⟨⟨c2.word f1 (by omega) (fun x h => by omega), c3.word f2 (by omega) (fun x h => by omega),
    y4.word f3 (by omega) (fun x h => by omega), f4⟩, all⟩

/-- The four accounts of a transfer, noted as the library's transfer does it: all entries first, then all accounts. -/
theorem quad_laid {b : UInt64} {c : Transfer} {v1 v2 v3 v4 v5 v6 v7 v8 : Unit} {s0 s1 s2 s3 s4 s5 s6 s7 s8 : SvmState} (w : b.toNat + 344 < 2 ^ 64)
    (m1 : writeMeta (b + 40) c.source 1 0 s0 = .ok v1 s1) (m2 : writeMeta (b + 40 + 16) c.mint 0 0 s1 = .ok v2 s2)
    (m3 : writeMeta (b + 40 + 32) c.dest 1 0 s2 = .ok v3 s3) (m4 : writeMeta (b + 40 + 48) c.signer 0 1 s3 = .ok v4 s4)
    (i1 : writeAccountInfo (b + 104) c.source s4 = .ok v5 s5) (i2 : writeAccountInfo (b + 104 + 56) c.mint s5 = .ok v6 s6)
    (i3 : writeAccountInfo (b + 104 + 112) c.dest s6 = .ok v7 s7) (i4 : writeAccountInfo (b + 104 + 168) c.signer s7 = .ok v8 s8) :
    Laid s8 b c ∧ Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + 328) s0 s8 := by
  have q16 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc, show (40 : UInt64) + 16 = 56 from rfl]
  have q32 : b + 40 + 32 = b + 72 := by rw [UInt64.add_assoc, show (40 : UInt64) + 32 = 72 from rfl]
  have q48 : b + 40 + 48 = b + 88 := by rw [UInt64.add_assoc, show (40 : UInt64) + 48 = 88 from rfl]
  have r56 : b + 104 + 56 = b + 160 := by rw [UInt64.add_assoc, show (104 : UInt64) + 56 = 160 from rfl]
  have r112 : b + 104 + 112 = b + 216 := by rw [UInt64.add_assoc, show (104 : UInt64) + 112 = 216 from rfl]
  have r168 : b + 104 + 168 = b + 272 := by rw [UInt64.add_assoc, show (104 : UInt64) + 168 = 272 from rfl]
  rw [q16] at m2; rw [q32] at m3; rw [q48] at m4; rw [r56] at i2; rw [r112] at i3; rw [r168] at i4
  obtain ⟨⟨g1, g2, g3, g4⟩, x⟩ := quad_entries w m1 m2 m3 m4
  obtain ⟨⟨f1, f2, f3, f4⟩, y⟩ := quad_infos w i1 i2 i3 i4
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have e40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have e56 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
  have e72 : (b + 72).toNat = b.toNat + 72 := ad 72 (by decide)
  have e88 : (b + 88).toNat = b.toNat + 88 := ad 88 (by decide)
  refine ⟨⟨⟨g1.keep y (by omega) (fun x h => by omega), g2.keep y (by omega) (fun x h => by omega), g3.keep y (by omega) (fun x h => by omega),
    g4.keep y (by omega) (fun x h => by omega)⟩, f1, f2, f3, f4⟩, widen (x.trans y) fun x h => by omega⟩

/-- One call to another program, made after writes below the accounts, leaves what `Leaves` says. -/
theorem call_leaves {s u t : SvmState} {j : Nat} {ix infos n seeds q program : UInt64} {key : Pubkey} {A W : UInt64 → Prop} (use : Uses j s u)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (call : sysInvokeSignedC ix infos n seeds q u = .ok 0 t) (handler : t.cpiHandler = s.cpiHandler)
    (hp : (callOf u ix infos n seeds q).progKeyPtr = program + 8) (near : Near s program) (other : readPubkey s (program + 8) ≠ key)
    (keys : AddressesKept s A) (wide : ∀ x, W x → Listing (fun y => Aside y x) (callOf u ix infos n seeds q))
    (named : ∀ x, A x → Account x → Listing (fun y => Aside y x) (callOf u ix infos n seeds q)) : Leaves s t key A W := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hu : u.cpiHandler = s.cpiHandler := (call_handler call).symm.trans handler
  have n1 := near.1; have n2 := near.2
  have e8 : (program + 8).toNat = program.toNat + 8 := plus (by simp; omega)
  refine ⟨handler, fun x ax w sh own => ?_, fun x m ax => ?_⟩
  · have x1 := ax.1; have x2 := ax.2
    have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
    have before : Kept x s u := ⟨fun a ha => use.mem a (by have := ha.1; omega), hu⟩
    refine before.trans (call_shields call (sh.of hu) ?_ ?_ (wide x w))
    · exact (use.key (by omega) (by omega)).trans own
    · rw [hp, use.key (p := program + 8) (by omega) (by omega)]
      exact other
  · have x1 := ax.1; have x2 := ax.2
    have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun a la r => (call_same call ((keys.of hu) _ _ x m (by omega) (by omega)
      (passed_run call (named x m ax) fun _ z => z) a (by omega) (by omega))).trans (use.mem a (by omega))

/-- **A transfer of the Token program, signed by a signer of the instruction.** It is one call. `M` is what is to be said
    of the memory with which the call is made. -/
theorem token_runs {token source mint dest authority amount : UInt64} {s : SvmState} {M : (UInt64 → UInt8) → Prop}
    (room : 376 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (a : Account source ∧ Account mint ∧ Account dest ∧ Account authority) (holds : ∀ u, Uses 376 s u → M u.mem) :
    Runs [fun m inv => Asks ⟨token, source, mint, dest, authority, amount⟩ m inv ∧ M m]
      (fun t => Ran 376 s t ∧ (t.cpiHandler = s.cpiHandler → ∀ (key : Pubkey) (A W : UInt64 → Prop), Near s token →
        readPubkey s (token + 8) ≠ key → AddressesKept s A → (∀ x, W x → ∀ y ∈ [source, mint, dest, authority], Aside y x) →
          (∀ x, A x → Account x → ∀ y ∈ [source, mint, dest, authority], Aside y x) → Leaves s t key A W) ∧
        (t.cpiHandler = s.cpiHandler → Spares s [source, mint, dest, authority] t [Asks ⟨token, source, mint, dest, authority, amount⟩]))
      (tokenTransferChecked token source mint dest authority amount 6) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold tokenTransferChecked
  refine .next fun p s0 al => .next fun _ s1 k1 => .next fun _ s2 k2 => .next fun _ s3 k3 => .next fun _ s4 k4 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (32 : UInt64).toNat = 32 := rfl
  have ap (o : UInt64) (l : o.toNat ≤ 32) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have p8 : (p + 8).toNat = p.toNat + 8 := ap 8 (by decide)
  have p16 : (p + 16).toNat = p.toNat + 16 := ap 16 (by decide)
  have p24 : (p + 24).toNat = p.toNat + 24 := ap 24 (by decide)
  obtain rfl := store64_ok.mp k1
  obtain rfl := store64_ok.mp k2
  obtain rfl := store64_ok.mp k3
  obtain rfl := store64_ok.mp k4
  rw [UInt64.add_zero]
  have w1 := wrote64 s0 (p := p) (v := source) (by omega)
  have w2 := wrote64 (s0.writeU64 p source) (p := p + 8) (v := mint) (by omega)
  have w3 := wrote64 ((s0.writeU64 p source).writeU64 (p + 8) mint) (p := p + 16) (v := dest) (by omega)
  have w4 := wrote64 (((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest) (p := p + 24) (v := authority) (by omega)
  have r1 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 p = source :=
    (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans ((w2.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)))
  have r2 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 (p + 8) = mint :=
    (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..))
  have r3 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 (p + 16) = dest :=
    (w4.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have r4 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).readU64 (p + 24) = authority :=
    SvmState.readU64_writeU64_same ..
  have noted : Uses 32 s ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority) := by
    have j := ((w1.touched.trans w2.touched).trans w3.touched).trans w4.touched
    exact ⟨fun x k => (j.mem x (by omega)).trans (us.mem x k), by rw [j.sp]; exact us.low, by rw [j.sp]; exact us.room, j.calls.trans us.calls⟩
  have sp4 : ((((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority).stackSp = p :=
    w4.sp.trans (w3.sp.trans (w2.sp.trans (w1.sp.trans sp)))
  generalize (((s0.writeU64 p source).writeU64 (p + 8) mint).writeU64 (p + 16) dest).writeU64 (p + 24) authority = v at r1 r2 r3 r4 noted sp4 ⊢
  change Runs _ _ (transferBody token p amount 6 0) v
  unfold transferBody
  refine .next fun a1 _ l1 => ?_
  obtain ⟨q1, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  rw [UInt64.add_zero, r1] at q1
  subst q1
  refine .next fun a2 _ l2 => ?_
  obtain ⟨q2, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  rw [r2] at q2
  subst q2
  refine .next fun a3 _ l3 => ?_
  obtain ⟨q3, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  rw [r3] at q3
  subst q3
  refine .next fun a4 _ l4 => ?_
  obtain ⟨q4, q⟩ := load64_ok.mp l4
  obtain rfl := q.symm
  rw [r4] at q4
  subst q4
  refine .next fun b t0 al2 => ?_
  obtain ⟨e2, spb, us2⟩ := alloc_ok al2 (by decide) (by rw [sp4]; simp; omega)
  rw [sp4] at e2
  have n2 : (344 : UInt64).toNat = 344 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b328 : (b + 328).toNat = b.toNat + 328 := ad 328 (by decide)
  have q1' : b + 328 + 1 = b + 329 := by rw [UInt64.add_assoc]; rfl
  have q9' : b + 328 + 9 = b + 337 := by rw [UInt64.add_assoc]; rfl
  have b329 : (b + 329).toNat = b.toNat + 329 := ad 329 (by decide)
  have b337 : (b + 337).toNat = b.toNat + 337 := ad 337 (by decide)
  refine .next fun _ t1 d1 => .next fun _ t2 d2 => .next fun _ t3 d3 => ?_
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  obtain rfl := store8_ok.mp d3
  rw [UInt64.add_zero, q1', q9']
  have z1 := wrote8 t0 (p := b + 328) (v := 12)
  have z2 := wrote64 (t0.writeU8 (b + 328) 12) (p := b + 329) (v := amount) (by omega)
  have z3 := wrote8 ((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount) (p := b + 337) (v := 6)
  have o0 : (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6).mem (b + 328) = 12 :=
    (z3.mem _ (by omega)).trans ((z2.mem _ (by omega)).trans (by simp [SvmState.writeU8]))
  have a0 : (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6).readU64 (b + 329) = amount :=
    (z3.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have c0 : (((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6).mem (b + 337) = 6 := by
    simp [SvmState.writeU8]
  have t00 := (z1.touched.trans z2.touched).trans z3.touched
  generalize ((t0.writeU8 (b + 328) 12).writeU64 (b + 329) amount).writeU8 (b + 337) 6 = data at o0 a0 c0 t00 ⊢
  refine .next fun _ _ m1 => .next fun _ _ m2 => .next fun _ _ m3 => .next fun _ _ m4 => .next fun _ _ i1 => .next fun _ _ i2 => .next fun _ _ i3 => .next fun _ _ i4 => .next fun _ u hd => ?_
  obtain ⟨l8, x8⟩ := quad_laid (c := ⟨token, a1, a2, a3, a4, amount⟩) (b := b) (by omega) m1 m2 m3 m4 i1 i2 i3 i4
  obtain ⟨head, z⟩ := head_ok hd (by omega)
  have z := z.touched
  have after := x8.trans z
  have all := t00.trans after
  have use : Uses 376 s u := by
    refine ⟨fun x k => (all.mem x (by omega)).trans ((us2.mem x (by rw [sp4]; omega)).trans (noted.mem x k)), ?_, ?_, ?_⟩
    · rw [all.sp, spb]; omega
    · rw [all.sp, spb]; omega
    · exact all.calls.trans (us2.calls.trans noted.calls)
  have dat : u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6 := by
    refine ⟨(after.mem _ (by omega)).trans o0, ?_, ?_⟩
    · rw [q1']; exact after.word a0 (by omega) (fun x h => by omega)
    · rw [q9']; exact (after.mem _ (by omega)).trans c0
  obtain ⟨ask, listed, far⟩ := (l8.keep z (by omega) (fun x h => by omega)).send (seeds := 0) (k := 0) head dat (by omega) a
  refine ⟨.call ⟨ask, holds u use⟩ (fun rc t _ n => ⟨quiet _ _, rc, t, by rw [beq_false_of_ne n]; rfl⟩) fun _ _ _ _ => .quiet (quiet _ _), ?_⟩
  intro _ t run
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z', rfl⟩ := require_ok.mp z0
  obtain ⟨-, spc⟩ := call_recorded call (eq_of_beq z')
  refine ⟨⟨fun x k l => (far _ _ x call (by omega) l).trans (use.mem x k), by rw [spc]; exact use.low, by rw [spc]; exact use.room⟩,
    fun handler key A W near other keys wide named => ?_, fun handler => ?_⟩
  · obtain rfl : rc = 0 := eq_of_beq z'
    exact call_leaves use top call handler ask.1 near other keys (fun x w => listed.mono (wide x w))
      (fun x m ax => listed.mono (named x m ax))
  · intro x ax alone apart a p q
    have hu : u.cpiHandler = s.cpiHandler := (call_handler call).symm.trans handler
    have far := ax.1
    exact (call_same call (by rw [hu]; exact alone _ List.mem_cons_self _ _ ask (passed_run call listed apart) a p q)).trans (use.mem a (by omega))

/-! ### The block in which a request is put together -/

/-- The block at `ask` holds these words at these offsets. -/
def Has (u : SvmState) (ask : UInt64) (l : List (UInt64 × UInt64)) : Prop := ∀ p ∈ l, p.1.toNat ≤ 144 ∧ u.readU64 (ask + p.1) = p.2

theorem Has.nil (u : SvmState) (ask : UInt64) : Has u ask [] := fun _ h => nomatch h

theorem Has.put {t : SvmState} {ask off v : UInt64} {l : List (UInt64 × UInt64)} (h : Has t ask l) (w : ask.toNat + 152 < 2 ^ 64)
    (o : off.toNat ≤ 144) (apart : ∀ p ∈ l, p.1.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ p.1.toNat) :
    Has (t.writeU64 (ask + off) v) ask ((off, v) :: l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨o, SvmState.readU64_writeU64_same ..⟩
  obtain ⟨b, e⟩ := h p hp
  have eo : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
  have ep : (ask + p.1).toNat = ask.toNat + p.1.toNat := plus (by omega)
  have := apart p hp
  exact ⟨b, ((wrote64 t (p := ask + off) (v := v) (by omega)).r64 (by omega) (by omega)).trans e⟩

theorem Has.keep {t u : SvmState} {ask : UInt64} {l : List (UInt64 × UInt64)} (h : Has t ask l) (w : ask.toNat + 152 < 2 ^ 64)
    (same : ∀ x : UInt64, ask.toNat ≤ x.toNat → x.toNat < ask.toNat + 152 → u.mem x = t.mem x) : Has u ask l := by
  intro p hp
  obtain ⟨b, e⟩ := h p hp
  have ep : (ask + p.1).toNat = ask.toNat + p.1.toNat := plus (by omega)
  exact ⟨b, (read64_same (by omega) fun x a c => same x (by omega) (by omega)).trans e⟩

theorem Has.get {u : SvmState} {ask off v : UInt64} {l : List (UInt64 × UInt64)} (h : Has u ask l) (m : (off, v) ∈ l) : u.readU64 (ask + off) = v :=
  (h _ m).2

/-- A u32 is the lower half of the word it stands in. -/
theorem half (s : SvmState) (p : UInt64) : s.readU32 p = (s.readU64 p).toUInt32 := (SvmState.u32_or_shl32_toUInt32 _ _).symm

/-! ### The checks of a request -/

theorem active_ok {m : UInt64} {s t : SvmState} (h : marketStatus m s = .ok 0 t) :
    readPubkey s (m + 40) = coreProgram ∧ s.readU8 (m + 88 + Mkt.status) = 0 := by
  unfold marketStatus ownedByCore at h
  obtain ⟨b, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := is_ok.mp h1
  subst u
  by_cases own : readPubkey s (AccountView.ownerPtr m) = coreProgram
  case neg =>
    have e : (!decide (readPubkey s (AccountView.ownerPtr m) = coreProgram)) = true := by rw [decide_eq_false own]; rfl
    rw [ite_eq_left e] at h
    exact absurd (pure_ok.mp h).1 (by decide)
  refine ⟨own, ?_⟩
  have e : ¬ (!decide (readPubkey s (AccountView.ownerPtr m) = coreProgram)) = true := by rw [decide_eq_true own]; decide
  rw [ite_eq_right e] at h
  obtain ⟨len, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, k⟩ := len_ok.mp h1
  subst u
  by_cases c1 : len < 4
  · rw [ite_eq_left c1] at h; exact absurd (pure_ok.mp h).1 (by decide)
  rw [ite_eq_right c1] at h
  obtain ⟨magic, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, k⟩ := load32_ok.mp h1
  subst u
  by_cases c2 : (magic == closedMagic) = true
  · rw [ite_eq_left c2] at h; exact absurd (pure_ok.mp h).1 (by decide)
  rw [ite_eq_right c2] at h
  by_cases c3 : (magic != marketMagic || len != marketSize) = true
  · rw [ite_eq_left c3] at h; exact absurd (pure_ok.mp h).1 (by decide)
  rw [ite_eq_right c3] at h
  obtain ⟨st, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load8_ok.mp h1
  subst u
  obtain ⟨z, -⟩ := pure_ok.mp h
  split at z
  · exact absurd z (by decide)
  exact UInt8.toUInt64_inj.mp z.symm

theorem quoteAccount_ok {a owner : UInt64} {s t : SvmState} (h : quoteAccountOf a owner s = .ok true t) :
    t = s ∧ readPubkey s (a + 40) = tokenProgram ∧ s.readU64 (a + 80) = tokenSize ∧ readPubkey s (a + 88) = quoteMint ∧
      readPubkey s (a + 88 + Tok.owner) = readPubkey s owner := by
  unfold quoteAccountOf at h
  obtain ⟨b, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := is_ok.mp h1
  subst u
  by_cases own : readPubkey s (AccountView.ownerPtr a) = tokenProgram
  case neg =>
    rw [ite_eq_left (by rw [decide_eq_false own]; rfl)] at h
    exact absurd (pure_ok.mp h).1 (by decide)
  rw [ite_eq_right (by rw [decide_eq_true own]; decide)] at h
  obtain ⟨len, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := len_ok.mp h1
  subst u
  by_cases c : (s.readU64 (a + 80) != tokenSize) = true
  · rw [ite_eq_left c] at h; exact absurd (pure_ok.mp h).1 (by decide)
  rw [ite_eq_right c] at h
  obtain ⟨b, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := is_ok.mp h1
  subst u
  by_cases mint : readPubkey s (AccountView.dataPtr a) = quoteMint
  case neg =>
    rw [ite_eq_left (by rw [decide_eq_false mint]; rfl)] at h
    exact absurd (pure_ok.mp h).1 (by decide)
  rw [ite_eq_right (by rw [decide_eq_true mint]; decide)] at h
  obtain ⟨b, u, h1, h⟩ := bind_ok.mp h
  have k := init_ok h1
  subst u
  by_cases c2 : (!b) = true
  · rw [ite_eq_left c2] at h; exact absurd (pure_ok.mp h).1 (by decide)
  rw [ite_eq_right c2] at h
  obtain ⟨z, rfl⟩ := (pubkeyEq_ok_iff ..).mp h
  exact ⟨rfl, own, by simpa using c, mint, of_decide_eq_true z.symm⟩

theorem undelegated_ok {a : UInt64} {s t : SvmState} (h : undelegated a s = .ok true t) :
    t = s ∧ s.readU32 (a + 88 + Tok.delegate) = 0 ∧ s.readU32 (a + 88 + Tok.closeAuthority) = 0 := by
  steps [undelegated] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, z⟩ := h
  rename_i w
  have y := Eq.symm w
  rw [Bool.and_eq_true] at y
  exact ⟨rfl, eq_of_beq y.1, eq_of_beq y.2⟩

theorem absent_ok {a : UInt64} {s t : SvmState} (h : absent a s = .ok true t) :
    t = s ∧ s.readU64 (a + 80) = 0 ∧ readPubkey s (a + 40) = ⟨0, 0, 0, 0⟩ := by
  unfold absent systemKey at h
  obtain ⟨len, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := len_ok.mp h1
  subst u
  obtain ⟨b, u, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := is_ok.mp h1
  subst u
  obtain ⟨z, rfl⟩ := pure_ok.mp h
  have z := z.symm
  rw [Bool.and_eq_true] at z
  exact ⟨rfl, eq_of_beq z.1, of_decide_eq_true z.2⟩

/-! ### The block, the address and the clock -/

theorem time_uses {ask : UInt64} {u : Unit} {k : Nat} {s t t' : SvmState} (h : askTime ask t = .ok u t') (used : Uses k s t)
    (room : 40 ≤ t.stackSp.toNat) (above : ask.toNat + 144 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    Uses (k + 40) s t' ∧ t'.stackSp.toNat ≤ t.stackSp.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [askTime, readClock] at h
  obtain ⟨c, v, al, w1, ⟨rc, w2, clock, -, -, rfl⟩, rfl⟩ := h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (40 : UInt64).toNat = 40 := rfl
  have q := used.low
  have wc := clock_wrote clock (by omega)
  have e128 : (ask + Ask.slot).toNat = ask.toNat + 128 := plus (n := 128) (by simp; omega)
  have e136 : (ask + Ask.time).toNat = ask.toNat + 136 := plus (n := 136) (by simp; omega)
  have a := (used.trans us).wrote wc (by omega)
  rw [n] at a
  have x1 := wrote64 w1 (p := ask + Ask.slot) (v := w1.readU64 c) (by omega)
  have x2 := wrote64 (w1.writeU64 (ask + Ask.slot) (w1.readU64 c)) (p := ask + Ask.time)
    (v := (w1.writeU64 (ask + Ask.slot) (w1.readU64 c)).readU64 (c + 32)) (by omega)
  exact ⟨(a.wrote x1 (by omega)).wrote x2 (by omega), by rw [x2.sp, x1.sp, wc.sp]; exact us.low⟩

theorem request_free {ask : UInt64} {u : Unit} {t t' : SvmState} (h : checkNewRequest ask t = .ok u t') (room : 232 ≤ t.stackSp.toNat)
    (above : t.stackSp.toNat ≤ ask.toNat) (w : ask.toNat + 152 < ACC_MEM_LO.toNat)
    (a : Account (t.readU64 (ask + 16))) :
    (∃ v b, t' = v.writeU64 (ask + 120) b ∧ Uses 232 t v) ∧ t.readU64 (t.readU64 (ask + 16) + 80) = 0 ∧
      readPubkey t (t.readU64 (ask + 16) + 40) = ⟨0, 0, 0, 0⟩ := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [checkNewRequest, requestSeeds, canonicalBump] at h
  obtain ⟨p, v0, al, x1, v1, ⟨x2, v2, h1, x3, v3, h2, h3⟩, bump, v4, ⟨x4, v5, find, -, -, rfl, rfl⟩, ok, v6, free, rfl, rfl⟩ := h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have pw : p.toNat + 232 < 2 ^ 64 := by omega
  have wr : Wrote p.toNat 232 v0 v4 :=
    (((in32 (by decide) pw).also (start_wrote h1 (by decide) pw)).also ((part_in h2 (by decide) pw).also (part_in h3 (by decide) pw))).also
      (find_wrote find (by decide) pw)
  have use : Uses 232 t v4 := by
    have a := us.wrote wr (by omega)
    rwa [n] at a
  have r16 : (ask + 16).toNat = ask.toNat + 16 := plus (by simp; omega)
  have asked : v0.readU64 (ask + Ask.request) = t.readU64 (ask + 16) := us.r64 (by change _ ≤ (ask + 16).toNat; omega) (by change (ask + 16).toNat + 8 ≤ _; omega)
  rw [asked] at free
  obtain ⟨rfl, len, owner⟩ := absent_ok free
  have a1 := a.1; have a2 := a.2
  have e80 : (t.readU64 (ask + 16) + 80).toNat = (t.readU64 (ask + 16)).toNat + 80 := plus (by simp; omega)
  have e40 : (t.readU64 (ask + 16) + 40).toNat = (t.readU64 (ask + 16)).toNat + 40 := plus (by simp; omega)
  exact ⟨⟨_, _, rfl, use⟩, (use.r64 (by omega) (by omega)).symm.trans len, (use.key (by omega) (by omega)).symm.trans owner⟩

/-! ### The record of a request: the account, then the fields -/

instance (s p u : UInt64) (n : UInt32) : Silent (requestSeeds s p u n) := by silent [requestSeeds]

/-- **The request account.** The orders that create it, with the words that the block holds. -/
theorem request_created {ask : UInt64} {t : SvmState} {key : Pubkey} {A W : UInt64 → Prop} {user system request program fund : UInt64}
    (room : 712 ≤ t.stackSp.toNat) (above : t.stackSp.toNat ≤ ask.toNat) (w : ask.toNat + 152 < ACC_MEM_LO.toNat)
    (fu : t.readU64 (ask + Ask.user) = user) (fs : t.readU64 (ask + Ask.system) = system) (fr : t.readU64 (ask + Ask.request) = request)
    (fp : t.readU64 (ask + Ask.program) = program) (ff : t.readU64 (ask + Ask.fund) = fund)
    (au : Account user) (ay : Account system) (ar : Account request) (own : Account (program - 8))
    (other : readPubkey t (system + 8) ≠ key) (keys : AddressesKept t A) (asys : A system) (aown : A (program - 8))
    (wide : ∀ x, W x → Aside user x ∧ Aside request x) (named : ∀ x, A x → Account x → Aside user x ∧ Aside request x) :
    Runs (creation system user request (t.readU64 (request + 72)) fund requestSize (readPubkey t program))
      (fun v => Ran 712 t v ∧ Leaves t v key A W ∧
        Spares t [user, request] v (creation system user request (t.readU64 (request + 72)) fund requestSize (readPubkey t program)))
      (createRequest ask) t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have o1 := own.1; have o2 := own.2
  have pw : program.toNat = (program - 8).toNat + 8 := by
    have h : (program - 8 + 8).toNat = (program - 8).toNat + 8 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  unfold createRequest requestSeeds recordSigner
  simp only [bind_next]
  refine .next fun p v0 al => .next fun x1 v1 h1 => .next fun x2 v2 h2 => .next fun x3 v3 h3 => .next fun x4 v4 h4 => .next fun x5 v5 h5 =>
    .next fun x6 v6 h6 => .next fun x7 v7 h7 => .next fun x8 v8 h8 => .next fun x9 v9 h9 => .next fun x10 v10 h10 => .next fun x11 v11 h11 =>
    .next fun x12 v12 h12 => .next fun x13 v13 h13 => .next fun x14 v14 h14 => .next fun x15 v15 h15 => .next fun x16 v16 h16 => .next fun x17 v17 h17 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by change 232 ≤ _; omega)
  have hs : v17.cpiHandler = t.cpiHandler := by
    have a0 := handler_ok al
    have a1 := (load64_ok.mp h1).2; have a2 := (load64_ok.mp h2).2; have a3 := (load64_ok.mp h3).2; have a4 := (load64_ok.mp h4).2
    have a5 := (load32_ok.mp h5).2; have a10 := (load64_ok.mp h10).2; have a15 := (pure_ok.mp h15).2; have a16 := (load64_ok.mp h16).2
    have a17 := (load64_ok.mp h17).2
    rw [a17, a16, a15, handler_ok h14, handler_ok h13, handler_ok h12, handler_ok h11, a10, handler_ok h9, handler_ok h8, handler_ok h7,
      handler_ok h6, a5, a4, a3, a2, a1, a0]
  have n : recordBlock.toNat = 232 := rfl
  have pw : p.toNat + 232 < 2 ^ 64 := by omega
  obtain ⟨c1, rfl⟩ := load64_ok.mp h1
  obtain ⟨c2, rfl⟩ := load64_ok.mp h2
  obtain ⟨c3, rfl⟩ := load64_ok.mp h3
  obtain ⟨c4, rfl⟩ := load64_ok.mp h4
  obtain ⟨-, rfl⟩ := load32_ok.mp h5
  obtain ⟨c10, rfl⟩ := load64_ok.mp h10
  obtain ⟨c15, rfl⟩ := pure_ok.mp h15
  obtain ⟨c16, rfl⟩ := load64_ok.mp h16
  obtain ⟨c17, rfl⟩ := load64_ok.mp h17
  obtain rfl := store32_ok.mp h6
  have w6 : Wrote p.toNat 232 v5 (v5.writeU32 (p + 216) x5) := in32 (by decide) pw
  have w9 := ((w6.also (start_wrote h7 (by decide) pw)).also (part_in h8 (by decide) pw)).also (part_in h9 (by decide) pw)
  obtain rfl := store8_ok.mp h11
  have w11 : Wrote p.toNat 232 v5 (v10.writeU8 (p + 4) x10.toUInt8) := w9.also (in8 (by decide) pw)
  have w12 := w11.also (part_in h12 (by decide) pw)
  obtain rfl := store64_ok.mp h13
  obtain rfl := store64_ok.mp h14
  have w14 : Wrote p.toNat 232 v5 ((v12.writeU64 (p + 160) (p + 32)).writeU64 (p + 168) (4 + 1)) :=
    (w12.also (in64 (by decide) pw)).also (in64 (by decide) pw)
  have use : Uses 232 t ((v12.writeU64 (p + 160) (p + 32)).writeU64 (p + 168) (4 + 1)) := by
    have a := us.wrote w14 (by omega)
    rwa [n] at a
  generalize (v12.writeU64 (p + 160) (p + 32)).writeU64 (p + 168) (4 + 1) = v at use c16 c17 hs ⊢
  have word (o : UInt64) (l : o.toNat ≤ 144) : v.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact use.r64 (by omega) (by omega)
  have word0 (o : UInt64) (l : o.toNat ≤ 144) : v5.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact us.r64 (by omega) (by omega)
  have hv : v.cpiHandler = t.cpiHandler := hs
  have q := use.room; have q' := use.low
  have user_v : x1 = user := c1.trans ((word0 Ask.user (by decide)).trans fu)
  have request_v : x2 = request := c2.trans ((word0 Ask.request (by decide)).trans fr)
  have system_v : x3 = system := c3.trans ((word0 Ask.system (by decide)).trans fs)
  have program_v : x16 = program := c16.trans ((word Ask.program (by decide)).trans fp)
  have fund_v : x17 = fund := c17.trans ((word Ask.fund (by decide)).trans ff)
  rw [user_v, request_v, system_v, program_v, fund_v]
  have r1 := ar.1; have r2 := ar.2; have y1 := ay.1; have y2 := ay.2
  have e72 : (request + 72).toNat = request.toNat + 72 := plus (by simp; omega)
  have e8 : (system + 8).toNat = system.toNat + 8 := plus (by simp; omega)
  have held : v.readU64 (request + 72) = t.readU64 (request + 72) := use.r64 (by omega) (by omega)
  have id : readPubkey v program = readPubkey t program := use.key (by omega) (by omega)
  have sk : readPubkey v (system + 8) ≠ key := by rw [use.key (p := system + 8) (by omega) (by omega)]; exact other
  have made := create_runs (payer := user) (system := system) (target := request) (program := program) (fund := fund) (size := requestSize)
    (seeds := x15) (s := v) (W := W) (by omega) (by omega) ay au ar own sk (keys.of hv) asys aown wide named
  rw [held, id] at made
  refine ⟨made.1, fun a z run => ?_⟩
  obtain ⟨r, l, k⟩ := made.2 a z run
  have all := use.ran.trans r
  have spared : Spares t [user, request] z (creation system user request (t.readU64 (request + 72)) fund requestSize (readPubkey t program)) := by
    intro x ax alone apart y p q
    have far := ax.1
    have alone' : LeftAlone v (creation system user request (t.readU64 (request + 72)) fund requestSize (readPubkey t program)) x :=
      fun c m i inv h b h1 h2 h3 => by rw [hv]; exact alone c m i inv h b h1 h2 h3
    exact (k x ax alone' apart y p q).trans (use.mem y (by omega))
  exact ⟨⟨all.mem, all.low, by have := all.room; omega⟩, (Leaves.stack use hv (by omega)).trans l, spared⟩

/-- The fields that the record of a request holds after `writeRequest`, at `r`, the data of the request account. -/
structure Written (v : SvmState) (r : UInt64) (bump kind flags : UInt8) (nonce lot : UInt32) (pool user quoteAcc shareAcc : Pubkey)
    (amount least forfeit : UInt64) : Prop where
  magic : v.readU64 r = requestMagic
  bump : v.readU8 (r + Req.bump) = bump
  kind : v.readU8 (r + Req.kind) = kind
  flags : v.readU8 (r + Req.flags) = flags
  nonce : v.readU32 (r + Req.nonce) = nonce
  pool : readPubkey v (r + Req.pool) = pool
  user : readPubkey v (r + Req.user) = user
  quoteAcc : readPubkey v (r + Req.quoteAcc) = quoteAcc
  shareAcc : readPubkey v (r + Req.shareAcc) = shareAcc
  amount : v.readU64 (r + Req.amount) = amount
  least : v.readU64 (r + Req.minOut) = least
  lot : v.readU32 (r + Req.lockLot) = lot
  forfeit : v.readU64 (r + Req.maxForfeit) = forfeit

/-- An account of the instruction that is the request account or does not overlap it. -/
def Beside (_s : SvmState) (x request : UInt64) : Prop := Account x ∧ (x = request ∨ LpFees.Apart x request)

def writeHead (ask r : UInt64) : SolanaM Unit := do
  storeU64 r 0 requestMagic
  storeU8 r Req.bump (← loadU64 ask Ask.bump).toUInt8
  storeU8 r Req.kind (← loadU64 ask Ask.kind).toUInt8
  storeU8 r Req.flags (← loadU64 ask Ask.flags).toUInt8
  storeU32 r Req.nonce (← loadU32 ask Ask.nonce)

theorem head_written {ask r : UInt64} {u : Unit} {t v : SvmState} (h : writeHead ask r t = .ok u v) (w : ask.toNat + 152 ≤ ACC_MEM_LO.toNat)
    (low : ACC_MEM_LO.toNat ≤ r.toNat) (high : r.toNat + 208 < 2 ^ 63) :
    (v.readU64 r = requestMagic ∧
      v.readU8 (r + Req.bump) = (t.readU64 (ask + Ask.bump)).toUInt8 ∧
      v.readU8 (r + Req.kind) = (t.readU64 (ask + Ask.kind)).toUInt8 ∧
      v.readU8 (r + Req.flags) = (t.readU64 (ask + Ask.flags)).toUInt8 ∧
      v.readU32 (r + Req.nonce) = t.readU32 (ask + Ask.nonce)) ∧
    Wrote (r.toNat + 0) 16 t v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have rb (o : UInt64) (l : o.toNat ≤ 208) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have out (o : UInt64) (l : o.toNat ≤ 144) {v : SvmState} {n : Nat} (f : Wrote r.toNat n t v) (hn : n ≤ 208) :
      v.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact f.r64 (by omega) (by omega)
  unfold writeHead at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp e
  try rw [UInt64.add_zero] at h
  try rw [UInt64.add_zero]
  have w1 := wrote64 t (p := r) (v := requestMagic) (by omega)
  have m1 : (t.writeU64 r requestMagic).readU64 r = requestMagic := SvmState.readU64_writeU64_same ..
  have f1 : Wrote r.toNat 8 t (t.writeU64 r requestMagic) := w1.wide (by omega) (by omega)
  generalize t.writeU64 r requestMagic = s1 at h w1 f1 m1
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l2 : s1.readU64 (ask + Ask.bump) = t.readU64 (ask + Ask.bump) := out Ask.bump (by decide) f1 (by omega)
  rw [l2] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q2 : (r + Req.bump).toNat = r.toNat + 8 := rb Req.bump (by decide)
  obtain rfl := store8_ok.mp e
  have w2 := wrote8 s1 (p := r + Req.bump) (v := (t.readU64 (ask + Ask.bump)).toUInt8)
  have m2 : (s1.writeU8 (r + Req.bump) (t.readU64 (ask + Ask.bump)).toUInt8).readU8 (r + Req.bump) = (t.readU64 (ask + Ask.bump)).toUInt8 := by simp [SvmState.readU8, SvmState.writeU8]
  rw [q2] at w2
  have f2 : Wrote r.toNat 9 t (s1.writeU8 (r + Req.bump) (t.readU64 (ask + Ask.bump)).toUInt8) :=
    (f1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))
  generalize s1.writeU8 (r + Req.bump) (t.readU64 (ask + Ask.bump)).toUInt8 = s2 at h w2 f2 m2
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l3 : s2.readU64 (ask + Ask.kind) = t.readU64 (ask + Ask.kind) := out Ask.kind (by decide) f2 (by omega)
  rw [l3] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q3 : (r + Req.kind).toNat = r.toNat + 9 := rb Req.kind (by decide)
  obtain rfl := store8_ok.mp e
  have w3 := wrote8 s2 (p := r + Req.kind) (v := (t.readU64 (ask + Ask.kind)).toUInt8)
  have m3 : (s2.writeU8 (r + Req.kind) (t.readU64 (ask + Ask.kind)).toUInt8).readU8 (r + Req.kind) = (t.readU64 (ask + Ask.kind)).toUInt8 := by simp [SvmState.readU8, SvmState.writeU8]
  rw [q3] at w3
  have f3 : Wrote r.toNat 10 t (s2.writeU8 (r + Req.kind) (t.readU64 (ask + Ask.kind)).toUInt8) :=
    (f2.wide (Nat.le_refl _) (by omega)).also (w3.wide (by omega) (by omega))
  generalize s2.writeU8 (r + Req.kind) (t.readU64 (ask + Ask.kind)).toUInt8 = s3 at h w3 f3 m3
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l4 : s3.readU64 (ask + Ask.flags) = t.readU64 (ask + Ask.flags) := out Ask.flags (by decide) f3 (by omega)
  rw [l4] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q4 : (r + Req.flags).toNat = r.toNat + 10 := rb Req.flags (by decide)
  obtain rfl := store8_ok.mp e
  have w4 := wrote8 s3 (p := r + Req.flags) (v := (t.readU64 (ask + Ask.flags)).toUInt8)
  have m4 : (s3.writeU8 (r + Req.flags) (t.readU64 (ask + Ask.flags)).toUInt8).readU8 (r + Req.flags) = (t.readU64 (ask + Ask.flags)).toUInt8 := by simp [SvmState.readU8, SvmState.writeU8]
  rw [q4] at w4
  have f4 : Wrote r.toNat 11 t (s3.writeU8 (r + Req.flags) (t.readU64 (ask + Ask.flags)).toUInt8) :=
    (f3.wide (Nat.le_refl _) (by omega)).also (w4.wide (by omega) (by omega))
  generalize s3.writeU8 (r + Req.flags) (t.readU64 (ask + Ask.flags)).toUInt8 = s4 at h w4 f4 m4
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load32_ok.mp e
  subst u1
  have l5 : s4.readU32 (ask + Ask.nonce) = t.readU32 (ask + Ask.nonce) := by
    rw [half, half, out Ask.nonce (by decide) f4 (by omega)]
  rw [l5] at h
  have q5 : (r + Req.nonce).toNat = r.toNat + 12 := rb Req.nonce (by decide)
  obtain rfl := store32_ok.mp h
  have w5 := wrote32 s4 (p := r + Req.nonce) (v := t.readU32 (ask + Ask.nonce)) (by omega)
  have m5 : (s4.writeU32 (r + Req.nonce) (t.readU32 (ask + Ask.nonce))).readU32 (r + Req.nonce) = t.readU32 (ask + Ask.nonce) := readU32_writeU32_same ..
  rw [q5] at w5
  have f5 : Wrote r.toNat 16 t (s4.writeU32 (r + Req.nonce) (t.readU32 (ask + Ask.nonce))) :=
    (f4.wide (Nat.le_refl _) (by omega)).also (w5.wide (by omega) (by omega))
  generalize s4.writeU32 (r + Req.nonce) (t.readU32 (ask + Ask.nonce)) = v at w5 f5 m5 ⊢
  have g5 : Wrote (r.toNat + 16) 0 v v := ⟨fun _ _ => rfl, rfl, rfl⟩
  have g4 : Wrote (r.toNat + 11) 5 s4 v := w5.wide (a := r.toNat + 11) (n := 5) (by omega) (by omega)
  have g3 : Wrote (r.toNat + 10) 6 s3 v := (w4.wide (a := r.toNat + 10) (n := 6) (by omega) (by omega)).also (g4.wide (by omega) (by omega))
  have g2 : Wrote (r.toNat + 9) 7 s2 v := (w3.wide (a := r.toNat + 9) (n := 7) (by omega) (by omega)).also (g3.wide (by omega) (by omega))
  have g1 : Wrote (r.toNat + 8) 8 s1 v := (w2.wide (a := r.toNat + 8) (n := 8) (by omega) (by omega)).also (g2.wide (by omega) (by omega))
  have c_magic : v.readU64 r = requestMagic := (g1.r64 (p := r) (Or.inl (by omega)) (by omega)).trans m1
  have c_bump : v.readU8 (r + Req.bump) = (t.readU64 (ask + Ask.bump)).toUInt8 := (g2.mem (r + Req.bump) (Or.inl (by have := rb Req.bump (by decide); have : (Req.bump).toNat = 8 := rfl; omega))).trans m2
  have c_kind : v.readU8 (r + Req.kind) = (t.readU64 (ask + Ask.kind)).toUInt8 := (g3.mem (r + Req.kind) (Or.inl (by have := rb Req.kind (by decide); have : (Req.kind).toNat = 9 := rfl; omega))).trans m3
  have c_flags : v.readU8 (r + Req.flags) = (t.readU64 (ask + Ask.flags)).toUInt8 := (g4.mem (r + Req.flags) (Or.inl (by have := rb Req.flags (by decide); have : (Req.flags).toNat = 10 := rfl; omega))).trans m4
  have c_nonce := m5
  exact ⟨⟨c_magic, c_bump, c_kind, c_flags, c_nonce⟩, f5.wide (by omega) (by omega)⟩

def writeKeys (ask r : UInt64) : SolanaM Unit := do
  pubkeyCopy (r + Req.pool) (AccountView.keyPtr (← loadU64 ask Ask.pool))
  pubkeyCopy (r + Req.user) (AccountView.keyPtr (← loadU64 ask Ask.user))
  pubkeyCopy (r + Req.quoteAcc) (AccountView.keyPtr (← loadU64 ask Ask.quoteAcc))
  pubkeyCopy (r + Req.shareAcc) (AccountView.keyPtr (← loadU64 ask Ask.shareAcc))

theorem keys_written {ask r : UInt64} {u : Unit} {t v : SvmState} (h : writeKeys ask r t = .ok u v) (w : ask.toNat + 152 ≤ ACC_MEM_LO.toNat)
    (low : ACC_MEM_LO.toNat ≤ r.toNat) (high : r.toNat + 208 < 2 ^ 63) {q : UInt64}
    (ap : Beside t (t.readU64 (ask + Ask.pool)) q) (au : Beside t (t.readU64 ask) q)
    (aq : Beside t (t.readU64 (ask + Ask.quoteAcc)) q) (ah : Beside t (t.readU64 (ask + Ask.shareAcc)) q) (er : q + 88 = r) :
    (readPubkey v (r + Req.pool) = readPubkey t (t.readU64 (ask + Ask.pool) + 8) ∧
      readPubkey v (r + Req.user) = readPubkey t (t.readU64 ask + 8) ∧
      readPubkey v (r + Req.quoteAcc) = readPubkey t (t.readU64 (ask + Ask.quoteAcc) + 8) ∧
      readPubkey v (r + Req.shareAcc) = readPubkey t (t.readU64 (ask + Ask.shareAcc) + 8)) ∧
    Wrote (r.toNat + 16) 128 t v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have rb (o : UInt64) (l : o.toNat ≤ 208) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have out (o : UInt64) (l : o.toNat ≤ 144) {v : SvmState} {n : Nat} (f : Wrote r.toNat n t v) (hn : n ≤ 208) :
      v.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact f.r64 (by omega) (by omega)
  have key {x : UInt64} (b : Beside t x q) (hq : q.toNat + 88 = r.toNat) {v : SvmState} {n : Nat} (f : Wrote r.toNat n t v) (hn : n ≤ 208) :
      readPubkey v (x + 8) = readPubkey t (x + 8) := by
    have x1 := b.1.1; have x2 := b.1.2
    have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    have far : x.toNat + 40 ≤ r.toNat ∨ r.toNat + 208 ≤ x.toNat + 8 := by
      rcases b.2 with e | e | e
      · rw [e]; omega
      · have : extent = 10328 := rfl
        omega
      · have : extent = 10328 := rfl
        omega
    exact key_same (by omega) fun y l h => f.mem y (by omega)
  have apart {x : UInt64} (b : Beside t x q) (hq : q.toNat + 88 = r.toNat) (o : UInt64) (l : 16 ≤ o.toNat) (l' : o.toNat + 32 ≤ 208) :
      (x + 8).toNat + 32 ≤ (r + o).toNat ∨ (r + o).toNat + 32 ≤ (x + 8).toNat := by
    have x1 := b.1.1; have x2 := b.1.2
    have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    rw [e8, rb o (by omega)]
    rcases b.2 with e | e | e
    · rw [e]; omega
    · have : extent = 10328 := rfl
      omega
    · have : extent = 10328 := rfl
      omega
  have hq : q.toNat + 88 = r.toNat := by
    have z : r.toNat = (q.toNat + 88) % 2 ^ 64 := by rw [← er, UInt64.toNat_add]; rfl
    have := q.toNat_lt
    omega
  unfold writeKeys at h
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q1 : (r + Req.pool).toNat = r.toNat + 16 := rb Req.pool (by decide)
  change pubkeyCopy (r + Req.pool) (t.readU64 (ask + Ask.pool) + 8) t = _ at e
  have b1 := ap.1.2; have c1 := ap.1.1
  have z1 : (t.readU64 (ask + Ask.pool) + 8).toNat = (t.readU64 (ask + Ask.pool)).toNat + 8 := plus (by simp; omega)
  obtain ⟨m1, w1⟩ := copy_ok e (by omega) (by omega) (apart ap (by omega) Req.pool (by decide) (by decide))
  rw [key ap (by omega) (show Wrote r.toNat 0 t t from ⟨fun _ _ => rfl, rfl, rfl⟩) (by omega)] at m1
  rw [q1] at w1
  have f1 : Wrote r.toNat 48 t (u1) := w1.wide (by omega) (by omega)
  generalize u1 = s1 at h w1 f1 m1
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l2 : s1.readU64 ask = t.readU64 ask := by
    have z := out 0 (by decide) f1 (by omega)
    rwa [UInt64.add_zero] at z
  try rw [show ask + Ask.user = ask from UInt64.add_zero ask] at h
  rw [l2] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q2 : (r + Req.user).toNat = r.toNat + 48 := rb Req.user (by decide)
  change pubkeyCopy (r + Req.user) (t.readU64 ask + 8) s1 = _ at e
  have b2 := au.1.2; have c2 := au.1.1
  have z2 : (t.readU64 ask + 8).toNat = (t.readU64 ask).toNat + 8 := plus (by simp; omega)
  obtain ⟨m2, w2⟩ := copy_ok e (by omega) (by omega) (apart au (by omega) Req.user (by decide) (by decide))
  rw [key au (by omega) f1 (by omega)] at m2
  rw [q2] at w2
  have f2 : Wrote r.toNat 80 t (u1) :=
    (f1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))
  generalize u1 = s2 at h w2 f2 m2
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l3 : s2.readU64 (ask + Ask.quoteAcc) = t.readU64 (ask + Ask.quoteAcc) := out Ask.quoteAcc (by decide) f2 (by omega)
  rw [l3] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q3 : (r + Req.quoteAcc).toNat = r.toNat + 80 := rb Req.quoteAcc (by decide)
  change pubkeyCopy (r + Req.quoteAcc) (t.readU64 (ask + Ask.quoteAcc) + 8) s2 = _ at e
  have b3 := aq.1.2; have c3 := aq.1.1
  have z3 : (t.readU64 (ask + Ask.quoteAcc) + 8).toNat = (t.readU64 (ask + Ask.quoteAcc)).toNat + 8 := plus (by simp; omega)
  obtain ⟨m3, w3⟩ := copy_ok e (by omega) (by omega) (apart aq (by omega) Req.quoteAcc (by decide) (by decide))
  rw [key aq (by omega) f2 (by omega)] at m3
  rw [q3] at w3
  have f3 : Wrote r.toNat 112 t (u1) :=
    (f2.wide (Nat.le_refl _) (by omega)).also (w3.wide (by omega) (by omega))
  generalize u1 = s3 at h w3 f3 m3
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l4 : s3.readU64 (ask + Ask.shareAcc) = t.readU64 (ask + Ask.shareAcc) := out Ask.shareAcc (by decide) f3 (by omega)
  rw [l4] at h
  have q4 : (r + Req.shareAcc).toNat = r.toNat + 112 := rb Req.shareAcc (by decide)
  change pubkeyCopy (r + Req.shareAcc) (t.readU64 (ask + Ask.shareAcc) + 8) s3 = _ at h
  have b4 := ah.1.2; have c4 := ah.1.1
  have z4 : (t.readU64 (ask + Ask.shareAcc) + 8).toNat = (t.readU64 (ask + Ask.shareAcc)).toNat + 8 := plus (by simp; omega)
  obtain ⟨m4, w4⟩ := copy_ok h (by omega) (by omega) (apart ah (by omega) Req.shareAcc (by decide) (by decide))
  rw [key ah (by omega) f3 (by omega)] at m4
  rw [q4] at w4
  have f4 : Wrote r.toNat 144 t (v) :=
    (f3.wide (Nat.le_refl _) (by omega)).also (w4.wide (by omega) (by omega))
  have g4 : Wrote (r.toNat + 144) 0 v v := ⟨fun _ _ => rfl, rfl, rfl⟩
  have g3 : Wrote (r.toNat + 112) 32 s3 v := w4.wide (a := r.toNat + 112) (n := 32) (by omega) (by omega)
  have g2 : Wrote (r.toNat + 80) 64 s2 v := (w3.wide (a := r.toNat + 80) (n := 64) (by omega) (by omega)).also (g3.wide (by omega) (by omega))
  have g1 : Wrote (r.toNat + 48) 96 s1 v := (w2.wide (a := r.toNat + 48) (n := 96) (by omega) (by omega)).also (g2.wide (by omega) (by omega))
  have c_pool : readPubkey v (r + Req.pool) = readPubkey t (t.readU64 (ask + Ask.pool) + 8) := (key_same (p := (r + Req.pool)) (by have := rb Req.pool (by decide); have : (Req.pool).toNat = 16 := rfl; omega) fun x a c => g1.mem x (Or.inl (by have := rb Req.pool (by decide); have : (Req.pool).toNat = 16 := rfl; omega))).trans m1
  have c_user : readPubkey v (r + Req.user) = readPubkey t (t.readU64 ask + 8) := (key_same (p := (r + Req.user)) (by have := rb Req.user (by decide); have : (Req.user).toNat = 48 := rfl; omega) fun x a c => g2.mem x (Or.inl (by have := rb Req.user (by decide); have : (Req.user).toNat = 48 := rfl; omega))).trans m2
  have c_quoteAcc : readPubkey v (r + Req.quoteAcc) = readPubkey t (t.readU64 (ask + Ask.quoteAcc) + 8) := (key_same (p := (r + Req.quoteAcc)) (by have := rb Req.quoteAcc (by decide); have : (Req.quoteAcc).toNat = 80 := rfl; omega) fun x a c => g3.mem x (Or.inl (by have := rb Req.quoteAcc (by decide); have : (Req.quoteAcc).toNat = 80 := rfl; omega))).trans m3
  have c_shareAcc := m4
  have z4 : Wrote (r.toNat + 144) 0 v v := g4
  have h1 : Wrote (r.toNat + 16) 128 t s1 := w1.wide (by omega) (by omega)
  exact ⟨⟨c_pool, c_user, c_quoteAcc, c_shareAcc⟩, h1.also (g1.wide (by omega) (by omega))⟩

def writeTail (ask r : UInt64) : SolanaM Unit := do
  storeU64 r Req.amount (← loadU64 ask Ask.amount)
  storeU64 r Req.minOut (← loadU64 ask Ask.minOut)
  storeU64 r Req.requestSlot (← loadU64 ask Ask.slot)
  storeU64 r Req.requestTime (← loadU64 ask Ask.time)
  storeU32 r Req.lockLot (← loadU32 ask Ask.lot)
  storeU64 r Req.maxForfeit (← loadU64 ask Ask.maxForfeit)

theorem tail_written {ask r : UInt64} {u : Unit} {t v : SvmState} (h : writeTail ask r t = .ok u v) (w : ask.toNat + 152 ≤ ACC_MEM_LO.toNat)
    (low : ACC_MEM_LO.toNat ≤ r.toNat) (high : r.toNat + 208 < 2 ^ 63) :
    (v.readU64 (r + Req.amount) = t.readU64 (ask + Ask.amount) ∧
      v.readU64 (r + Req.minOut) = t.readU64 (ask + Ask.minOut) ∧
      v.readU32 (r + Req.lockLot) = t.readU32 (ask + Ask.lot) ∧
      v.readU64 (r + Req.maxForfeit) = t.readU64 (ask + Ask.maxForfeit)) ∧
    Wrote (r.toNat + 144) 64 t v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have rb (o : UInt64) (l : o.toNat ≤ 208) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have out (o : UInt64) (l : o.toNat ≤ 144) {v : SvmState} {n : Nat} (f : Wrote r.toNat n t v) (hn : n ≤ 208) :
      v.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact f.r64 (by omega) (by omega)
  unfold writeTail at h
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q1 : (r + Req.amount).toNat = r.toNat + 144 := rb Req.amount (by decide)
  obtain rfl := store64_ok.mp e
  have w1 := wrote64 t (p := r + Req.amount) (v := t.readU64 (ask + Ask.amount)) (by omega)
  have m1 : (t.writeU64 (r + Req.amount) (t.readU64 (ask + Ask.amount))).readU64 (r + Req.amount) = t.readU64 (ask + Ask.amount) := SvmState.readU64_writeU64_same ..
  rw [q1] at w1
  have f1 : Wrote r.toNat 152 t (t.writeU64 (r + Req.amount) (t.readU64 (ask + Ask.amount))) := w1.wide (by omega) (by omega)
  generalize t.writeU64 (r + Req.amount) (t.readU64 (ask + Ask.amount)) = s1 at h w1 f1 m1
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l2 : s1.readU64 (ask + Ask.minOut) = t.readU64 (ask + Ask.minOut) := out Ask.minOut (by decide) f1 (by omega)
  rw [l2] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q2 : (r + Req.minOut).toNat = r.toNat + 152 := rb Req.minOut (by decide)
  obtain rfl := store64_ok.mp e
  have w2 := wrote64 s1 (p := r + Req.minOut) (v := t.readU64 (ask + Ask.minOut)) (by omega)
  have m2 : (s1.writeU64 (r + Req.minOut) (t.readU64 (ask + Ask.minOut))).readU64 (r + Req.minOut) = t.readU64 (ask + Ask.minOut) := SvmState.readU64_writeU64_same ..
  rw [q2] at w2
  have f2 : Wrote r.toNat 160 t (s1.writeU64 (r + Req.minOut) (t.readU64 (ask + Ask.minOut))) :=
    (f1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))
  generalize s1.writeU64 (r + Req.minOut) (t.readU64 (ask + Ask.minOut)) = s2 at h w2 f2 m2
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l3 : s2.readU64 (ask + Ask.slot) = t.readU64 (ask + Ask.slot) := out Ask.slot (by decide) f2 (by omega)
  rw [l3] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q3 : (r + Req.requestSlot).toNat = r.toNat + 160 := rb Req.requestSlot (by decide)
  obtain rfl := store64_ok.mp e
  have w3 := wrote64 s2 (p := r + Req.requestSlot) (v := t.readU64 (ask + Ask.slot)) (by omega)
  have m3 : (s2.writeU64 (r + Req.requestSlot) (t.readU64 (ask + Ask.slot))).readU64 (r + Req.requestSlot) = t.readU64 (ask + Ask.slot) := SvmState.readU64_writeU64_same ..
  rw [q3] at w3
  have f3 : Wrote r.toNat 168 t (s2.writeU64 (r + Req.requestSlot) (t.readU64 (ask + Ask.slot))) :=
    (f2.wide (Nat.le_refl _) (by omega)).also (w3.wide (by omega) (by omega))
  generalize s2.writeU64 (r + Req.requestSlot) (t.readU64 (ask + Ask.slot)) = s3 at h w3 f3 m3
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l4 : s3.readU64 (ask + Ask.time) = t.readU64 (ask + Ask.time) := out Ask.time (by decide) f3 (by omega)
  rw [l4] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q4 : (r + Req.requestTime).toNat = r.toNat + 168 := rb Req.requestTime (by decide)
  obtain rfl := store64_ok.mp e
  have w4 := wrote64 s3 (p := r + Req.requestTime) (v := t.readU64 (ask + Ask.time)) (by omega)
  have m4 : (s3.writeU64 (r + Req.requestTime) (t.readU64 (ask + Ask.time))).readU64 (r + Req.requestTime) = t.readU64 (ask + Ask.time) := SvmState.readU64_writeU64_same ..
  rw [q4] at w4
  have f4 : Wrote r.toNat 176 t (s3.writeU64 (r + Req.requestTime) (t.readU64 (ask + Ask.time))) :=
    (f3.wide (Nat.le_refl _) (by omega)).also (w4.wide (by omega) (by omega))
  generalize s3.writeU64 (r + Req.requestTime) (t.readU64 (ask + Ask.time)) = s4 at h w4 f4 m4
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load32_ok.mp e
  subst u1
  have l5 : s4.readU32 (ask + Ask.lot) = t.readU32 (ask + Ask.lot) := by
    rw [half, half, out Ask.lot (by decide) f4 (by omega)]
  rw [l5] at h
  obtain ⟨_, u1, e, h⟩ := bind_ok.mp h
  have q5 : (r + Req.lockLot).toNat = r.toNat + 176 := rb Req.lockLot (by decide)
  obtain rfl := store32_ok.mp e
  have w5 := wrote32 s4 (p := r + Req.lockLot) (v := t.readU32 (ask + Ask.lot)) (by omega)
  have m5 : (s4.writeU32 (r + Req.lockLot) (t.readU32 (ask + Ask.lot))).readU32 (r + Req.lockLot) = t.readU32 (ask + Ask.lot) := readU32_writeU32_same ..
  rw [q5] at w5
  have f5 : Wrote r.toNat 180 t (s4.writeU32 (r + Req.lockLot) (t.readU32 (ask + Ask.lot))) :=
    (f4.wide (Nat.le_refl _) (by omega)).also (w5.wide (by omega) (by omega))
  generalize s4.writeU32 (r + Req.lockLot) (t.readU32 (ask + Ask.lot)) = s5 at h w5 f5 m5
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  have l6 : s5.readU64 (ask + Ask.maxForfeit) = t.readU64 (ask + Ask.maxForfeit) := out Ask.maxForfeit (by decide) f5 (by omega)
  rw [l6] at h
  have q6 : (r + Req.maxForfeit).toNat = r.toNat + 200 := rb Req.maxForfeit (by decide)
  obtain rfl := store64_ok.mp h
  have w6 := wrote64 s5 (p := r + Req.maxForfeit) (v := t.readU64 (ask + Ask.maxForfeit)) (by omega)
  have m6 : (s5.writeU64 (r + Req.maxForfeit) (t.readU64 (ask + Ask.maxForfeit))).readU64 (r + Req.maxForfeit) = t.readU64 (ask + Ask.maxForfeit) := SvmState.readU64_writeU64_same ..
  rw [q6] at w6
  have f6 : Wrote r.toNat 208 t (s5.writeU64 (r + Req.maxForfeit) (t.readU64 (ask + Ask.maxForfeit))) :=
    (f5.wide (Nat.le_refl _) (by omega)).also (w6.wide (by omega) (by omega))
  generalize s5.writeU64 (r + Req.maxForfeit) (t.readU64 (ask + Ask.maxForfeit)) = v at w6 f6 m6 ⊢
  have g6 : Wrote (r.toNat + 208) 0 v v := ⟨fun _ _ => rfl, rfl, rfl⟩
  have g5 : Wrote (r.toNat + 180) 28 s5 v := w6.wide (a := r.toNat + 180) (n := 28) (by omega) (by omega)
  have g4 : Wrote (r.toNat + 176) 32 s4 v := (w5.wide (a := r.toNat + 176) (n := 32) (by omega) (by omega)).also (g5.wide (by omega) (by omega))
  have g3 : Wrote (r.toNat + 168) 40 s3 v := (w4.wide (a := r.toNat + 168) (n := 40) (by omega) (by omega)).also (g4.wide (by omega) (by omega))
  have g2 : Wrote (r.toNat + 160) 48 s2 v := (w3.wide (a := r.toNat + 160) (n := 48) (by omega) (by omega)).also (g3.wide (by omega) (by omega))
  have g1 : Wrote (r.toNat + 152) 56 s1 v := (w2.wide (a := r.toNat + 152) (n := 56) (by omega) (by omega)).also (g2.wide (by omega) (by omega))
  have c_amount : v.readU64 (r + Req.amount) = t.readU64 (ask + Ask.amount) := (g1.r64 (p := (r + Req.amount)) (Or.inl (by have := rb Req.amount (by decide); have : (Req.amount).toNat = 144 := rfl; omega)) (by have := rb Req.amount (by decide); have : (Req.amount).toNat = 144 := rfl; omega)).trans m1
  have c_least : v.readU64 (r + Req.minOut) = t.readU64 (ask + Ask.minOut) := (g2.r64 (p := (r + Req.minOut)) (Or.inl (by have := rb Req.minOut (by decide); have : (Req.minOut).toNat = 152 := rfl; omega)) (by have := rb Req.minOut (by decide); have : (Req.minOut).toNat = 152 := rfl; omega)).trans m2
  have c_lot : v.readU32 (r + Req.lockLot) = t.readU32 (ask + Ask.lot) := (read32_same (p := (r + Req.lockLot)) (by have := rb Req.lockLot (by decide); have : (Req.lockLot).toNat = 176 := rfl; omega) fun x a c => g5.mem x (Or.inl (by have := rb Req.lockLot (by decide); have : (Req.lockLot).toNat = 176 := rfl; omega))).trans m5
  have c_forfeit := m6
  have z6 : Wrote (r.toNat + 208) 0 v v := g6
  have h1 : Wrote (r.toNat + 144) 64 t s1 := w1.wide (by omega) (by omega)
  exact ⟨⟨c_amount, c_least, c_lot, c_forfeit⟩, h1.also (g1.wide (by omega) (by omega))⟩

theorem written {ask : UInt64} {u : Unit} {t v : SvmState} (h : writeRequest ask t = .ok u v) (w : ask.toNat + 152 ≤ ACC_MEM_LO.toNat)
    (a : Account (t.readU64 (ask + Ask.request))) (ap : Beside t (t.readU64 (ask + Ask.pool)) (t.readU64 (ask + Ask.request)))
    (au : Beside t (t.readU64 ask) (t.readU64 (ask + Ask.request)))
    (aq : Beside t (t.readU64 (ask + Ask.quoteAcc)) (t.readU64 (ask + Ask.request)))
    (ah : Beside t (t.readU64 (ask + Ask.shareAcc)) (t.readU64 (ask + Ask.request))) :
    Written v (t.readU64 (ask + Ask.request) + 88) (t.readU64 (ask + Ask.bump)).toUInt8 (t.readU64 (ask + Ask.kind)).toUInt8
      (t.readU64 (ask + Ask.flags)).toUInt8 (t.readU32 (ask + Ask.nonce)) (t.readU32 (ask + Ask.lot))
      (readPubkey t (t.readU64 (ask + Ask.pool) + 8)) (readPubkey t (t.readU64 ask + 8))
      (readPubkey t (t.readU64 (ask + Ask.quoteAcc) + 8)) (readPubkey t (t.readU64 (ask + Ask.shareAcc) + 8))
      (t.readU64 (ask + Ask.amount)) (t.readU64 (ask + Ask.minOut)) (t.readU64 (ask + Ask.maxForfeit)) ∧
    Wrote (t.readU64 (ask + Ask.request) + 88).toNat 208 t v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have r88 : (t.readU64 (ask + Ask.request) + 88).toNat = (t.readU64 (ask + Ask.request)).toNat + 88 := plus (by simp; omega)
  have split : writeRequest ask = loadU64 ask Ask.request >>= fun q =>
      writeHead ask (q + 88) >>= fun _ => writeKeys ask (q + 88) >>= fun _ => writeTail ask (q + 88) := by
    simp only [writeRequest, writeHead, writeKeys, writeTail, bind_next]
    rfl
  rw [split] at h
  obtain ⟨q, u0, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u0
  obtain ⟨_, t1, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, t2, h2, h3⟩ := bind_ok.mp h
  generalize er : t.readU64 (ask + Ask.request) + 88 = r at h1 h2 h3 r88 ⊢
  have low : ACC_MEM_LO.toNat ≤ r.toNat := by omega
  have high : r.toNat + 208 < 2 ^ 63 := by omega
  obtain ⟨⟨magic, bump, kind, flags, nonce⟩, w1⟩ := head_written h1 w low high
  have word (o : UInt64) (l : o.toNat ≤ 144) {s' : SvmState} {m n : Nat} (f : Wrote (r.toNat + m) n t s') : s'.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact f.r64 (by omega) (by omega)
  have name {x : UInt64} (b : Beside t x (t.readU64 (ask + Ask.request))) {s' : SvmState} {n : Nat} (f : Wrote r.toNat n t s') (hn : n ≤ 208) :
      readPubkey s' (x + 8) = readPubkey t (x + 8) := by
    have x1 := b.1.1; have x2 := b.1.2
    have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    have far : x.toNat + 40 ≤ r.toNat ∨ r.toNat + 208 ≤ x.toNat + 8 := by
      have : extent = 10328 := rfl
      rcases b.2 with e | e | e
      · rw [e]; omega
      · omega
      · omega
    exact key_same (by omega) fun y l h => f.mem y (by omega)
  have w1' : Wrote r.toNat 16 t t1 := w1.wide (by omega) (by omega)
  have user1 : t1.readU64 ask = t.readU64 ask := by
    have z := word 0 (by decide) (m := 0) (w1'.wide (by omega) (Nat.le_refl _))
    rwa [UInt64.add_zero] at z
  have same (o : UInt64) (l : o.toNat ≤ 144) := word o l (s' := t1) (m := 0) (n := 16) (w1'.wide (by omega) (by omega))
  have beside {x : UInt64} (b : Beside t x (t.readU64 (ask + Ask.request))) : Beside t1 x (t.readU64 (ask + Ask.request)) := b
  obtain ⟨⟨pool, user, quoteAcc, shareAcc⟩, w2⟩ := keys_written h2 w low high (q := t.readU64 (ask + Ask.request))
    (by rw [same _ (by decide)]; exact ap) (by rw [user1]; exact au) (by rw [same _ (by decide)]; exact aq)
    (by rw [same _ (by decide)]; exact ah) er
  have w12 : Wrote r.toNat 144 t t2 := (w1'.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))
  obtain ⟨⟨amount, least, lot, forfeit⟩, w3⟩ := tail_written h3 w low high
  have all : Wrote r.toNat 208 t v := (w12.wide (Nat.le_refl _) (by omega)).also (w3.wide (by omega) (by omega))
  have later (o : UInt64) (l : o.toNat ≤ 144) : t2.readU64 (ask + o) = t.readU64 (ask + o) :=
    word o l (m := 0) (w12.wide (by omega) (Nat.le_refl _))
  have keep : Wrote (r.toNat + 16) 192 t1 v := (w2.wide (Nat.le_refl _) (by omega)).also (w3.wide (by omega) (by omega))
  have keep2 : Wrote (r.toNat + 144) 64 t2 v := w3
  have early (o : UInt64) (l : o.toNat + 1 ≤ 16) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have mid (o : UInt64) (l : o.toNat + 32 ≤ 144) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  rw [same _ (by decide)] at pool
  rw [user1] at user
  rw [same _ (by decide)] at quoteAcc
  rw [same _ (by decide)] at shareAcc
  rw [name ap w1' (by omega)] at pool
  rw [name au w1' (by omega)] at user
  rw [name aq w1' (by omega)] at quoteAcc
  rw [name ah w1' (by omega)] at shareAcc
  rw [later _ (by decide)] at amount least forfeit
  rw [show t2.readU32 (ask + Ask.lot) = t.readU32 (ask + Ask.lot) by rw [half, half, later _ (by decide)]] at lot
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, amount, least, lot, forfeit⟩, all⟩
  · exact (keep.r64 (p := r) (Or.inl (by omega)) (by omega)).trans magic
  · have z := early Req.bump (by decide)
    have : (Req.bump).toNat = 8 := rfl
    exact (keep.mem (r + Req.bump) (Or.inl (by omega))).trans bump
  · have z := early Req.kind (by decide)
    have : (Req.kind).toNat = 9 := rfl
    exact (keep.mem (r + Req.kind) (Or.inl (by omega))).trans kind
  · have z := early Req.flags (by decide)
    have : (Req.flags).toNat = 10 := rfl
    exact (keep.mem (r + Req.flags) (Or.inl (by omega))).trans flags
  · have z := early Req.nonce (by decide)
    have : (Req.nonce).toNat = 12 := rfl
    exact (read32_same (p := r + Req.nonce) (by omega) fun x a c => keep.mem x (Or.inl (by omega))).trans nonce
  · have z := mid Req.pool (by decide)
    have : (Req.pool).toNat = 16 := rfl
    exact (key_same (p := r + Req.pool) (by omega) fun x a c => keep2.mem x (Or.inl (by omega))).trans pool
  · have z := mid Req.user (by decide)
    have : (Req.user).toNat = 48 := rfl
    exact (key_same (p := r + Req.user) (by omega) fun x a c => keep2.mem x (Or.inl (by omega))).trans user
  · have z := mid Req.quoteAcc (by decide)
    have : (Req.quoteAcc).toNat = 80 := rfl
    exact (key_same (p := r + Req.quoteAcc) (by omega) fun x a c => keep2.mem x (Or.inl (by omega))).trans quoteAcc
  · have z := mid Req.shareAcc (by decide)
    have : (Req.shareAcc).toNat = 112 := rfl
    exact (key_same (p := r + Req.shareAcc) (by omega) fun x a c => keep2.mem x (Or.inl (by omega))).trans shareAcc

/-! ### RequestDeposit -/

/-- The word to be stored lies apart from the words that the block holds. -/
local macro "disjoint" : tactic => `(tactic| simp [Ask.user, Ask.pool, Ask.request, Ask.program, Ask.amount, Ask.minOut, Ask.quoteAcc,
  Ask.shareAcc, Ask.system, Ask.nonce, Ask.kind, Ask.flags, Ask.lot, Ask.maxForfeit, Ask.fund, Ask.bump])

/-- One of the words that the block holds. -/
local macro "member" : tactic => `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-- A word of the block is stored. -/
theorem next_put {α : Type} {l : List Calls} {P : SvmState → Prop} {s t : SvmState} {ask off v : UInt64} {f : Unit → SolanaM α} {k : Nat}
    {L : List (UInt64 × UInt64)} (used : Uses k s t) (has : Has t ask L) (w : ask.toNat + 152 < 2 ^ 64) (o : off.toNat ≤ 136)
    (apart : ∀ p ∈ L, p.1.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ p.1.toNat) (_base : s.stackSp.toNat ≤ ask.toNat + k)
    (top : ask.toNat + 144 ≤ s.stackSp.toNat)
    (h : ∀ u, Uses k s u → u.cpiHandler = t.cpiHandler → u.stackSp = t.stackSp → Has u ask ((off, v) :: L) → Runs l P (f ()) u) :
    Runs l P (storeU64 ask off v >>= f) t := by
  refine .next fun x u st => ?_
  have hd := handler_ok st
  obtain rfl := store64_ok.mp st
  have eo : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
  have wr := wrote64 t (p := ask + off) (v := v) (by omega)
  exact h _ (used.wrote wr (by omega)) hd wr.sp (has.put w (by omega) apart)

instance (a : UInt64) : Silent (undelegated a) := by silent [undelegated]
instance (a : UInt64) : Silent (requireSystem a) := by silent [requireSystem, systemKey, keyIs]
instance (a : UInt64) : Silent (checkAsker a) := by silent [checkAsker, Wrapper.requireWritable, requireSigned, acc]
instance (a d p : UInt64) : Silent (checkDeposit a d p) := by silent [checkDeposit, keyAt]
instance (a : UInt64) : Silent (askTime a) := by silent [askTime, readClock]
instance (a : UInt64) : Silent (checkNewRequest a) := by silent [checkNewRequest, requestSeeds, canonicalBump, absent, systemKey]
instance (a f : UInt64) : Silent (requireFunded a f) := by silent [requireFunded]
instance (a : UInt64) : Silent (writeRequest a) := by silent [writeRequest, pubkeyCopy]

theorem raise_fits {f a : UInt64} {u : Unit} {s t : SvmState} (h : raise f a s = .ok u t) :
    (s.readU64 f + a).toNat = (s.readU64 f).toNat + a.toNat ∧ t = s.writeU64 f (s.readU64 f + a) := by
  steps [raise, heldFits] at h
  obtain ⟨fits, e⟩ := h
  refine ⟨?_, e⟩
  have m : (0xffffffffffffffff - s.readU64 f : UInt64).toNat = 18446744073709551615 - (s.readU64 f).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have := (s.readU64 f).toNat_lt; simp; omega))
  have l := UInt64.le_iff_toNat_le.mp (of_decide_eq_true fits)
  have := (s.readU64 f).toNat_lt
  exact plus (by omega)

/-- A load of the array of accounts, after steps that keep to the stack. -/
theorem next_arr {α : Type} {l : List Calls} {P : SvmState → Prop} {s t : SvmState} {arr j : UInt64} {n k : Nat} {f : UInt64 → SolanaM α}
    (i : Input s arr n) (used : Ran k s t) (lt : j.toNat < n) (h : Runs l P (f (s.readU64 (arr + 8 * j))) t) : Runs l P (acc arr j >>= f) t :=
  LpReturn.next_acc_same i used lt h

instance (p : UInt64) : Reads (rawLoadU8 p) := ⟨fun s a t h => by cases h; rfl⟩

instance (p : UInt64) : Reads (rawLoadU64 p) := ⟨fun s a t h => by cases h; rfl⟩

theorem asker_ok {arr : UInt64} {u : Unit} {s t : SvmState} (h : checkAsker arr s = .ok u t) :
    t = s ∧ s.readU8 (s.readU64 (arr + 8 * 0) + 1) ≠ 0 := by
  have : Reads (checkAsker arr) := by only_reads [checkAsker, Wrapper.requireWritable, requireSigned, acc]
  refine ⟨reads h, ?_⟩
  unfold checkAsker at h
  obtain ⟨a, u1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := acc_ok.mp h1
  obtain ⟨_, u1, h1, -⟩ := bind_ok.mp h
  exact (signed_ok.mp h1).1

/-- What the source checks before it takes a deposit request, all of it read in the state before the instruction. -/
structure DepositChecks (s : SvmState) (program data : UInt64) (a : UInt64 → UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  isPool : IsPool s (a 1) program
  market : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  escrow : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.depositEscrow)
  shareMint : readPubkey s (a 7 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  quoteMint : readPubkey s (a 8 + 8) = quoteMint
  token : readPubkey s (a 9 + 8) = tokenProgram
  system : readPubkey s (a 10 + 8) = ⟨0, 0, 0, 0⟩
  amount : s.readU64 (data + 1) ≠ 0
  active : readPubkey s (a 2 + 40) = coreProgram ∧ s.readU8 (a 2 + 88 + Mkt.status) = 0
  quoteAcc : readPubkey s (a 5 + 40) = tokenProgram ∧ readPubkey s (a 5 + 88) = readPubkey s (a 8 + 8) ∧
    readPubkey s (a 5 + 88 + Tok.owner) = readPubkey s (a 0 + 8)
  shareAcc : readPubkey s (a 6 + 40) = tokenProgram ∧ readPubkey s (a 6 + 88) = readPubkey s (a 7 + 8) ∧
    readPubkey s (a 6 + 88 + Tok.owner) = readPubkey s (a 0 + 8)
  undelegated : s.readU32 (a 6 + 88 + Tok.delegate) = 0 ∧ s.readU32 (a 6 + 88 + Tok.closeAuthority) = 0

theorem checkDeposit_ok {arr data p : UInt64} {u : Unit} {s t : SvmState} (h : checkDeposit arr data p s = .ok u t) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    t = s ∧ readPubkey s (a 2 + 8) = readPubkey s (p + Pool.market) ∧ readPubkey s (a 3 + 8) = readPubkey s (p + Pool.depositEscrow) ∧
      readPubkey s (a 7 + 8) = readPubkey s (p + Pool.shareMint) ∧ readPubkey s (a 8 + 8) = quoteMint ∧
      readPubkey s (a 9 + 8) = tokenProgram ∧ readPubkey s (a 10 + 8) = ⟨0, 0, 0, 0⟩ ∧ s.readU64 (data + 1) ≠ 0 ∧
      (readPubkey s (a 2 + 40) = coreProgram ∧ s.readU8 (a 2 + 88 + Mkt.status) = 0) ∧
      (readPubkey s (a 5 + 40) = tokenProgram ∧ readPubkey s (a 5 + 88) = readPubkey s (a 8 + 8) ∧
        readPubkey s (a 5 + 88 + Tok.owner) = readPubkey s (a 0 + 8)) ∧
      (readPubkey s (a 6 + 40) = tokenProgram ∧ readPubkey s (a 6 + 88) = readPubkey s (a 7 + 8) ∧
        readPubkey s (a 6 + 88 + Tok.owner) = readPubkey s (a 0 + 8)) ∧
      (s.readU32 (a 6 + 88 + Tok.delegate) = 0 ∧ s.readU32 (a 6 + 88 + Tok.closeAuthority) = 0) := by
  intro a
  unfold checkDeposit keyAt at h
  obtain ⟨_, u1, h1, g1⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨user, u1, h1, g2⟩ := bind_ok.mp g1
  obtain ⟨_, u2, h2, h1⟩ := bind_ok.mp h1
  obtain ⟨rfl, k⟩ := acc_ok.mp h2
  subst u2
  obtain ⟨rfl, k⟩ := pure_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g3⟩ := bind_ok.mp g2
  obtain ⟨market, k⟩ := key_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g4⟩ := bind_ok.mp g3
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g5⟩ := bind_ok.mp g4
  obtain ⟨escrow, k⟩ := key_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g6⟩ := bind_ok.mp g5
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g7⟩ := bind_ok.mp g6
  obtain ⟨mint, k⟩ := key_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g8⟩ := bind_ok.mp g7
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g9⟩ := bind_ok.mp g8
  obtain ⟨quote, k⟩ := quote_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g10⟩ := bind_ok.mp g9
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g11⟩ := bind_ok.mp g10
  obtain ⟨token, k⟩ := token_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g12⟩ := bind_ok.mp g11
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g13⟩ := bind_ok.mp g12
  have : ∀ x, Reads (requireSystem x) := fun x => by only_reads [requireSystem, systemKey, keyIs]
  have system : readPubkey s (s.readU64 (arr + 8 * 10) + 8) = ⟨0, 0, 0, 0⟩ := by
    have e := h1
    simp only [requireSystem, systemKey, bind_ok, is_ok, require_ok] at e
    obtain ⟨_, _, ⟨rfl, -⟩, z, -⟩ := e
    exact of_decide_eq_true z
  obtain rfl := reads h1
  obtain ⟨am, u2, h2, g14⟩ := bind_ok.mp g13
  obtain ⟨rfl, k⟩ := load64_ok.mp h2
  subst u2
  obtain ⟨_, u2, h2, g15⟩ := bind_ok.mp g14
  obtain ⟨amount, k⟩ := require_ok.mp h2
  subst u2
  obtain ⟨st, u2, h2, g16⟩ := bind_ok.mp g15
  obtain rfl := reads h2
  obtain ⟨_, u3, h3, g17⟩ := bind_ok.mp g16
  obtain ⟨status, k⟩ := require_ok.mp h3
  subst u3
  have z : st = 0 := eq_of_beq status
  rw [z] at h2
  have active := active_ok h2
  obtain ⟨_, u3, h3, g18⟩ := bind_ok.mp g17
  obtain ⟨rfl, k⟩ := acc_ok.mp h3
  subst u3
  obtain ⟨_, u3, h3, g19⟩ := bind_ok.mp g18
  obtain ⟨rfl, k⟩ := acc_ok.mp h3
  subst u3
  obtain ⟨b, u3, h3, g20⟩ := bind_ok.mp g19
  obtain ⟨rfl, q1⟩ := tokens_ok h3
  obtain ⟨_, u4, h4, g21⟩ := bind_ok.mp g20
  obtain ⟨b1, k⟩ := require_ok.mp h4
  subst u4
  obtain ⟨_, u4, h4, g22⟩ := bind_ok.mp g21
  obtain ⟨rfl, k⟩ := acc_ok.mp h4
  subst u4
  obtain ⟨_, u4, h4, g23⟩ := bind_ok.mp g22
  obtain ⟨rfl, k⟩ := acc_ok.mp h4
  subst u4
  obtain ⟨c, u4, h4, g24⟩ := bind_ok.mp g23
  obtain ⟨rfl, q2⟩ := tokens_ok h4
  obtain ⟨_, u5, h5, g25⟩ := bind_ok.mp g24
  obtain ⟨b2, k⟩ := require_ok.mp h5
  subst u5
  obtain ⟨_, u5, h5, g26⟩ := bind_ok.mp g25
  obtain ⟨rfl, k⟩ := acc_ok.mp h5
  subst u5
  obtain ⟨d, u5, h5, g27⟩ := bind_ok.mp g26
  have : ∀ x, Reads (undelegated x) := fun x => by only_reads [undelegated]
  obtain rfl := reads h5
  obtain ⟨b3, k⟩ := require_ok.mp g27
  have d' : d = true := b3
  rw [d'] at h5
  have un := (undelegated_ok h5).2
  obtain ⟨o1, -, m1, w1⟩ := q1 b1
  obtain ⟨o2, -, m2, w2⟩ := q2 b2
  exact ⟨k, market, escrow, mint, quote, token, system, by simpa using amount, active, ⟨o1, m1, w1⟩, ⟨o2, m2, w2⟩, un⟩

/-- What holds when a deposit request has been taken. -/
def Deposited (s t : SvmState) (program data : UInt64) (a : UInt64 → UInt64) : Prop :=
  DepositChecks s program data a ∧ (s.readU64 (a 4 + 80) = 0 ∧ readPubkey s (a 4 + 40) = ⟨0, 0, 0, 0⟩) ∧
    (t.readU64 (a 1 + 88 + Pool.pendingDepositQuote)).toNat =
      (s.readU64 (a 1 + 88 + Pool.pendingDepositQuote)).toNat + (s.readU64 (data + 1)).toNat ∧
    ∃ bump, Written t (a 4 + 88) bump 0 0 (s.readU32 (data + 17)) 0 (readPubkey s (a 1 + 8)) (readPubkey s (a 0 + 8))
      (readPubkey s (a 5 + 8)) (readPubkey s (a 6 + 8)) (s.readU64 (data + 1)) (s.readU64 (data + 9)) 0

/-- The second half of RequestDeposit: the counter, the two orders and the record. -/
theorem deposit_rest {arr data program ask b : UInt64} {s t20 : SvmState} (i : Input s arr 11) (room : 4096 ≤ s.stackSp.toNat)
    (nd : Near s data) (dd : DataKept s data arr 11) (dp : DataKept s (program - 1) arr 11)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 0) ∨ x = s.readU64 (arr + 8 * 1) ∨ x = s.readU64 (arr + 8 * 5) ∨
      x = s.readU64 (arr + 8 * 6) ∨ x = s.readU64 (arr + 8 * 9) ∨ x = s.readU64 (arr + 8 * 10)))
    (ids : DistinctIds (readPubkey s program)) (sys : readPubkey s program ≠ ⟨0, 0, 0, 0⟩)
    (checks : DepositChecks s program data (fun i => s.readU64 (arr + 8 * i)))
    (len4 : s.readU64 (s.readU64 (arr + 8 * 4) + 80) = 0) (key4 : readPubkey s (s.readU64 (arr + 8 * 4) + 40) = ⟨0, 0, 0, 0⟩)
    (u20 : Uses 600 s t20) (sp20 : t20.stackSp.toNat ≤ ask.toNat) (above : ask.toNat + 144 ≤ s.stackSp.toNat)
    (low : s.stackSp.toNat ≤ ask.toNat + 328) (hd20 : t20.cpiHandler = s.cpiHandler)
    (h20 : Has t20 ask [(Ask.bump, b), (Ask.fund, s.readU64 (data + 21)), (Ask.maxForfeit, 0), (Ask.lot, 0), (Ask.flags, 0), (Ask.kind, 0), (Ask.nonce, (s.readU32 (data + 17)).toUInt64), (Ask.system, s.readU64 (arr + 8 * 10)), (Ask.shareAcc, s.readU64 (arr + 8 * 6)), (Ask.quoteAcc, s.readU64 (arr + 8 * 5)), (Ask.minOut, s.readU64 (data + 9)), (Ask.amount, s.readU64 (data + 1)), (Ask.program, program), (Ask.request, s.readU64 (arr + 8 * 4)), (Ask.pool, s.readU64 (arr + 8 * 1)), (Ask.user, s.readU64 (arr + 8 * 0))]) :
    Runs (creation (s.readU64 (arr + 8 * 10)) (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 4)) (s.readU64 (s.readU64 (arr + 8 * 4) + 72))
        (s.readU64 (data + 21)) requestSize (readPubkey s program) ++
      [Asks ⟨s.readU64 (arr + 8 * 9), s.readU64 (arr + 8 * 5), s.readU64 (arr + 8 * 8), s.readU64 (arr + 8 * 3), s.readU64 (arr + 8 * 0),
        s.readU64 (data + 1)⟩])
      (fun t => Deposited s t program data (fun i => s.readU64 (arr + 8 * i)))
      (do
        let amount ← loadU64 data 1
        raise (s.readU64 (arr + 8 * 1) + 88 + Pool.pendingDepositQuote) amount
        requireFunded (← acc arr 4) (← loadU64 data 21)
        createRequest ask
        tokenTransferChecked (← acc arr 9) (← acc arr 5) (← acc arr 8) (← acc arr 3) (← acc arr 0) amount 6
        writeRequest ask) t20 := by
  let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
  let amount := s.readU64 (data + 1)
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 11) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have isPool : IsPool s (a 1) program := checks.isPool
  have csys : readPubkey s (a 10 + 8) = ⟨0, 0, 0, 0⟩ := checks.system
  have big (k : UInt64) (h : k.toNat < 11) : ACC_MEM_LO.toNat ≤ (a k).toNat ∧ (a k).toNat < 2 ^ 62 := in' k h
  have p88 : (a 1 + 88).toNat = (a 1).toNat + 88 := by
    have := big 1 (by decide)
    exact plus (by simp; omega)
  have a1big := big 1 (by decide)
  have a4big := big 4 (by decide)
  have w152 : ask.toNat + 152 < ACC_MEM_LO.toNat := by omega
  have w : ask.toNat + 152 < 2 ^ 64 := by omega
  have e78 : program - 1 - 7 = program - 8 := by
    apply UInt64.toNat_inj.mp
    have := program.toNat_lt
    simp [UInt64.toNat_sub]
    omega
  refine .next fun am t21 k21 => ?_
  obtain ⟨e21, rfl⟩ := load64_ok.mp k21
  have d21 : am = amount := e21.trans (u20.word nd (by decide))
  rw [d21]
  refine .next fun _ T k22 => ?_
  have pending : (a 1 + 88 + Pool.pendingDepositQuote).toNat = (a 1).toNat + 648 := by
    have z : (a 1 + 88 + Pool.pendingDepositQuote).toNat = (a 1 + 88).toNat + 560 := plus (by rw [p88]; have := a1big.2; change _ + 560 < _; omega)
    omega
  have before : t21.readU64 (a 1 + 88 + Pool.pendingDepositQuote) = s.readU64 (a 1 + 88 + Pool.pendingDepositQuote) :=
    u20.r64 (by omega) (by omega)
  obtain ⟨fits, eT⟩ := raise_fits k22
  rw [before] at fits eT
  have xT := wrote64 t21 (p := a 1 + 88 + Pool.pendingDepositQuote)
    (v := s.readU64 (a 1 + 88 + Pool.pendingDepositQuote) + amount) (by omega)
  rw [← eT] at xT
  have rT : Ran 600 s T := u20.ran.wrote xT (by omega)
  have hdT : T.cpiHandler = s.cpiHandler := (handler_ok k22).trans hd20
  have spT : T.stackSp.toNat ≤ ask.toNat := by rw [xT.sp]; exact sp20
  have stack (off : UInt64) (l : off.toNat ≤ 144) : T.readU64 (ask + off) = t21.readU64 (ask + off) := by
    have e : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
    exact xT.r64 (by omega) (by omega)
  refine next_arr i rT (j := 4) (by decide) ?_
  refine .next fun fd t23 k23 => ?_
  obtain ⟨e23, z23⟩ := load64_ok.mp k23
  rw [z23] at k23 ⊢
  have dr := dd.region.1
  have d8 : ACC_MEM_LO.toNat ≤ (data - 7).toNat ∧ (data - 7).toNat < 2 ^ 62 := dd.region
  have dn : data.toNat = (data - 7).toNat + 7 := by
    have h : (data - 7 + 7).toNat = (data - 7).toNat + 7 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have d23 : fd = s.readU64 (data + 21) := by
    have e : (data + 21).toNat = data.toNat + 21 := plus (by simp; omega)
    have far : (data + 21).toNat + 8 ≤ (a 1 + 88 + Pool.pendingDepositQuote).toNat ∨
        (a 1 + 88 + Pool.pendingDepositQuote).toNat + 8 ≤ (data + 21).toNat := by
      have : extent = 10328 := rfl
      rw [e, pending]
      have y : (data - 7).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (data - 7).toNat := dd.apart 1 (by decide)
      generalize (data - 7).toNat = d7 at dn d8 y
      omega
    exact e23.trans ((xT.r64 (by omega) (by omega)).trans (u20.word nd (by decide)))
  refine .next fun _ t24 k24 => ?_
  have : Reads (requireFunded (a 4) fd) := by only_reads [requireFunded, AccountView.lamports]
  rw [reads k24]
  have pn : program.toNat = (program - 8).toNat + 8 := by
    have r : ACC_MEM_LO.toNat ≤ (program - 8).toNat ∧ (program - 8).toNat < 2 ^ 62 := by
      have := dp.region
      rwa [e78] at this
    have h : (program - 8 + 8).toNat = (program - 8).toNat + 8 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have preg : ACC_MEM_LO.toNat ≤ (program - 8).toNat ∧ (program - 8).toNat < 2 ^ 62 := e78 ▸ dp.region
  have papart : (program - 8).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (program - 8).toNat := e78 ▸ dp.apart 1 (by decide)
  have progT : readPubkey T program = readPubkey s program := by
    have far : program.toNat + 32 ≤ (a 1 + 88 + Pool.pendingDepositQuote).toNat ∨
        (a 1 + 88 + Pool.pendingDepositQuote).toNat + 8 ≤ program.toNat := by
      have : extent = 10328 := rfl
      omega
    refine (key_same (by omega) fun x lx hx => xT.mem x (by omega)).trans (u20.key (by omega) (by omega))
  have ne41 : a 4 ≠ a 1 := by
    intro h
    have z := isPool.2.1
    rw [← h, len4] at z
    exact absurd z (by decide)
  have apart41 : (a 4).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 4).toNat :=
    (i.apart 4 1 (by decide) (by decide)).resolve_left ne41
  have held : T.readU64 (a 4 + 72) = s.readU64 (a 4 + 72) := by
    have e : (a 4 + 72).toNat = (a 4).toNat + 72 := plus (by simp; omega)
    have : extent = 10328 := rfl
    exact (xT.r64 (by omega) (by omega)).trans (u20.r64 (by omega) (by omega))
  have header (k : UInt64) (h : k.toNat < 11) : readPubkey T (a k + 8) = readPubkey s (a k + 8) := by
    have ak := big k h
    have e : (a k + 8).toNat = (a k).toNat + 8 := plus (by simp; omega)
    have far : (a k).toNat + 40 ≤ (a 1 + 88 + Pool.pendingDepositQuote).toNat ∨
        (a 1 + 88 + Pool.pendingDepositQuote).toNat + 8 ≤ (a k).toNat + 8 := by
      have : extent = 10328 := rfl
      rcases i.apart k 1 h (by decide) with x | x | x
      · change a k = a 1 at x
        rw [x]; omega
      · change (a k).toNat + extent ≤ (a 1).toNat at x
        omega
      · change (a 1).toNat + extent ≤ (a k).toNat at x
        omega
    exact (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans (u20.key (by omega) (by omega))
  have word (off v : UInt64) (m : (off, v) ∈ _) : T.readU64 (ask + off) = v :=
    (stack off (h20 _ m).1).trans (h20.get m)
  have other : readPubkey T (a 10 + 8) ≠ readPubkey s program := by
    rw [header 10 (by decide)]
    change readPubkey s (s.readU64 (arr + 8 * 10) + 8) ≠ _
    rw [csys]; exact fun h => sys h.symm
  let A : UInt64 → Prop := fun x => (x = a 0 ∨ x = a 1 ∨ x = a 5 ∨ x = a 6 ∨ x = a 9 ∨ x = a 10) ∨ x = program - 8
  have clearA (x : UInt64) (hx : A x) : Clear s arr 11 x := by
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    · exact i.clear 0 (by decide)
    · exact i.clear 1 (by decide)
    · exact i.clear 5 (by decide)
    · exact i.clear 6 (by decide)
    · exact i.clear 9 (by decide)
    · exact i.clear 10 (by decide)
    · exact e78 ▸ dp.clear
  have two {x : UInt64} (c : Clear s arr 11 x) : Aside (a 0) x ∧ Aside (a 4) x := ⟨c 0 (by decide), c 4 (by decide)⟩
  have four {x : UInt64} (c : Clear s arr 11 x) : ∀ y ∈ [a 5, a 8, a 3, a 0], Aside y x := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨c 5 (by decide), c 8 (by decide), c 3 (by decide), c 0 (by decide)⟩
  have kA : AddressesKept s A := fun m inv x hx => by
    rcases hx with h | h
    · exact keys m inv x h
    · exact dp.kept m inv x (h.trans e78.symm)
  have made := request_created (t := T) (ask := ask) (key := readPubkey s program) (A := A) (W := fun x => x = a 1)
    (user := a 0) (system := a 10) (request := a 4) (program := program) (fund := s.readU64 (data + 21))
    (by have := rT.room; omega) spT w152
    (word Ask.user (a 0) (by member)) (word Ask.system (a 10) (by member)) (word Ask.request (a 4) (by member))
    (word Ask.program program (by member)) (word Ask.fund (s.readU64 (data + 21)) (by member))
    (in' 0 (by decide)) (in' 10 (by decide)) (in' 4 (by decide)) preg other (kA.of hdT)
    (Or.inl (by simp)) (Or.inr rfl) (fun x h => two (h ▸ i.clear 1 (by decide))) (fun x m _ => two (clearA x m))
  rw [held, progT] at made
  refine Runs.part made.1 fun x c1 e1 => ?_
  obtain ⟨r1, l1, -⟩ := made.2 x c1 e1
  have r600 : Ran 1312 s c1 := rT.trans r1
  have hdc : c1.cpiHandler = s.cpiHandler := l1.handler.trans hdT
  refine next_arr i r600 (j := 9) (by decide) <| next_arr i r600 (j := 5) (by decide) <| next_arr i r600 (j := 8) (by decide) <|
    next_arr i r600 (j := 3) (by decide) <| next_arr i r600 (j := 0) (by decide) ?_
  have c1low := r600.low; have c1room := r600.room
  have moved := token_runs (token := a 9) (source := a 5) (mint := a 8) (dest := a 3) (authority := a 0) (amount := amount) (s := c1)
    (M := fun _ => True) (by omega) (by omega) ⟨in' 5 (by decide), in' 8 (by decide), in' 3 (by decide), in' 0 (by decide)⟩ (fun _ _ => trivial)
  rw [show (fun (m : UInt64 → UInt8) (inv : CpiInvocation) => Asks ⟨a 9, a 5, a 8, a 3, a 0, amount⟩ m inv ∧ True) =
    Asks ⟨a 9, a 5, a 8, a 3, a 0, amount⟩ from by funext m inv; exact propext (and_iff_left trivial)] at moved
  refine Runs.part (l := []) moved.1 fun y c2 e2 => ?_
  obtain ⟨r2, l2, -⟩ := moved.2 y c2 e2
  have hd2 : c2.cpiHandler = c1.cpiHandler := moved.1.handler e2
  refine ⟨.quiet (quiet _ _), fun z f ef => ?_⟩
  have l12 := l2 hd2 (readPubkey s program) A (fun x => x = a 1) (near (in' 9 (by decide)) (by omega)).1
    (by
      rw [l1.named (a 9) (Or.inl (by simp)) (in' 9 (by decide)), header 9 (by decide)]
      change readPubkey s (s.readU64 (arr + 8 * 9) + 8) ≠ _
      rw [show readPubkey s (s.readU64 (arr + 8 * 9) + 8) = tokenProgram from checks.token]
      exact fun h => ids.2 h.symm) (kA.of hdc) (fun x h => four (h ▸ i.clear 1 (by decide))) (fun x m _ => four (clearA x m))
  have word2 (off v : UInt64) (l : off.toNat ≤ 144) (e : T.readU64 (ask + off) = v) : c2.readU64 (ask + off) = v := by
    have eo : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
    have := r1.low
    exact (r2.r64 (by omega) (by omega)).trans ((r1.r64 (by omega) (by omega)).trans e)
  have preq : c2.readU64 (ask + Ask.request) = a 4 := word2 _ _ (by decide) (word Ask.request (a 4) (by member))
  have ppool : c2.readU64 (ask + Ask.pool) = a 1 := word2 _ _ (by decide) (word Ask.pool (a 1) (by member))
  have puser : c2.readU64 ask = a 0 := by
    have h := word2 Ask.user (a 0) (by decide) (word Ask.user (a 0) (by member))
    rwa [show ask + Ask.user = ask from UInt64.add_zero ask] at h
  have pquote : c2.readU64 (ask + Ask.quoteAcc) = a 5 := word2 _ _ (by decide) (word Ask.quoteAcc (a 5) (by member))
  have pshare : c2.readU64 (ask + Ask.shareAcc) = a 6 := word2 _ _ (by decide) (word Ask.shareAcc (a 6) (by member))
  have beside (k : UInt64) (h : k.toNat < 11) : Beside c2 (a k) (a 4) := by
    refine ⟨in' k h, ?_⟩
    rcases i.apart k 4 h (by decide) with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  obtain ⟨rec, wr⟩ := written ef (by omega) (by rw [preq]; exact in' 4 (by decide)) (by rw [ppool, preq]; exact beside 1 (by decide))
    (by rw [puser, preq]; exact beside 0 (by decide)) (by rw [pquote, preq]; exact beside 5 (by decide))
    (by rw [pshare, preq]; exact beside 6 (by decide))
  have key (k : UInt64) (h : k.toNat < 11) (m : A (a k)) : readPubkey c2 (a k + 8) = readPubkey s (a k + 8) :=
    (l12.named (a k) m (in' k h)).trans ((l1.named (a k) m (in' k h)).trans (header k h))
  rw [preq, ppool, puser, pquote, pshare, key 1 (by decide) (Or.inl (by simp)), key 0 (by decide) (Or.inl (by simp)),
    key 5 (by decide) (Or.inl (by simp)), key 6 (by decide) (Or.inl (by simp))] at rec
  rw [preq] at wr
  rw [word2 Ask.bump b (by decide) ((stack _ (by decide)).trans (h20.get (by member))),
    word2 Ask.kind 0 (by decide) (word Ask.kind 0 (by member)), word2 Ask.flags 0 (by decide) (word Ask.flags 0 (by member)),
    show c2.readU32 (ask + Ask.nonce) = s.readU32 (data + 17) by
      rw [half, word2 Ask.nonce (s.readU32 (data + 17)).toUInt64 (by decide) (word _ _ (by member))]; simp,
    show c2.readU32 (ask + Ask.lot) = 0 by rw [half, word2 Ask.lot 0 (by decide) (word _ _ (by member))]; rfl,
    word2 Ask.amount (s.readU64 (data + 1)) (by decide) (word _ _ (by member)),
    word2 Ask.minOut (s.readU64 (data + 9)) (by decide) (word _ _ (by member)),
    word2 Ask.maxForfeit 0 (by decide) (word _ _ (by member))] at rec
  refine ⟨checks, ⟨len4, key4⟩, ?_, b.toUInt8, rec⟩
  -- the counter of the pool stays as `raise` left it
  have a1own : readPubkey T (a 1 + 40) = readPubkey s program := by
    have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
    refine (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans ((u20.key (by omega) (by omega)).trans isPool.1)
  have k1 := l1.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdT) a1own
  have k2 := l12.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdc) ((k1.owner a1big.2).trans a1own)
  have far : (a 1 + 88 + Pool.pendingDepositQuote).toNat + 8 ≤ (a 4 + 88).toNat ∨
      (a 4 + 88).toNat + 208 ≤ (a 1 + 88 + Pool.pendingDepositQuote).toNat := by
    have e : (a 4 + 88).toNat = (a 4).toNat + 88 := plus (by simp; omega)
    have : extent = 10328 := rfl
    omega
  have last : f.readU64 (a 1 + 88 + Pool.pendingDepositQuote) = T.readU64 (a 1 + 88 + Pool.pendingDepositQuote) :=
    (wr.r64 far (by omega)).trans ((k2.word a1big.2 (by decide)).trans (k1.word a1big.2 (by decide)))
  change (f.readU64 (a 1 + 88 + Pool.pendingDepositQuote)).toNat = _
  rw [last, eT, SvmState.readU64_writeU64_same]
  exact fits

/-- **RequestDeposit.** On success it gives the orders that create the request account (208 bytes; the account at
    position 0 pays what the address still lacks of `fund` lamports, as the instruction names it) and then one order of
    the Token program: the named amount from the account at position 5 to the pool's deposit escrow, on the signature
    of the account at position 0. The record that it leaves holds what the signed instruction and these accounts name. -/
theorem request_deposit {arr data program : UInt64} {s : SvmState} (i : Input s arr 11) (room : 4096 ≤ s.stackSp.toNat)
    (nd : Near s data) (dd : DataKept s data arr 11) (dp : DataKept s (program - 1) arr 11)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 0) ∨ x = s.readU64 (arr + 8 * 1) ∨ x = s.readU64 (arr + 8 * 5) ∨
      x = s.readU64 (arr + 8 * 6) ∨ x = s.readU64 (arr + 8 * 9) ∨ x = s.readU64 (arr + 8 * 10)))
    (ids : DistinctIds (readPubkey s program)) (sys : readPubkey s program ≠ ⟨0, 0, 0, 0⟩) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let amount := s.readU64 (data + 1)
    Runs (creation (a 10) (a 0) (a 4) (s.readU64 (a 4 + 72)) (s.readU64 (data + 21)) requestSize (readPubkey s program) ++
        [Asks ⟨a 9, a 5, a 8, a 3, a 0, amount⟩])
      (fun t => Deposited s t program data a)
      (requestDeposit arr data program) s := by
  intro a amount
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 11) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  unfold requestDeposit startAsk
  simp only [bind_next]
  refine .next fun _ t1 k1 => ?_
  obtain ⟨e1, signed⟩ := asker_ok k1
  subst t1
  refine next_arr i (Uses.refl _).ran (by decide) <| .next fun pp t1 k2 => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok k2 (by omega)
  refine .next fun _ t2 k3 => ?_
  have z := checkDeposit_ok k3
  dsimp only at z
  obtain ⟨e2, c⟩ := z
  subst t2
  refine .next fun ask t3 al => ?_
  have q1 := u1.room; have q1' := u1.low
  obtain ⟨ea, esp, ua⟩ := alloc_ok al (by decide) (by change 144 ≤ _; omega)
  have n144 : Ask.block.toNat = 144 := rfl
  rw [n144] at ea
  obtain ⟨cm, ce, csm, cq, ct, csys, camt, cact, cqa, csa, cun⟩ := c
  have big (k : UInt64) (h : k.toNat < 11) : ACC_MEM_LO.toNat ≤ (a k).toNat ∧ (a k).toNat < 2 ^ 62 := in' k h
  have p88 : (a 1 + 88).toNat = (a 1).toNat + 88 := by
    have := big 1 (by decide)
    exact plus (by simp; omega)
  have u3 := u1.trans ua
  have base : t3.stackSp.toNat = ask.toNat := congrArg UInt64.toNat esp
  have above : ask.toNat + 144 ≤ s.stackSp.toNat := by omega
  have w152 : ask.toNat + 152 < ACC_MEM_LO.toNat := by omega
  have w : ask.toNat + 152 < 2 ^ 64 := by omega
  have low : s.stackSp.toNat ≤ ask.toNat + 328 := by omega
  refine .next fun _ t4 k4 => ?_
  obtain ⟨u4, sp4⟩ := time_uses k4 u3 (by omega) above top
  have sp4' : t4.stackSp.toNat ≤ ask.toNat := by omega
  have hd4 : t4.cpiHandler = s.cpiHandler := by
    rw [handler_ok k4, handler_ok al, handler_ok k3, handler_ok k2, handler_ok k1]
  refine next_arr i u4.ran (j := 0) (by decide) ?_
  refine next_put u4 (Has.nil t4 ask) w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t5 u5 c5 sp5' h5 => ?_
  have hd5 : t5.cpiHandler = s.cpiHandler := c5.trans hd4
  have sp5 : t5.stackSp.toNat ≤ ask.toNat := by rw [sp5']; exact sp4'
  refine next_arr i u5.ran (j := 1) (by decide) ?_
  refine next_put u5 h5 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t6 u6 c6 sp6' h6 => ?_
  have hd6 : t6.cpiHandler = s.cpiHandler := c6.trans hd5
  have sp6 : t6.stackSp.toNat ≤ ask.toNat := by rw [sp6']; exact sp5
  refine next_arr i u6.ran (j := 4) (by decide) ?_
  refine next_put u6 h6 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t7 u7 c7 sp7' h7 => ?_
  have hd7 : t7.cpiHandler = s.cpiHandler := c7.trans hd6
  have sp7 : t7.stackSp.toNat ≤ ask.toNat := by rw [sp7']; exact sp6
  refine next_put u7 h7 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t8 u8 c8 sp8' h8 => ?_
  have hd8 : t8.cpiHandler = s.cpiHandler := c8.trans hd7
  have sp8 : t8.stackSp.toNat ≤ ask.toNat := by rw [sp8']; exact sp7
  refine .next fun x9 v9 l9 => ?_
  obtain ⟨e9, rfl⟩ := load64_ok.mp l9
  have d9 : x9 = s.readU64 (data + 1) := e9.trans (u8.word nd (by decide))
  rw [d9]
  refine next_put u8 h8 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t9 u9 c9 sp9' h9 => ?_
  have hd9 : t9.cpiHandler = s.cpiHandler := c9.trans hd8
  have sp9 : t9.stackSp.toNat ≤ ask.toNat := by rw [sp9']; exact sp8
  refine .next fun x10 v10 l10 => ?_
  obtain ⟨e10, rfl⟩ := load64_ok.mp l10
  have d10 : x10 = s.readU64 (data + 9) := e10.trans (u9.word nd (by decide))
  rw [d10]
  refine next_put u9 h9 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t10 u10 c10 sp10' h10 => ?_
  have hd10 : t10.cpiHandler = s.cpiHandler := c10.trans hd9
  have sp10 : t10.stackSp.toNat ≤ ask.toNat := by rw [sp10']; exact sp9
  refine next_arr i u10.ran (j := 5) (by decide) ?_
  refine next_put u10 h10 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t11 u11 c11 sp11' h11 => ?_
  have hd11 : t11.cpiHandler = s.cpiHandler := c11.trans hd10
  have sp11 : t11.stackSp.toNat ≤ ask.toNat := by rw [sp11']; exact sp10
  refine next_arr i u11.ran (j := 6) (by decide) ?_
  refine next_put u11 h11 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t12 u12 c12 sp12' h12 => ?_
  have hd12 : t12.cpiHandler = s.cpiHandler := c12.trans hd11
  have sp12 : t12.stackSp.toNat ≤ ask.toNat := by rw [sp12']; exact sp11
  refine next_arr i u12.ran (j := 10) (by decide) ?_
  refine next_put u12 h12 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t13 u13 c13 sp13' h13 => ?_
  have hd13 : t13.cpiHandler = s.cpiHandler := c13.trans hd12
  have sp13 : t13.stackSp.toNat ≤ ask.toNat := by rw [sp13']; exact sp12
  refine .next fun x14 v14 l14 => ?_
  obtain ⟨e14, rfl⟩ := load32_ok.mp l14
  have d14 : x14 = s.readU32 (data + 17) := by
    rw [e14, half, half, u13.word nd (by decide)]
  rw [d14]
  refine next_put u13 h13 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t14 u14 c14 sp14' h14 => ?_
  have hd14 : t14.cpiHandler = s.cpiHandler := c14.trans hd13
  have sp14 : t14.stackSp.toNat ≤ ask.toNat := by rw [sp14']; exact sp13
  refine next_put u14 h14 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t15 u15 c15 sp15' h15 => ?_
  have hd15 : t15.cpiHandler = s.cpiHandler := c15.trans hd14
  have sp15 : t15.stackSp.toNat ≤ ask.toNat := by rw [sp15']; exact sp14
  refine next_put u15 h15 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t16 u16 c16 sp16' h16 => ?_
  have hd16 : t16.cpiHandler = s.cpiHandler := c16.trans hd15
  have sp16 : t16.stackSp.toNat ≤ ask.toNat := by rw [sp16']; exact sp15
  refine next_put u16 h16 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t17 u17 c17 sp17' h17 => ?_
  have hd17 : t17.cpiHandler = s.cpiHandler := c17.trans hd16
  have sp17 : t17.stackSp.toNat ≤ ask.toNat := by rw [sp17']; exact sp16
  refine next_put u17 h17 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t18 u18 c18 sp18' h18 => ?_
  have hd18 : t18.cpiHandler = s.cpiHandler := c18.trans hd17
  have sp18 : t18.stackSp.toNat ≤ ask.toNat := by rw [sp18']; exact sp17
  refine .next fun x19 v19 l19 => ?_
  obtain ⟨e19, rfl⟩ := load64_ok.mp l19
  have d19 : x19 = s.readU64 (data + 21) := e19.trans (u18.word nd (by decide))
  rw [d19]
  refine next_put u18 h18 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t19 u19 c19 sp19' h19 => ?_
  have hd19 : t19.cpiHandler = s.cpiHandler := c19.trans hd18
  have sp19 : t19.stackSp.toNat ≤ ask.toNat := by rw [sp19']; exact sp18
  refine .next fun _ t20 k20 => ?_
  have q4 := u19.room; have q4' := u19.low
  have req19 : t19.readU64 (ask + 16) = a 4 := h19.get (off := Ask.request) (v := a 4) (by member)
  obtain ⟨⟨v, b, e20, usv⟩, len0, own0⟩ := request_free k20 (by omega) sp19 w152 (by rw [req19]; exact in' 4 (by decide))
  have a4big := big 4 (by decide)
  have a1big := big 1 (by decide)
  have len4 : s.readU64 (a 4 + 80) = 0 := by
    have e : (a 4 + 80).toNat = (a 4).toNat + 80 := plus (by simp; omega)
    rw [req19, u19.r64 (by omega) (by omega)] at len0
    exact len0
  have key4 : readPubkey s (a 4 + 40) = ⟨0, 0, 0, 0⟩ := by
    have e : (a 4 + 40).toNat = (a 4).toNat + 40 := plus (by simp; omega)
    rw [req19, u19.key (by omega) (by omega)] at own0
    exact own0
  have hv : v.writeU64 (ask + 120) b = t20 := e20.symm
  have e120 : (ask + 120).toNat = ask.toNat + 120 := plus (n := 120) (by simp; omega)
  have x20 := wrote64 v (p := ask + 120) (v := b) (by omega)
  have u20 : Uses 600 s t20 := by
    rw [e20]
    exact ((u19.trans usv).wrote x20 (by omega))
  have hd20 : t20.cpiHandler = s.cpiHandler := (handler_ok k20).trans hd19
  have sp20 : t20.stackSp.toNat ≤ ask.toNat := by
    rw [e20, x20.sp]
    exact Nat.le_trans usv.low sp19
  have h20 := Has.put (off := Ask.bump) (v := b) (h19.keep w fun x lx hx => usv.mem x (by have := sp19; omega)) w (by decide) (by disjoint)
  change Has (v.writeU64 (ask + 120) b) ask _ at h20
  rw [← e20] at h20
  have same (k : UInt64) (l : k.toNat < 11) : t1.readU64 (arr + 8 * k) = s.readU64 (arr + 8 * k) := i.same u1.ran k l
  have n (k : UInt64) (l : k.toNat < 11) := near (in' k l) top
  have name (k o : UInt64) (l : k.toNat < 11) (lo : o.toNat ≤ 4096) : readPubkey t1 (a k + o) = readPubkey s (a k + o) := u1.name (n k l).1 lo
  have field (k o : UInt64) (l : k.toNat < 11) (lo : o.toNat ≤ 4096) : readPubkey t1 (a k + 88 + o) = readPubkey s (a k + 88 + o) := u1.name (n k l).2 lo
  have checks : DepositChecks s program data a := by
    rw [same 2 (by decide)] at cm cact
    rw [same 3 (by decide)] at ce
    rw [same 7 (by decide)] at csm csa
    rw [same 8 (by decide)] at cq cqa
    rw [same 9 (by decide)] at ct
    rw [same 10 (by decide)] at csys
    rw [same 5 (by decide)] at cqa
    rw [same 6 (by decide)] at csa cun
    rw [same 0 (by decide)] at cqa csa
    change readPubkey t1 (a 2 + 8) = readPubkey t1 (a 1 + 88 + Pool.market) at cm
    change readPubkey t1 (a 3 + 8) = readPubkey t1 (a 1 + 88 + Pool.depositEscrow) at ce
    change readPubkey t1 (a 7 + 8) = readPubkey t1 (a 1 + 88 + Pool.shareMint) at csm
    change readPubkey t1 (a 8 + 8) = quoteMint at cq
    change readPubkey t1 (a 9 + 8) = tokenProgram at ct
    change readPubkey t1 (a 10 + 8) = ⟨0, 0, 0, 0⟩ at csys
    change readPubkey t1 (a 2 + 40) = coreProgram ∧ t1.readU8 (a 2 + 88 + Mkt.status) = 0 at cact
    change readPubkey t1 (a 5 + 40) = tokenProgram ∧ readPubkey t1 (a 5 + 88) = readPubkey t1 (a 8 + 8) ∧
      readPubkey t1 (a 5 + 88 + Tok.owner) = readPubkey t1 (a 0 + 8) at cqa
    change readPubkey t1 (a 6 + 40) = tokenProgram ∧ readPubkey t1 (a 6 + 88) = readPubkey t1 (a 7 + 8) ∧
      readPubkey t1 (a 6 + 88 + Tok.owner) = readPubkey t1 (a 0 + 8) at csa
    change t1.readU32 (a 6 + 88 + Tok.delegate) = 0 ∧ t1.readU32 (a 6 + 88 + Tok.closeAuthority) = 0 at cun
    rw [name 2 8 (by decide) (by decide), field 1 Pool.market (by decide) (by decide)] at cm
    rw [name 3 8 (by decide) (by decide), field 1 Pool.depositEscrow (by decide) (by decide)] at ce
    rw [name 7 8 (by decide) (by decide), field 1 Pool.shareMint (by decide) (by decide)] at csm
    rw [name 8 8 (by decide) (by decide)] at cq
    rw [name 9 8 (by decide) (by decide)] at ct
    rw [name 10 8 (by decide) (by decide)] at csys
    rw [u1.word nd (by decide)] at camt
    rw [name 2 40 (by decide) (by decide), u1.byte (n 2 (by decide)).2 (by decide)] at cact
    rw [name 5 40 (by decide) (by decide), name 5 88 (by decide) (by decide), name 8 8 (by decide) (by decide),
      field 5 Tok.owner (by decide) (by decide), name 0 8 (by decide) (by decide)] at cqa
    rw [name 6 40 (by decide) (by decide), name 6 88 (by decide) (by decide), name 7 8 (by decide) (by decide),
      field 6 Tok.owner (by decide) (by decide), name 0 8 (by decide) (by decide)] at csa
    rw [half, half, u1.word (n 6 (by decide)).2 (by decide), u1.word (n 6 (by decide)).2 (by decide), ← half, ← half] at cun
    exact ⟨signed, isPool, cm, ce, csm, cq, ct, csys, camt, cact, cqa, csa, cun⟩
  exact deposit_rest i room nd dd dp sh keys ids sys checks len4 key4 u20 sp20 above low hd20 h20

end PerpUpG0003.LpRequests
