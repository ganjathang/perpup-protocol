/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A transfer that the user signs is accepted: `tokenTransferChecked` lays out the call and the Token program takes it
  (`TokenTakes`). The user signed the instruction, so no seeds are laid.
-/
import PerpUpG0004.TransferAccepts
import PerpUpG0004.LpAsked

set_option autoImplicit false

namespace PerpUpG0004.UserPays

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.TokenTakes PerpUpG0004.TransferAccepts PerpUpG0004.LpAsked

/-- The four descriptions, written one after the other, are read back as the accounts stood at the start. -/
theorem infos_ready {token source mint dest user amount b : UInt64} {s s0 s1 s2 s3 s4 u : SvmState} (bound : b.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (a1 : Account source) (a2 : Account mint) (a3 : Account dest) (a4 : Account user)
    (i1 : writeAccountInfo (b + 104) source s0 = .ok () s1) (i2 : writeAccountInfo (b + 160) mint s1 = .ok () s2)
    (i3 : writeAccountInfo (b + 216) dest s2 = .ok () s3) (i4 : writeAccountInfo (b + 272) user s3 = .ok () s4)
    (h0 : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = s.mem x)
    (late : ∀ x : UInt64, b.toNat + 104 ≤ x.toNat ∧ x.toNat < b.toNat + 328 → u.mem x = s4.mem x) :
    InfosReady s u (b + 104) (views ⟨token, source, mint, dest, user, amount⟩) := by
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have at_ (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b104 : (b + 104).toNat = b.toNat + 104 := at_ 104 (by decide)
  have b160 : (b + 160).toNat = b.toNat + 160 := at_ 160 (by decide)
  have b216 : (b + 216).toNat = b.toNat + 216 := at_ 216 (by decide)
  have b272 : (b + 272).toNat = b.toNat + 272 := at_ 272 (by decide)
  have w1 := (info_ i1 (by omega)).2
  have w2 := (info_ i2 (by omega)).2
  have w3 := (info_ i3 (by omega)).2
  have w4 := (info_ i4 (by omega)).2
  have h1 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s1.mem x = s.mem x := (w1.mem x (by omega)).trans (h0 x l)
  have h2 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s2.mem x = s.mem x := (w2.mem x (by omega)).trans (h1 x l)
  have h3 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s3.mem x = s.mem x := (w3.mem x (by omega)).trans (h2 x l)
  have r1 := info_ready i1 (by omega) a1 h0
  have r2 := info_ready i2 (by omega) a2 h1
  have r3 := info_ready i3 (by omega) a3 h2
  have r4 := info_ready i4 (by omega) a4 h3
  have k4 := read_back r4 fun x l => late x (by omega)
  have k3 := read_back r3 fun x l => (late x (by omega)).trans (w4.mem x (by omega))
  have k2 := read_back r2 fun x l => (late x (by omega)).trans ((w4.mem x (by omega)).trans (w3.mem x (by omega)))
  have k1 := read_back r1 fun x l => (late x (by omega)).trans ((w4.mem x (by omega)).trans ((w3.mem x (by omega)).trans (w2.mem x (by omega))))
  exact four_ready (by omega) k1 k2 k3 k4

/-- The ten bytes of the transfer, and what they change. -/
theorem data_written {b amount : UInt64} {s0 d : SvmState} (wb : b.toNat + 344 < 2 ^ 64)
    (ed : d = ((s0.writeU8 (b + 328) 12).writeU64 (b + 328 + 1) amount).writeU8 (b + 328 + 9) 6) :
    Wrote (b.toNat + 328) 10 s0 d ∧ OnlyMem s0 d ∧ d.readU8 (b + 328) = 12 ∧ d.readU64 (b + 328 + 1) = amount ∧ d.readU8 (b + 328 + 9) = 6 := by
  have at_ (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b328 : (b + 328).toNat = b.toNat + 328 := at_ 328 (by decide)
  have b329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [UInt64.add_assoc]; exact at_ 329 (by decide)
  have b337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [UInt64.add_assoc]; exact at_ 337 (by decide)
  rw [ed]
  refine ⟨(((wrote8 _).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))).also ((wrote8 _).wide (by omega) (by omega)),
    rfl, ?_, ?_, by simp [SvmState.readU8, SvmState.writeU8]⟩
  · show SvmState.mem _ _ = _
    rw [(wrote8 _).mem _ (by omega), (wrote64 _ (by omega)).mem _ (by omega)]; simp [SvmState.writeU8]
  · rw [(wrote8 _).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]

/-- The call of a transfer as the user's program lays it out, from the state `d` with the data: what the block says, and that
    nothing else changes. -/
theorem call_laid {token source mint dest user amount b : UInt64} {d s1 s2 s3 s4 s5 s6 s7 s8 u : SvmState} (wb : b.toNat + 344 < 2 ^ 64)
    (m1 : writeMeta (b + 40) source 1 0 d = .ok () s1) (m2 : writeMeta (b + 56) mint 0 0 s1 = .ok () s2)
    (m3 : writeMeta (b + 72) dest 1 0 s2 = .ok () s3) (m4 : writeMeta (b + 88) user 0 1 s3 = .ok () s4)
    (i1 : writeAccountInfo (b + 104) source s4 = .ok () s5) (i2 : writeAccountInfo (b + 160) mint s5 = .ok () s6)
    (i3 : writeAccountInfo (b + 216) dest s6 = .ok () s7) (i4 : writeAccountInfo (b + 272) user s7 = .ok () s8)
    (hd : writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10 s8 = .ok () u) :
    Laid u b ⟨token, source, mint, dest, user, amount⟩ ∧ Head u b (token + 8) (b + 40) 4 (b + 328) 10 ∧
      Wrote (b.toNat + 40) 64 d s4 ∧ Wrote (b.toNat + 104) 224 s4 s8 ∧ Wrote b.toNat 40 s8 u ∧ OnlyMem d u := by
  have at_ (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have b56 : (b + 56).toNat = b.toNat + 56 := at_ 56 (by decide)
  have b72 : (b + 72).toNat = b.toNat + 72 := at_ 72 (by decide)
  have b88 : (b + 88).toNat = b.toNat + 88 := at_ 88 (by decide)
  have b104 : (b + 104).toNat = b.toNat + 104 := at_ 104 (by decide)
  have b160 : (b + 160).toNat = b.toNat + 160 := at_ 160 (by decide)
  have b216 : (b + 216).toNat = b.toNat + 216 := at_ 216 (by decide)
  have b272 : (b + 272).toNat = b.toNat + 272 := at_ 272 (by decide)
  obtain ⟨en, wm⟩ := four_entries (by omega) m1 m2 m3 m4
  obtain ⟨la, wi⟩ := four_infos (by omega) i1 i2 i3 i4
  obtain ⟨head, wh⟩ := head_ok hd (by omega)
  have ti := wi.touched
  have laid8 : Laid s8 b ⟨token, source, mint, dest, user, amount⟩ :=
    ⟨⟨en.1.keep ti (by omega) fun x h => by omega, en.2.1.keep ti (by omega) fun x h => by omega, en.2.2.1.keep ti (by omega) fun x h => by omega,
      en.2.2.2.keep ti (by omega) fun x h => by omega⟩, la⟩
  have le (o : UInt64) (l : 48 ≤ o.toNat ∧ o.toNat ≤ 320) : u.readU64 (b + o) = s8.readU64 (b + o) := by
    have := at_ o (by omega); exact wh.r64 (by omega) (by omega)
  have j8 (x y : UInt64) (h : x + 8 = y) : b + x + 8 = b + y := by rw [UInt64.add_assoc, h]
  have th := wh.touched
  have laid : Laid u b ⟨token, source, mint, dest, user, amount⟩ :=
    ⟨⟨laid8.1.1.keep th (by omega) fun x h => by omega, laid8.1.2.1.keep th (by omega) fun x h => by omega,
      laid8.1.2.2.1.keep th (by omega) fun x h => by omega, laid8.1.2.2.2.keep th (by omega) fun x h => by omega⟩, by
      obtain ⟨-, l1, l2, l3, l4⟩ := laid8
      rw [j8 104 112 rfl] at l1 ⊢; rw [j8 160 168 rfl] at l2 ⊢; rw [j8 216 224 rfl] at l3 ⊢; rw [j8 272 280 rfl] at l4 ⊢
      exact ⟨(le 112 (by decide)).trans l1, (le 168 (by decide)).trans l2, (le 224 (by decide)).trans l3, (le 280 (by decide)).trans l4⟩⟩
  have oh : OnlyMem s8 u := by cases hd; rfl
  have only : OnlyMem d u := ((((((((meta_ m1 (by omega)).1.trans (meta_ m2 (by omega)).1).trans (meta_ m3 (by omega)).1).trans (meta_ m4 (by omega)).1).trans
    (info_ i1 (by omega)).1).trans (info_ i2 (by omega)).1).trans (info_ i3 (by omega)).1).trans (info_ i4 (by omega)).1).trans oh
  exact ⟨laid, head, wm, wi, wh, only⟩

/-- The steps of the call, one after the other, are the run of `transferBody`. -/
theorem body_runs {token source mint dest user amount p b : UInt64} {z4 s0 d s1 s2 s3 s4 s5 s6 s7 s8 u t : SvmState}
    (v1 : z4.readU64 (p + 0) = source) (v2 : z4.readU64 (p + 8) = mint) (v3 : z4.readU64 (p + 16) = dest) (v4 : z4.readU64 (p + 24) = user)
    (al : stackAlloc 344 z4 = .ok b s0) (ed : d = ((s0.writeU8 (b + 328) 12).writeU64 (b + 328 + 1) amount).writeU8 (b + 328 + 9) 6)
    (m1 : writeMeta (b + 40) source 1 0 d = .ok () s1) (m2 : writeMeta (b + 56) mint 0 0 s1 = .ok () s2)
    (m3 : writeMeta (b + 72) dest 1 0 s2 = .ok () s3) (m4 : writeMeta (b + 88) user 0 1 s3 = .ok () s4)
    (i1 : writeAccountInfo (b + 104) source s4 = .ok () s5) (i2 : writeAccountInfo (b + 160) mint s5 = .ok () s6)
    (i3 : writeAccountInfo (b + 216) dest s6 = .ok () s7) (i4 : writeAccountInfo (b + 272) user s7 = .ok () s8)
    (hd : writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10 s8 = .ok () u)
    (go : (do
      let rc ← sysInvokeSignedC b (b + 104) 4 0 0
      SolanaM.require (rc == 0) rc) u = .ok () t) : transferBody token p amount 6 0 z4 = .ok () t := by
  have j (p q r : UInt64) (e : p + q = r) : b + p + q = b + r := by rw [UInt64.add_assoc, e]
  unfold transferBody
  refine bind_ok.mpr ⟨_, z4, load64_ok.mpr ⟨v1.symm, rfl⟩, bind_ok.mpr ⟨_, z4, load64_ok.mpr ⟨v2.symm, rfl⟩, bind_ok.mpr ⟨_, z4,
    load64_ok.mpr ⟨v3.symm, rfl⟩, bind_ok.mpr ⟨_, z4, load64_ok.mpr ⟨v4.symm, rfl⟩, bind_ok.mpr ⟨b, s0, al, ?_⟩⟩⟩⟩⟩
  rw [j 40 16 56 rfl, j 40 32 72 rfl, j 40 48 88 rfl, j 104 56 160 rfl, j 104 112 216 rfl, j 104 168 272 rfl]
  refine bind_ok.mpr ⟨(), _, store8_ok.mpr rfl, bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, bind_ok.mpr ⟨(), d, store8_ok.mpr (by rw [UInt64.add_zero]; exact ed), ?_⟩⟩⟩
  refine bind_ok.mpr ⟨_, _, m1, bind_ok.mpr ⟨_, _, m2, bind_ok.mpr ⟨_, _, m3, bind_ok.mpr ⟨_, _, m4, ?_⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_, _, i1, bind_ok.mpr ⟨_, _, i2, bind_ok.mpr ⟨_, _, i3, bind_ok.mpr ⟨_, _, i4, bind_ok.mpr ⟨_, _, hd, go⟩⟩⟩⟩⟩

/-- **A transfer signed by the user is accepted.** The transfer can be made (`Can`), its four accounts are different accounts of the
    instruction (`Four`, `Reach`) and the user signed. It changes nothing but new stack and the two balances. -/
theorem user_pays {token source mint dest user amount : UInt64} {s : SvmState} (can : Can s ⟨token, source, mint, dest, user, amount⟩)
    (four : Four s ⟨token, source, mint, dest, user, amount⟩) (reach : Reach s ⟨token, source, mint, dest, user, amount⟩)
    (signed : SplTokenSpecs.accCallerSigner s user = true) (answers : TokenAnswers s.cpiHandler) (room : 376 < s.stackSp.toNat)
    (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t, tokenTransferChecked token source mint dest user amount 6 s = .ok () t ∧
      ∀ y, s.stackSp.toNat ≤ y.toNat → Beyond ⟨token, source, mint, dest, user, amount⟩ y → t.mem y = s.mem y := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have a1 : Account source := four.all _ (by simp [views])
  have a2 : Account mint := four.all _ (by simp [views])
  have a3 : Account dest := four.all _ (by simp [views])
  have a4 : Account user := four.all _ (by simp [views])
  -- the list of the four accounts
  obtain ⟨p, z0, al0⟩ : ∃ p z, stackAlloc 32 s = .ok p z := ⟨_, _, rfl⟩
  obtain ⟨z1, p1⟩ : ∃ z, storeU64 p 0 source z0 = .ok () z := ⟨_, rfl⟩
  obtain ⟨z2, p2⟩ : ∃ z, storeU64 p 8 mint z1 = .ok () z := ⟨_, rfl⟩
  obtain ⟨z3, p3⟩ : ∃ z, storeU64 p 16 dest z2 = .ok () z := ⟨_, rfl⟩
  obtain ⟨z4, p4⟩ : ∃ z, storeU64 p 24 user z3 = .ok () z := ⟨_, rfl⟩
  have r0 : Rest { s with stackSp := p } z4 := by cases al0; cases p1; cases p2; cases p3; cases p4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e0, sp0, us0⟩ := alloc_ok al0 (by decide) (by simp; omega)
  have n32 : (32 : UInt64).toNat = 32 := rfl
  rw [n32] at e0 us0
  obtain ⟨w0, -, v1, v2, v3, v4⟩ := four_words (by omega) p1 p2 p3 p4
  have u4 : Uses 32 s z4 := us0.wrote w0 (by omega)
  -- the call
  obtain ⟨b, s0, al⟩ : ∃ b z, stackAlloc 344 z4 = .ok b z := ⟨_, _, rfl⟩
  have sp4 : z4.stackSp = p := w0.sp.trans sp0
  have r1 : s0.mem = z4.mem ∧ Rest { z4 with stackSp := b } s0 := by cases al; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by rw [sp4]; simp; omega)
  have n344 : (344 : UInt64).toNat = 344 := rfl
  rw [n344, sp4] at e
  have at_ (o : UInt64) (l : o.toNat ≤ 343) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b328 : (b + 328).toNat = b.toNat + 328 := at_ 328 (by decide)
  have b329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [UInt64.add_assoc]; exact at_ 329 (by decide)
  have b337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [UInt64.add_assoc]; exact at_ 337 (by decide)
  obtain ⟨d, ed⟩ : ∃ d, d = ((s0.writeU8 (b + 328) 12).writeU64 (b + 328 + 1) amount).writeU8 (b + 328 + 9) 6 := ⟨_, rfl⟩
  obtain ⟨wd, od, dat⟩ := data_written (by omega) ed
  obtain ⟨s1, m1⟩ : ∃ t, writeMeta (b + 40) source 1 0 d = .ok () t := ⟨_, rfl⟩
  obtain ⟨s2, m2⟩ : ∃ t, writeMeta (b + 56) mint 0 0 s1 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s3, m3⟩ : ∃ t, writeMeta (b + 72) dest 1 0 s2 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s4, m4⟩ : ∃ t, writeMeta (b + 88) user 0 1 s3 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s5, i1⟩ : ∃ t, writeAccountInfo (b + 104) source s4 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s6, i2⟩ : ∃ t, writeAccountInfo (b + 160) mint s5 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s7, i3⟩ : ∃ t, writeAccountInfo (b + 216) dest s6 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s8, i4⟩ : ∃ t, writeAccountInfo (b + 272) user s7 = .ok () t := ⟨_, rfl⟩
  obtain ⟨u, hd⟩ : ∃ t, writeInstruction b (token + 8) (b + 40) 4 (b + 328) 10 s8 = .ok () t := ⟨_, rfl⟩
  obtain ⟨laid, head, wm, wi, wh, mem⟩ := call_laid (amount := amount) (by omega) m1 m2 m3 m4 i1 i2 i3 i4 hd
  have only := (od.trans mem).rest
  have after (x : UInt64) (l : b.toNat + 328 ≤ x.toNat) : u.mem x = d.mem x :=
    (wh.mem x (by omega)).trans ((wi.mem x (by omega)).trans (wm.mem x (by omega)))
  have code : u.readU8 (b + 328) = 12 ∧ u.readU64 (b + 328 + 1) = amount ∧ u.readU8 (b + 328 + 9) = 6 :=
    ⟨(after _ (by omega)).trans dat.1, (read64_same (by omega) fun x l _ => after x (by omega)).trans dat.2.1, (after _ (by omega)).trans dat.2.2⟩
  have up (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : s0.mem x = s.mem x := (congrFun r1.1 x).trans (u4.mem x l)
  have far (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : u.mem x = s.mem x :=
    (after x (by omega)).trans ((wd.mem x (by omega)).trans (up x l))
  have low' (x : UInt64) (l : x.toNat < b.toNat) : u.mem x = s.mem x := by
    have h0 : z4.mem x = z0.mem x := w0.mem x (by omega)
    have h1 : z0.mem = s.mem := by cases al0; rfl
    exact (wh.mem x (by omega)).trans ((wi.mem x (by omega)).trans ((wm.mem x (by omega)).trans ((wd.mem x (by omega)).trans
      ((congrFun r1.1 x).trans (h0.trans (congrFun h1 x))))))
  have frame : CpiScratchFrame b s.stackSp s u := {
    sp := only.sp.trans sp
    handler := only.handler.trans (r1.2.handler.trans r0.handler)
    caller := only.caller.trans (r1.2.caller.trans r0.caller)
    txAlloc := only.txAlloc.trans (r1.2.txAlloc.trans r0.txAlloc)
    slot := only.slot.trans (r1.2.slot.trans r0.slot)
    trace := only.trace.trans (r1.2.trace.trans r0.trace)
    privileges := only.privileges.trans (r1.2.privileges.trans r0.privileges)
    origDataLens := only.lens.trans (r1.2.lens.trans r0.lens)
    sysvars := only.sysvars.trans (r1.2.sysvars.trans r0.sysvars)
    outside := fun x l => l.elim (low' x) (far x) }
  have infos := infos_ready (s := s) (u := u) (token := token) (amount := amount) (by omega) a1 a2 a3 a4 i1 i2 i3 i4
    (fun x l => (wm.mem x (by omega)).trans ((wd.mem x (by omega)).trans (up x (by omega)))) fun x l => wh.mem x (by omega)
  obtain ⟨t, go, kept, -⟩ := goes_out (g := 0) (k := 0) (n := 376) can four reach answers (by omega) (by decide) low (by omega) frame laid head code infos (.inl signed) rfl
    (only.linked.trans (r1.2.linked.trans (r0.linked.trans reach.linked))) (only.baseline.trans (r1.2.baseline.trans (r0.baseline.trans reach.baseline)))
  refine ⟨t, ?_, fun y l f => (kept y f).trans (far y l)⟩
  have body := body_runs v1 v2 v3 v4 al ed m1 m2 m3 m4 i1 i2 i3 i4 hd go
  unfold tokenTransferChecked
  exact bind_ok.mpr ⟨p, z0, al0, bind_ok.mpr ⟨_, _, p1, bind_ok.mpr ⟨_, _, p2, bind_ok.mpr ⟨_, _, p3, bind_ok.mpr ⟨_, _, p4, body⟩⟩⟩⟩⟩

end PerpUpG0004.UserPays
