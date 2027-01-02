/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The phase byte of a curve through the instructions that other files say nothing about: `finalize`, which ends the handover,
  the sweep of a curve in any phase, and `openCurve`, which starts only where no account is.
-/
import PerpUpG0004.HandoverMoney
import PerpUpG0004.Curve.Program

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurvePhase

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
  PerpUpG0004.CurveHandlers PerpUpG0004.CallFrame
open PerpUpG0004.CallRules (At KeyApart)
open PerpUpG0004.HandoverMoney (transfer_frame grow)

/-! ### How far the stack pointer moves -/

/-- An accepted run of `f` takes at most `k` bytes of stack and gives none back, whatever it writes and calls. -/
class Sinks {α : Type} (f : SolanaM α) (k : outParam Nat) : Prop where
  sp : ∀ (s : SvmState) (a : α) (t : SvmState), k ≤ s.stackSp.toNat → f s = .ok a t →
    t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + k

theorem Sinks.upto {α : Type} {f : SolanaM α} {j k : Nat} (i : Sinks f j) (h : j ≤ k) : Sinks f k := ⟨fun s a t r e => by
  have := i.sp s a t (by omega) e; omega⟩

theorem Sinks.level {α : Type} {f : SolanaM α} (h : ∀ s a t, f s = .ok a t → t.stackSp = s.stackSp) : Sinks f 0 :=
  ⟨fun s a t _ e => by rw [h s a t e]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

instance sinks_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) {j k : Nat} [i : Sinks m j] [n : ∀ a, Sinks (f a) k] :
    Sinks (m >>= f) (j + k) := ⟨fun s a t r e => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp e
  have p := i.sp s x u (by omega) h1
  have q := (n x).sp u a t (by omega) h2
  omega⟩
instance {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) {j k : Nat} [i : Sinks f j] [n : Sinks g k] :
    Sinks (if c then f else g) (j + k) := by
  split
  · exact i.upto (by omega)
  · exact n.upto (by omega)
instance (priority := low) {α : Type} (f : SolanaM α) [i : Reads f] : Sinks f 0 := .level fun s a t e => by rw [i.same s a t e]
instance (n : UInt64) : Sinks (stackAlloc n) ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat := ⟨fun s a t r e => by
  change SvmStep.ok (s.stackSp - _) { s with stackSp := s.stackSp - _ } = _ at e
  cases e
  show (s.stackSp - _).toNat ≤ _ ∧ _ ≤ (s.stackSp - _).toNat + _
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr r)]
  omega⟩
instance (p o : UInt64) (v : UInt8) : Sinks (storeU8 p o v) 0 := .level fun _ _ _ e => by cases e; rfl
instance (p o : UInt64) (v : UInt16) : Sinks (storeU16 p o v) 0 := .level fun _ _ _ e => by cases e; rfl
instance (p o : UInt64) (v : UInt32) : Sinks (storeU32 p o v) 0 := .level fun _ _ _ e => by cases e; rfl
instance (p o v : UInt64) : Sinks (storeU64 p o v) 0 := .level fun _ _ _ e => by cases e; rfl
instance (p v : UInt64) : Sinks (rawStoreU64 p v) 0 := .level fun _ _ _ e => by cases e; rfl
instance (p q : UInt64) : Sinks (pubkeyCopy p q) 0 := by unfold pubkeyCopy; infer_instance
instance (v n o : UInt64) : Sinks (sysSha256 v n o) 0 := .level fun s a t h => by
  unfold sysSha256 at h
  split at h
  · cases h
  · simp only [SvmStep.ok.injEq] at h
    rw [← h.2]; exact (writeBytes_rest _ s o).1
instance (p : UInt64) : Sinks (sysGetClock p) 0 := .level fun s a t h => by
  unfold sysGetClock at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  · cases h; rfl
instance (ix infos n seeds q : UInt64) : Sinks (sysInvokeSignedC ix infos n seeds q) 0 := .level fun s rc t h => by
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat' split at h
  all_goals cases h; try rfl

instance (a : UInt64) : Reads (AccountView.lamports a) := by only_reads [AccountView.lamports]

theorem sinks_step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {j k : Nat} (i : Sinks m j) (n : ∀ a, Sinks (f a) k) :
    Sinks (m >>= f) (j + k) := inferInstance
theorem sinks_either {α : Type} {c : Prop} [Decidable c] {f g : SolanaM α} {j k : Nat} (i : Sinks f j) (n : Sinks g k) :
    Sinks (if c then f else g) (j + k) := inferInstance

/-- Bounds the stack that the functions named take, by the sum over their steps. -/
macro "sinks" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; (try dsimp only); exact Sinks.upto (by
      repeat' (first
        | intro _
        | with_reducible apply sinks_step
        | with_reducible apply sinks_either
        | infer_instance)) (by decide)))

instance (p a : UInt64) (w g : UInt8) : Sinks (writeMeta p a w g) 0 := by sinks [writeMeta]
instance (p a : UInt64) : Sinks (writeAccountInfo p a) 0 := by sinks [writeAccountInfo]
instance (p a b c d e : UInt64) : Sinks (writeInstruction p a b c d e) 0 := by sinks [writeInstruction]
instance (s i p l : UInt64) : Sinks (Curve.part s i p l) 0 := by sinks [Curve.part]
instance (s c : UInt64) : Sinks (curveSigner s c) 0 := by sinks [curveSigner, Curve.seedKey, Curve.signerFor]
instance (e o : UInt64) : Sinks (evidenceCommitment e o) 56 := by sinks [evidenceCommitment]
instance (v i o : UInt64) : Sinks (instructionAt v i o) 0 := by sinks [instructionAt]
instance (v p : UInt64) : Sinks (requireTopLevelLast v p) 32 := by sinks [requireTopLevelLast]
instance (s : UInt64) (t : UInt32) (b : UInt8) : Sinks (addressTail s t b) 0 := by sinks [addressTail]
instance (a e : UInt64) : Sinks (configRecord a e) 200 := by sinks [configRecord, configDiff]
instance (a c : UInt64) : Sinks (handoverRelease a c) 200 := by sinks [handoverRelease]
instance (a c : UInt64) : Sinks (finalizeShares a c) 0 := by sinks [finalizeShares, requireMintAuthority]
instance (a c : UInt64) : Sinks (finalizeMoney a c) 0 := by sinks [finalizeMoney]
instance (a c p : UInt64) : Sinks (finalizeChecks a c p) 400 := by sinks [finalizeChecks]

/-! ### The calls of `finalize` -/

/-- The loop that copies the tail bytes writes with one mask and takes no stack. -/
theorem copy_level (n dst src : UInt64) (k : Nat) : ∀ (i : UInt64) (s : SvmState) (a : Unit) (t : SvmState), (n - i).toNat = k →
    copyBytes dst src i n s = .ok a t → t.stackSp = s.stackSp := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro i s a t e h
    unfold copyBytes at h
    split at h
    · rename_i l
      obtain ⟨b, u, h1, k1⟩ := bind_ok.mp h
      obtain ⟨-, rfl⟩ := load8_ok.mp h1
      obtain ⟨_, v, h2, k2⟩ := bind_ok.mp k1
      have q := ih _ (e ▸ loop_step l) (i + 1) v a t rfl k2
      rw [q, store8_ok.mp h2]; rfl
    · rw [(pure_ok.mp h).2]
instance (dst src i n : UInt64) : Sinks (copyBytes dst src i n) 0 := .level fun s a t h => copy_level n dst src _ i s a t rfl h
instance (e a : UInt64) : Sinks (readOnlyMeta e a) 0 := by sinks [readOnlyMeta]
instance (s e i : UInt64) : Sinks (tailEntry s e i) 0 := by sinks [tailEntry]
instance (a b : UInt64) : Sinks (prefixInfos a b) 0 := by sinks [prefixInfos]
instance (a d o : UInt64) : Sinks (graduationData a d o) 0 := by sinks [graduationData]
instance (a d b : UInt64) : Sinks (graduationCall a d b) 0 := by sinks [graduationCall]
instance (a d b i m : UInt64) : Sinks (callVerifier a d b i m) 0 := by sinks [callVerifier]
instance (a b : UInt64) : Sinks (tail2 a b) 0 := by sinks [tail2]
instance (a b : UInt64) : Sinks (tail3 a b) 0 := by sinks [tail3]
instance (a b : UInt64) : Sinks (tail4 a b) 0 := by sinks [tail4]
instance (a b : UInt64) : Sinks (tail5 a b) 0 := by sinks [tail5]
instance (a b : UInt64) : Sinks (tail6 a b) 0 := by sinks [tail6]
instance (a b : UInt64) : Sinks (tail7 a b) 0 := by sinks [tail7]
instance (a b : UInt64) : Sinks (tail8 a b) 0 := by sinks [tail8]
instance (a b : UInt64) : Sinks (tail9 a b) 0 := by sinks [tail9]
instance (a b : UInt64) : Sinks (tail10 a b) 0 := by sinks [tail10]
instance (a b : UInt64) : Sinks (tail11 a b) 0 := by sinks [tail11]
instance (a b : UInt64) : Sinks (tail12 a b) 0 := by sinks [tail12]
instance (a b : UInt64) : Sinks (tail13 a b) 0 := by sinks [tail13]
instance (a b : UInt64) : Sinks (tail14 a b) 0 := by sinks [tail14]
instance (a b : UInt64) : Sinks (tail15 a b) 0 := by sinks [tail15]
instance (a b : UInt64) : Sinks (tail16 a b) 0 := by sinks [tail16]
instance (a d : UInt64) : Sinks (assertGraduation2 a d) 2752 := by sinks [assertGraduation2]
instance (a d : UInt64) : Sinks (assertGraduation3 a d) 2752 := by sinks [assertGraduation3]
instance (a d : UInt64) : Sinks (assertGraduation4 a d) 2752 := by sinks [assertGraduation4]
instance (a d : UInt64) : Sinks (assertGraduation5 a d) 2752 := by sinks [assertGraduation5]
instance (a d : UInt64) : Sinks (assertGraduation6 a d) 2752 := by sinks [assertGraduation6]
instance (a d : UInt64) : Sinks (assertGraduation7 a d) 2752 := by sinks [assertGraduation7]
instance (a d : UInt64) : Sinks (assertGraduation8 a d) 2752 := by sinks [assertGraduation8]
instance (a d : UInt64) : Sinks (assertGraduation9 a d) 2752 := by sinks [assertGraduation9]
instance (a d : UInt64) : Sinks (assertGraduation10 a d) 2752 := by sinks [assertGraduation10]
instance (a d : UInt64) : Sinks (assertGraduation11 a d) 2752 := by sinks [assertGraduation11]
instance (a d : UInt64) : Sinks (assertGraduation12 a d) 2752 := by sinks [assertGraduation12]
instance (a d : UInt64) : Sinks (assertGraduation13 a d) 2752 := by sinks [assertGraduation13]
instance (a d : UInt64) : Sinks (assertGraduation14 a d) 2752 := by sinks [assertGraduation14]
instance (a d : UInt64) : Sinks (assertGraduation15 a d) 2752 := by sinks [assertGraduation15]
instance (a d : UInt64) : Sinks (assertGraduation16 a d) 2752 := by sinks [assertGraduation16]
instance (a d c : UInt64) : Sinks (assertGraduation a d c) 42000 := by sinks [assertGraduation]
instance (a d o : UInt64) : Sinks (commitData a d o) 0 := by sinks [commitData]
instance (a d : UInt64) : Sinks (commitGraduation a d) 952 := by sinks [commitGraduation]

/-! ### The end of the handover -/

instance (a : UInt64) : Reads (Curve.requireSystem a) := by only_reads [Curve.requireSystem, systemKey]
instance (a : UInt64) : Reads (finalizeAccounts a) := by only_reads [finalizeAccounts]
instance (a b : UInt64) : Reads (finalizeCopied a b) := by only_reads [finalizeCopied, requireCoreAccount]

/-- **An accepted `finalize` ends the handover of the curve at account 0**: its record says handover at the entry, and graduated
    with an empty reserve at the exit, whatever the Verifier and the Register do with the two calls. -/
theorem finalize_ends {arr data program count : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (inp : Input s arr n) (some : 0 < n)
    (room : 100000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (h : finalize arr data program count s = .ok u t) :
    let c := s.readU64 (arr + 8 * 0) + 88
    s.readU8 (c + Crv.phase) = phaseHandover ∧ t.readU8 (c + Crv.phase) = phaseGraduated ∧ t.readU64 (c + Crv.reserve) = 0 := by
  intro c
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a0 := inp.acc 0 some
  have big : (s.readU64 (arr + 8 * 0)).toNat < 2 ^ 62 := a0.2
  have small : ACC_MEM_LO.toNat ≤ (s.readU64 (arr + 8 * 0)).toNat := a0.1
  have at' (o : UInt64) (l : o.toNat ≤ 512) : (c + o).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + o.toNat := record_at a0 l
  unfold finalize at h
  obtain ⟨_, x1, q1, h⟩ := bind_ok.mp h
  obtain rfl := (reads q1).symm
  obtain ⟨_, x2, q2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load64_ok.mp q2
  obtain rfl := q.symm
  obtain ⟨c', x3, q3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, us, -⟩ := curve_ok q3 (by omega)
  have r3 := us.room; have l3 := us.low
  obtain ⟨_, x4, q4, h⟩ := bind_ok.mp h
  have before : s.readU8 (c + Crv.phase) = phaseHandover := by
    have k := q4
    unfold finalizeChecks at k
    obtain ⟨ph, _, e, k⟩ := bind_ok.mp k
    obtain ⟨rfl, rfl⟩ := load8_ok.mp e
    obtain ⟨_, _, e, -⟩ := bind_ok.mp k
    have p8 := at' Crv.phase (by decide)
    rw [← us.r8 (p := c + Crv.phase) (by omega)]
    exact eq_of_beq (require_ok.mp e).1
  have w4 := Sinks.sp x3 _ x4 (by omega) q4
  obtain ⟨_, xc, qc, h⟩ := bind_ok.mp h
  obtain rfl := (reads qc).symm
  obtain ⟨_, x5, q5, h⟩ := bind_ok.mp h
  have w5 := Sinks.sp x4 _ x5 (by omega) q5
  obtain ⟨_, x6, q6, h⟩ := bind_ok.mp h
  have w6 := Sinks.sp x5 _ x6 (by omega) q6
  obtain ⟨_, x7, q7, h⟩ := bind_ok.mp h
  have e7 := store8_ok.mp q7
  have sp7 : x7.stackSp = x6.stackSp := by rw [e7]; rfl
  obtain ⟨now, x8, q8, h⟩ := bind_ok.mp h
  obtain ⟨-, u8⟩ := time_ok q8 (by rw [sp7]; omega) (by rw [sp7]; omega)
  obtain ⟨_, x9, q9, h⟩ := bind_ok.mp h
  have e9 := store64_ok.mp q9
  obtain ⟨_, x10, q10, h⟩ := bind_ok.mp h
  obtain rfl := (reads q10).symm
  obtain ⟨_, x11, q11, h⟩ := bind_ok.mp h
  have e12 := store64_ok.mp h
  have p8 := at' Crv.phase (by decide); have p200 := at' Crv.reserve (by decide); have p240 := at' Crv.graduatedAt (by decide)
  have p504 := at' Crv.market (by decide)
  have n8 : Crv.phase.toNat = 8 := rfl
  have n200 : Crv.reserve.toNat = 200 := rfl
  have n240 : Crv.graduatedAt.toNat = 240 := rfl
  have n504 : Crv.market.toNat = 504 := rfl
  refine ⟨before, ?_, by rw [e12]; exact SvmState.readU64_writeU64_same ..⟩
  have w9 : Wrote (c + Crv.graduatedAt).toNat 8 x8 x9 := e9 ▸ wrote64 x8 (by omega)
  have w11 : Wrote (c + Crv.market).toNat 32 x9 x11 := copy_wrote (o := 0) (n := 32) (by rw [UInt64.add_zero]; exact q11) (by decide) (by omega)
  have w12 : Wrote (c + Crv.reserve).toNat 8 x11 t := e12 ▸ wrote64 x11 (by omega)
  show t.mem (c + Crv.phase) = _
  rw [w12.mem _ (by omega), w11.mem _ (by omega), w9.mem _ (by omega), u8.mem _ (by rw [sp7]; omega), e7]
  change (x6.writeU8 (c + Crv.phase) phaseGraduated).readU8 (c + Crv.phase) = _
  generalize c + Crv.phase = place
  simp

/-! ### The sweep in any phase -/

/-- The order that closes an escrow is given three accounts and may write two of them. -/
theorem close_guard {K W : UInt64 → Prop} {token account dest curve : UInt64} {u : Unit} {s t : SvmState} (room : 456 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account account) (a2 : Account dest) (a3 : Account curve)
    (sub : ∀ y, W y → K y) (w1 : W account) (w2 : W dest) (k3 : K curve)
    (h : closeByCurve token account dest curve s = .ok u t) : Guard K W 456 s t := by
  unfold closeByCurve at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (456 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (456 : UInt64).toNat = 456 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 456 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 88 256 [] := .start
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := account) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v4 m2 at h hh
  nx _x v5 i2 at h hh
  have f2 := f1.add m2 i2 (a' := dest) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v6 m3 at h hh
  nx _x v7 i3 at h hh
  have f3 := f2.add m3 i3 (a' := curve) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have q : (buf + 256).toNat = buf.toNat + 256 := plus (by simp; omega)
  have r : Rest buf 256 456 v7 v7 := .refl
  nx _x v8 d1 at h hh
  have r := r.wrote (stored8 d1) (by omega)
  nx _x v9 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  nx seeds v10 sg at h hh
  have q2 : (buf + 272).toNat = buf.toNat + 272 := plus (by simp; omega)
  have r := r.wrote (signer_wrote sg (by omega)) (by omega)
  have head := (head_ok hd (by omega)).1.keep (signer_wrote sg (by omega)).touched (by omega) (fun x h => by omega)
  refine send_guard (b := buf) (i := 88) (cnt := 3) (n := 256) us e top f3 r hh rfl (by simp) h head sub fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨⟨sub _ w1, fun _ => w1⟩, a1⟩
  · exact ⟨⟨sub _ w2, fun _ => w2⟩, a2⟩
  · exact ⟨⟨k3, fun z => absurd rfl z⟩, a3⟩

theorem guard_refl {K W : UInt64 → Prop} (sub : ∀ y, W y → K y) (s : SvmState) : Guard K W 0 s s :=
  ⟨.refl K s, fun _ x _ _ _ _ => .refl x s, sub⟩

/-- Steps that write to new stack only. -/
theorem guard_uses {K W : UInt64 → Prop} {k : Nat} {s t : SvmState} (sub : ∀ y, W y → K y) (u : Uses k s t)
    (e : settingOf t = settingOf s) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Guard K W k s t :=
  ⟨.of_uses u e top, fun _ x ax _ _ _ a ha => u.mem a (by have := ax.1; have := ha.1; omega), sub⟩

/-- What leaves an escrow, or nothing. -/
theorem move_guard {K W : UInt64 → Prop} {token source dest curve args : UInt64} {u : Unit} {s t : SvmState} (room : 528 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account curve)
    (sub : ∀ y, W y → K y) (w1 : W source) (k2 : K (s.readU64 args)) (w3 : W dest) (k4 : K curve)
    (h : moveExactly token source dest curve args s = .ok u t) : Guard K W 528 s t := by
  unfold moveExactly at h
  obtain ⟨amount, x1, e1, h1⟩ := bind_ok.mp h
  obtain rfl := (reads e1).symm
  obtain ⟨_, x2, e2, h2⟩ := bind_ok.mp h1
  obtain rfl := (reads e2).symm
  obtain ⟨_, x3, e3, h3⟩ := bind_ok.mp h2
  obtain rfl := (reads e3).symm
  obtain ⟨_, x4, e4, h4⟩ := bind_ok.mp h3
  obtain rfl := (reads e4).symm
  obtain ⟨_, x5, e5, h5⟩ := bind_ok.mp h4
  obtain rfl := (reads e5).symm
  dsimp only at h5
  have after {v : SvmState} {f : Unit → SolanaM Unit} [∀ a, Reads (f a)] {a : Unit} (k : f a v = .ok u t) : t = v := reads k
  split at h5
  · obtain ⟨_, x6, e6, h6⟩ := bind_ok.mp h5
    obtain rfl := reads h6
    obtain ⟨f, spares⟩ := transfer_frame room top arg a1 a2 a3 a4 e6
    refine ⟨f.mono fun y m => ?_, fun big x ax beside rule others => ?_, sub⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl
      · exact sub _ w1
      · exact k2
      · exact sub _ w3
      · exact k4
    · have within : ∀ y, y ∈ [source, s.readU64 args, dest, curve] → K y := fun y m => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl
        · exact sub _ w1
        · exact k2
        · exact sub _ w3
        · exact k4
      refine spares big x ax (fun y m => beside y (within y m)) (rule.sub within) fun y m => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact others _ w1
      · exact others _ w3
  · obtain rfl := reads h5
    exact (guard_refl sub _).more (by decide)

/-- One escrow of the sweep, in any phase: what leaves it, and its closing. -/
theorem sweep_escrow_guard {arr c source amount : UInt64} {u : Unit} {s t : SvmState} (inp : Input s arr 7) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (own : ∃ j : UInt64, (j = 1 ∨ j = 2) ∧ source = s.readU64 (arr + 8 * j))
    (h : sweepEscrow arr c source amount s = .ok u t) : Guard (Slots s arr 7) (At s arr [1, 2, 4, 6]) 1024 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have small : ∀ j ∈ ([1, 2, 4, 6] : List UInt64), j.toNat < 7 := by
    intro j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> decide
  have sub : ∀ y, At s arr [1, 2, 4, 6] y → Slots s arr 7 y := by rintro _ ⟨j, m, rfl⟩; exact ⟨j, small j m, rfl⟩
  obtain ⟨j, js, rfl⟩ := own
  have mine : At s arr [1, 2, 4, 6] (s.readU64 (arr + 8 * j)) := ⟨j, by rcases js with rfl | rfl <;> simp, rfl⟩
  have aj : Account (s.readU64 (arr + 8 * j)) := inp.acc j (by rcases js with rfl | rfl <;> decide)
  unfold sweepEscrow at h
  obtain ⟨args, s0, al, h1⟩ := bind_ok.mp h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by show 16 ≤ _; omega)
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have high := inp.high; have low := inp.low
  have P (i : UInt64) (l : i.toNat < 7) : s0.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same us.ran i l
  obtain ⟨_, x1, e1, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  obtain ⟨_, x2, e2, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, q⟩ := load64_ok.mp e2; obtain rfl := q.symm
  obtain ⟨_, x3, e3, h4⟩ := bind_ok.mp h3
  obtain ⟨rfl, q⟩ := load64_ok.mp e3; obtain rfl := q.symm
  obtain ⟨_, x4, e4, h5⟩ := bind_ok.mp h4
  obtain ⟨_, x5, e5, h6⟩ := bind_ok.mp h5
  obtain ⟨_, x6, e6, h7⟩ := bind_ok.mp h6
  obtain ⟨rfl, q⟩ := load64_ok.mp e6; obtain rfl := q.symm
  obtain ⟨_, x7, e7, h8⟩ := bind_ok.mp h7
  have a8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have w4 := stored64 e4 (by rw [UInt64.add_zero]; omega)
  have w5 := stored64 e5 (by omega)
  rw [UInt64.add_zero] at w4
  have uv : Uses 16 s x5 := (us.wrote w4 (by omega)).wrote w5 (by omega)
  have hv : settingOf x5 = settingOf s := (setting_ok e5).trans ((setting_ok e4).trans (setting_ok al))
  have spv : x5.stackSp = args := w5.sp.trans (w4.sp.trans sp)
  have Q (i : UInt64) (l : i.toNat < 7) : x5.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same uv.ran i l
  have spn : x5.stackSp.toNat = args.toNat := by rw [spv]
  have quote : x5.readU64 args = s.readU64 (arr + 8 * 3) := by
    rw [w5.r64 (by omega) (by omega), store64_ok.mp e4, UInt64.add_zero, SvmState.readU64_writeU64_same, P 3 (by decide)]
  rw [Q 4 (by decide), P 5 (by decide), P 0 (by decide)] at e7
  have one : Guard (Slots s arr 7) (At s arr [1, 2, 4, 6]) 528 x5 x7 :=
    move_guard (by omega) (by omega) (by omega) aj (quote ▸ inp.acc 3 (by decide)) (inp.acc 4 (by decide)) (inp.acc 0 (by decide)) sub mine
      (quote ▸ ⟨3, by decide, rfl⟩) ⟨4, by decide, rfl⟩ ⟨0, by decide, rfl⟩ e7
  have first := (guard_uses sub uv hv top).trans one
  obtain ⟨_, x8, e8, h9⟩ := bind_ok.mp h8
  obtain rfl := (reads e8).symm
  obtain ⟨_, x9, e9, h10⟩ := bind_ok.mp h9
  obtain rfl := (reads e9).symm
  split at h10
  · obtain ⟨_, x10, e10, h11⟩ := bind_ok.mp h10
    obtain ⟨rfl, q⟩ := load64_ok.mp e10; obtain rfl := q.symm
    have l6 : (arr + 8 * 6).toNat = arr.toNat + 48 := plus (p := arr) (n := 48) (by show _ + 48 < _; omega)
    rw [first.frame.word (by omega) (by omega), P 5 (by decide), P 0 (by decide)] at h11
    have r1 := first.frame.room; have r2 := first.frame.low
    exact (first.trans (close_guard (by omega) (by omega) aj (inp.acc 6 (by decide)) (inp.acc 0 (by decide)) sub mine
      ⟨6, by decide, rfl⟩ ⟨0, by decide, rfl⟩ h11)).more (by omega)
  · obtain rfl := (pure_ok.mp h10).2
    exact first.more (by omega)

/-- Writes to the curve's counters leave the phase byte. -/
theorem counted {u : SvmState} {x o v : UInt64} (a : Account x) (l : o.toNat ≤ 640) (d : 9 ≤ o.toNat) :
    (u.writeU64 (x + 88 + o) v).mem (x + 88 + Crv.phase) = u.mem (x + 88 + Crv.phase) := by
  have big := a.2
  have e1 := CurveRecord.field_at a l
  have e1 : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := e1
  have e2 : (x + 88 + Crv.phase).toNat = x.toNat + 88 + 8 := record_at a (by decide)
  exact (wrote64 u (by omega)).mem _ (by omega)

theorem committed_phase {x plan : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : commitSweep (x + 88) plan s = .ok u t) :
    t.mem (x + 88 + Crv.phase) = s.mem (x + 88 + Crv.phase) := by
  steps [commitSweep, Curve.count] at h
  obtain rfl := h
  rw [counted (o := Crv.protocol) a (by decide) (by decide), counted (o := Crv.ownerlessHeld) a (by decide) (by decide),
    counted (o := Crv.paidFees) a (by decide) (by decide), counted (o := Crv.paidOwnerless) a (by decide) (by decide),
    counted (o := Crv.paidDonations) a (by decide) (by decide)]

theorem planned_reserve {a c plan : UInt64} {u : Unit} {s t : SvmState} (h : planReserve a c plan s = .ok u t)
    (w : plan.toNat + 24 < 2 ^ 64) : Wrote plan.toNat 24 s t := by
  steps [planReserve, Curve.balance] at h
  obtain ⟨-, rfl⟩ := h
  have k := in64 (o := 0) (v := s.readU64 (AccountView.dataPtr a + Tok.amount) - s.readU64 (c + Crv.reserve)) (n := 24) (s := s) (by decide) w
  rwa [UInt64.add_zero] at k

theorem planned_fees {a c plan : UInt64} {u : Unit} {s t : SvmState} (h : planFees a c plan s = .ok u t)
    (w : plan.toNat + 24 < 2 ^ 64) : Wrote plan.toNat 24 s t := by
  steps [planFees, feesKept, Curve.balance, Curve.add] at h
  obtain ⟨-, -, -, -, -, rfl⟩ := h
  exact (in64 (o := Plan.feeOut) (by decide) w).also (in64 (o := Plan.feeSurplus) (by decide) w)

/-- A step that runs only if `b` holds, before what follows in both cases. -/
theorem maybe {b : Bool} {m : SolanaM Unit} {k : Unit → SolanaM Unit} {u : Unit} {s t : SvmState}
    (h : (if b = true then m >>= k else k ()) s = .ok u t) : ∃ v, ((∃ a, m s = .ok a v) ∨ v = s) ∧ k () v = .ok u t := by
  split at h
  · obtain ⟨a, v, e, h⟩ := bind_ok.mp h
    exact ⟨v, .inl ⟨a, e⟩, h⟩
  · exact ⟨s, .inr rfl, h⟩

theorem maybe_with {b : Bool} {l : SolanaM UInt64} {m : UInt64 → SolanaM Unit} {k : Unit → SolanaM Unit} {u : Unit} {s t : SvmState}
    [Reads l] (h : (if b = true then l >>= fun a => m a >>= k else k ()) s = .ok u t) :
    ∃ v, ((∃ a r, m a s = .ok r v) ∨ v = s) ∧ k () v = .ok u t := by
  split at h
  · obtain ⟨a, v, e, h1⟩ := bind_ok.mp h
    obtain rfl := reads e
    obtain ⟨r, w, e', h2⟩ := bind_ok.mp h1
    exact ⟨w, .inl ⟨a, r, e'⟩, h2⟩
  · exact ⟨s, .inr rfl, h⟩

/-- The positions of the accounts that the sweep's calls may write: both escrows, the treasury's account and the payer. -/
def swept : List UInt64 := [1, 2, 4, 6]
theorem sweep_writes {j : UInt64} (m : j ∈ sweepWrites) : j ∈ swept := by
  simp only [sweepWrites, swept, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
  rcases m with rfl | rfl | rfl <;> decide

/-- An accepted sweep outside a handover makes calls that may write four accounts only, and then commits its counters. -/
theorem sweep_guarded {arr program : UInt64} {u : Unit} {s t : SvmState} (inp : Input s arr 7)
    (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (h : sweep arr program s = .ok u t) :
    let c := s.readU64 (arr + 8 * 0) + 88
    s.readU8 (c + Crv.phase) ≠ phaseHandover ∧
      ∃ y plan, Guard (Slots s arr 7) (At s arr swept) 2240 s y ∧ commitSweep c plan y = .ok u t := by
  intro c
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a0 := inp.acc 0 (by decide)
  have b0 := a0.2; have l0 := a0.1
  have p8 : (c + Crv.phase).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + 8 := record_at a0 (by decide)
  have small : ∀ j ∈ swept, j.toNat < 7 := by
    intro j m
    simp only [swept, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> decide
  have sub : ∀ y, At s arr swept y → Slots s arr 7 y := by rintro _ ⟨j, m, rfl⟩; exact ⟨j, small j m, rfl⟩
  unfold sweep at h
  obtain ⟨_, x1, q1, h1⟩ := bind_ok.mp h
  obtain rfl := (reads q1).symm
  obtain ⟨_, x2, q2, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, q⟩ := load64_ok.mp q2; obtain rfl := q.symm
  obtain ⟨_, x3, q3, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, us, -⟩ := curve_ok q3 (by omega)
  have set3 : settingOf x3 = settingOf s := setting_ok q3
  have r3 := us.room; have l3 := us.low
  obtain ⟨ph, x4, q4, h4⟩ := bind_ok.mp h3
  obtain ⟨rfl, q⟩ := load8_ok.mp q4; obtain rfl := q.symm
  obtain ⟨_, x5, q5, h5⟩ := bind_ok.mp h4
  obtain ⟨no, q⟩ := require_ok.mp q5; obtain rfl := q.symm
  rw [us.r8 (p := c + Crv.phase) (by omega)] at no
  refine ⟨by simpa using no, ?_⟩
  have N (i : UInt64) (l : i.toNat < 7) : x3.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same us.ran i l
  obtain ⟨_, x6, q6, h6⟩ := bind_ok.mp h5
  obtain rfl := (reads q6).symm
  obtain ⟨_, x7, q7, h7⟩ := bind_ok.mp h6
  obtain rfl := (reads q7).symm
  obtain ⟨_, x8, q8, h8⟩ := bind_ok.mp h7
  obtain rfl := (treasury_ok q8).1.symm
  obtain ⟨_, x9, q9, h9⟩ := bind_ok.mp h8
  obtain rfl := (reads q9).symm
  obtain ⟨_, x10, q10, h10⟩ := bind_ok.mp h9
  obtain rfl := (reads q10).symm
  obtain ⟨_, x11, q11, h11⟩ := bind_ok.mp h10
  obtain rfl := (reads q11).symm
  obtain ⟨_, x12, q12, h12⟩ := bind_ok.mp h11
  obtain rfl := (reads q12).symm
  obtain ⟨_, x13, q13, h13⟩ := bind_ok.mp h12
  obtain rfl := (reads q13).symm
  obtain ⟨_, x14, q14, h14⟩ := bind_ok.mp h13
  obtain rfl := (reads q14).symm
  obtain ⟨_, x15, q15, h15⟩ := bind_ok.mp h14
  obtain ⟨rfl, q⟩ := load64_ok.mp q15; obtain rfl := q.symm
  obtain ⟨_, x16, q16, h16⟩ := bind_ok.mp h15
  obtain ⟨rfl, q⟩ := load64_ok.mp q16; obtain rfl := q.symm
  rw [N 1 (by decide), N 2 (by decide)] at h16
  obtain ⟨reserveLives, x17, q17, h17⟩ := bind_ok.mp h16
  obtain rfl := (reads q17).symm
  obtain ⟨feesLive, x18, q18, h18⟩ := bind_ok.mp h17
  obtain rfl := (reads q18).symm
  obtain ⟨plan, x19, al, h19⟩ := bind_ok.mp h18
  obtain ⟨e, sp, us'⟩ := alloc_ok al (by decide) (by show 24 ≤ _; omega)
  change plan.toNat + 24 = _ at e
  have set19 : settingOf x19 = settingOf s := (setting_ok al).trans set3
  have w : plan.toNat + 24 < 2 ^ 64 := by omega
  obtain ⟨_, y1, k1, h20⟩ := bind_ok.mp h19
  obtain ⟨_, y2, k2, h21⟩ := bind_ok.mp h20
  have w1 : Wrote plan.toNat 24 x19 y2 := by
    obtain rfl := store64_ok.mp k1
    obtain rfl := store64_ok.mp k2
    exact (in64 (o := Plan.reserveOut) (by decide) w).also (in64 (o := Plan.feeSurplus) (by decide) w)
  have set22 : settingOf y2 = settingOf s := (setting_ok k2).trans ((setting_ok k1).trans set19)
  clear h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  dsimp only at h21
  obtain ⟨y4, k4, h23⟩ := maybe h21
  obtain ⟨y5, k5, h24⟩ := maybe h23
  obtain ⟨y6, k6, h25⟩ := maybe_with h24
  obtain ⟨y7, k7, h26⟩ := maybe_with h25
  have w4 : Wrote plan.toNat 24 y2 y4 ∧ settingOf y4 = settingOf s := by
    rcases k4 with ⟨_, k⟩ | rfl
    · exact ⟨planned_reserve k w, (setting_ok k).trans set22⟩
    · exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, set22⟩
  have w5 : Wrote plan.toNat 24 y4 y5 ∧ settingOf y5 = settingOf s := by
    rcases k5 with ⟨_, k⟩ | rfl
    · exact ⟨planned_fees k w, (setting_ok k).trans w4.2⟩
    · exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, w4.2⟩
  have u5 : Uses 192 s y5 := (us.trans us').wrote ((w1.also w4.1).also w5.1) (by omega)
  have g5 : Guard (Slots s arr 7) (At s arr swept) 192 s y5 := guard_uses sub u5 w5.2 top
  have step {v v' : SvmState} {j a : UInt64} {r : Unit} {n : Nat} (g : Guard (Slots s arr 7) (At s arr swept) n s v) (few : n ≤ 2000)
      (js : j = 1 ∨ j = 2) (k : sweepEscrow arr (s.readU64 (arr + 8 * 0) + 88) (s.readU64 (arr + 8 * j)) a v = .ok r v') :
      Guard (Slots s arr 7) (At s arr swept) (n + 1024) s v' := by
    have gl := g.frame.low; have gr := g.frame.room
    have ran : Ran n s v := ⟨g.frame.stack, gl, gr⟩
    have q := sweep_escrow_guard (inp.keep ran) (by omega) (by omega)
      ⟨j, js, (inp.same ran j (by rcases js with rfl | rfl <;> decide)).symm⟩ k
    refine g.trans (q.mono ?_ ?_ sub)
    · rintro _ ⟨i, l, rfl⟩; exact ⟨i, l, inp.same ran i l⟩
    · rintro _ ⟨i, m, rfl⟩; exact ⟨i, m, inp.same ran i (small i m)⟩
  have g6 : Guard (Slots s arr 7) (At s arr swept) 1216 s y6 := by
    rcases k6 with ⟨_, _, k⟩ | rfl
    · exact step g5 (by decide) (.inl rfl) k
    · exact g5.more (by decide)
  have g7 : Guard (Slots s arr 7) (At s arr swept) 2240 s y7 := by
    rcases k7 with ⟨_, _, k⟩ | rfl
    · exact step g6 (by decide) (.inr rfl) k
    · exact g6.more (by decide)
  exact ⟨y7, plan, g7, h26⟩

/-- **An accepted sweep leaves the phase of the curve as it is, and there is none during a handover.** The accounts are beside each
    other and have their recorded lengths, and the curve's key is none of those of the accounts that the calls may write. This
    holds in every phase, also where a graduated curve's empty escrows are closed. -/
theorem sweep_phase {big : UInt64 → Nat} {arr program : UInt64} {u : Unit} {s t : SvmState} (inp : Input s arr 7)
    (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (spaced : Spaced big s arr 7) (lens : Lengths big s arr 7)
    (keys : KeyApart s arr 0 swept) (h : sweep arr program s = .ok u t) :
    let c := s.readU64 (arr + 8 * 0) + 88
    s.readU8 (c + Crv.phase) ≠ phaseHandover ∧ t.readU8 (c + Crv.phase) = s.readU8 (c + Crv.phase) := by
  intro c
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a0 := inp.acc 0 (by decide)
  have l0 := a0.1
  have p8 : (c + Crv.phase).toNat = (s.readU64 (arr + 8 * 0)).toNat + 88 + 8 := record_at a0 (by decide)
  obtain ⟨no, y7, plan, g7, h26⟩ := sweep_guarded inp room top h
  refine ⟨no, ?_⟩
  have kept := g7.spares big _ a0 (fun y m => (housed_slots inp spaced lens).beside y _ m ⟨0, by decide, rfl⟩) (housed_slots inp spaced lens)
    (by rintro _ ⟨j, m, rfl⟩; exact keys j m)
  exact (committed_phase a0 h26).trans (kept (c + Crv.phase) (by unfold Inside; omega))

end PerpUpG0004.CurvePhase
