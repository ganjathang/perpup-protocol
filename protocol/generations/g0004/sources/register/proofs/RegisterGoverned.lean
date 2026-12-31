/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  How the platform's config begins and which release an activation or a cancellation is about: only the bootstrap key creates the
  config, and only the release that the config names as pending can become active or be cancelled.
-/
import PerpUpG0004.RegisterOperator

set_option autoImplicit false

namespace PerpUpG0004.RegisterGoverned

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
  PerpUpG0004.RegisterHandlers PerpUpG0004.RegisterOperator

/-- `release` is a release record of this program, it waits for its activation, and the config names it. -/
structure Pending (s : SvmState) (release config program : UInt64) : Prop where
  record : IsRecord s release program releaseSize releaseMagic
  named : readPubkey s (release + 8) = readPubkey s (config + 88 + Cfg.pendingRelease)
  waits : s.readU8 (release + 88 + Rel.status) = statusPending

theorem pending_ok {release config program r : UInt64} {s t : SvmState}
    (h : pendingRelease release (config + 88) program s = .ok r t) (a : Account release) (b : Account config)
    (room : 168 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) : Pending s release config program := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold pendingRelease at h
  obtain ⟨_, x, h1, h⟩ := bind_ok.mp h
  obtain ⟨er, rec, m⟩ := release_ok (top := s.stackSp.toNat) h1 room (Nat.le_refl _) (by omega)
  rw [er] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, z2⟩ := (pubkeyEq_ok_iff ..).mp h2
  rw [z2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨c3, z3⟩ := require_ok.mp h3
  rw [z3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h4).1] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨e5, z5⟩ := load8_ok.mp h5
  rw [z5] at h
  obtain ⟨_, _, h6, -⟩ := bind_ok.mp h
  obtain ⟨c6, -⟩ := require_ok.mp h6
  rw [e2, decide_eq_true_eq] at c3
  rw [e5] at c6
  have a1 := a.1; have a2 := a.2; have b1 := b.1; have b2 := b.2
  have p1 : (release + 8).toNat = release.toNat + (8 : UInt64).toNat := acc_add a (by decide)
  have p2 : (config + (88 + Cfg.pendingRelease)).toNat = config.toNat + (88 + Cfg.pendingRelease).toNat := acc_add b (by decide)
  have p3 : (release + (88 + Rel.status)).toNat = release.toNat + (88 + Rel.status).toNat := acc_add a (by decide)
  have s1 : (8 : UInt64).toNat ≤ 1024 := by decide
  have s2 : (88 + Cfg.pendingRelease).toNat ≤ 1024 := by decide
  have s3 : (88 + Rel.status).toNat ≤ 1024 := by decide
  have k1 : readPubkey x (release + 8) = readPubkey s (release + 8) := m.key (by omega) (by omega) fun _ _ _ z => z
  have k2 : readPubkey x (config + 88 + Cfg.pendingRelease) = readPubkey s (config + 88 + Cfg.pendingRelease) := by
    rw [UInt64.add_assoc]; exact m.key (by omega) (by omega) fun _ _ _ z => z
  have k3 : x.readU8 (release + 88 + Rel.status) = s.readU8 (release + 88 + Rel.status) := by
    rw [UInt64.add_assoc]; exact m.r8 (by omega) fun z => z
  exact ⟨rec, k1.symm.trans (c3.trans k2), k3.symm.trans (eq_of_beq c6)⟩

/-- Who creates the config, and what it begins with. -/
structure Founded (s : SvmState) (arr data : UInt64) : Prop where
  signed : s.readU8 (Acc s arr 0 + 1) ≠ 0
  bootstrap : readPubkey s (Acc s arr 0 + 8) = ⟨BOOTSTRAP_KEY_0, BOOTSTRAP_KEY_1, BOOTSTRAP_KEY_2, BOOTSTRAP_KEY_3⟩
  operator : readPubkey s (data + 1) ≠ Pubkey.zero
  notice : s.readU64 (data + 33) - NOTICE_MIN_SECONDS ≤ NOTICE_MAX_SECONDS - NOTICE_MIN_SECONDS

theorem initialize_by {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : initializeConfig arr data program s = .ok u t) :
    Founded s arr data := by
  unfold initializeConfig checkNotice at h
  obtain ⟨_, _, h0, h⟩ := bind_ok.mp h
  obtain ⟨e0, z0⟩ := acc_ok.mp h0
  rw [z0, e0] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨z1, signed, -⟩ := payer_ok h1
  rw [z1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h2).2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h3).1] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h4).2] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  rw [(system_ok h5).1] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨z6, e6⟩ := keyIs_ok h6
  rw [z6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨c7, z7⟩ := require_ok.mp h7
  rw [z7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h
  obtain ⟨z8, e8⟩ := zeroKey_ok h8
  rw [z8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨c9, z9⟩ := require_ok.mp h9
  rw [z9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  obtain ⟨e10, z10⟩ := load64_ok.mp h10
  rw [z10] at h
  obtain ⟨_, _, h11, -⟩ := bind_ok.mp h
  have c11 := of_decide_eq_true (require_ok.mp h11).1
  rw [e10] at c11
  refine ⟨signed, e6.mp c7, fun z => ?_, c11⟩
  rw [e8.mpr z] at c9
  exact absurd c9 (by decide)

/-- **The config is created only where nothing is yet**: a second `Initialize` finds the first config and is refused. The state is
    the one in which `createConfig` begins. -/
theorem config_new {arr program fund r : UInt64} {n : Nat} {s t : SvmState} (h : createConfig arr program fund s = .ok r t)
    (inp : Input s arr n) (one : 1 < n) (room : 224 ≤ s.stackSp.toNat) : Absent s (Acc s arr 1) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have low := inp.low
  have high := inp.high
  have ltop : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have nw : seedBlock.toNat = 184 := rfl
  have nl : (40 : UInt64).toNat = 40 := rfl
  have a8 : (arr + 8 * 1).toNat = arr.toNat + 8 := plus (by have : (8 * 1 : UInt64).toNat = 8 := rfl; omega)
  unfold createConfig at h
  obtain ⟨w, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨ew, sp1, m1⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by omega)
  obtain ⟨list, s2, al2, h⟩ := bind_ok.mp h
  have r1 := m1.room
  obtain ⟨el, sp2, m2⟩ := alloc_moved (top := s.stackSp.toNat) al2 (by decide) (by omega)
  have m := m1.trans m2
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, z1⟩ := acc_ok.mp h1
  rw [m.r64 (by omega) (by omega) (fun _ _ _ z => z)] at e1
  rw [z1, e1] at h
  obtain ⟨_, s3, h2, h⟩ := bind_ok.mp h
  have m3 := seed_moved h2 (top := s.stackSp.toNat) (by omega) hi
  obtain ⟨_, s4, h3, h⟩ := bind_ok.mp h
  have m4 := find_moved h3 (top := s.stackSp.toNat) (by omega) hi
  have all := (m.trans m3).trans m4
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  rw [((pubkeyEq_ok_iff ..).mp h4).2] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  rw [(require_ok.mp h5).2] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨z6, e6⟩ := absent_ok h6
  rw [z6] at h
  obtain ⟨_, _, h7, -⟩ := bind_ok.mp h
  have gone := e6.mp (require_ok.mp h7).1
  have a1 := inp.acc 1 one
  unfold Absent at gone ⊢
  rwa [same_word all ltop a1 (by decide), same_key all ltop a1 (by decide)] at gone

end PerpUpG0004.RegisterGoverned
