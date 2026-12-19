/-
  SPDX-License-Identifier: Apache-2.0
  Phase gates and the Reopen transition, level (S): statements about `handleReopen`, `handleGraduate` and
  `handleClaim` of Launch.lean under lean-svm 3a065765 source semantics (Buy and Sell gates are part of
  `BuyLink.buyCore_spec` and `Sell.handleSell_spec`). Not about the compiled ELF. Assumptions: `StackOk`, and
  that the curve data lies in the input region (`InInput`). The Clock sysvar value is the state's
  `unixTimestamp` field (the runtime's clock is trusted).
-/
import PerpUpCurveFirst.LaunchProofs.Common

set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000

namespace PerpUpCurveFirst.LaunchProofs.StateMachine

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel PerpUpCurveFirst.Launch PerpUpCurveFirst.LaunchTerms

/-- **Reopen (S).** Every successful Reopen satisfies the listed preconditions and postconditions (this is not an
    enabledness statement). A successful `handleReopen` (account array slot 0 = curve) found the curve Frozen with
    `frozenAt + 600 ≤ Clock.unix_timestamp` (no overflow), and leaves it Open with `reopened = 1` and
    `frozenAt = 0`. (That it needs no signer is shown only by the concrete run `Sanity.reopen_witness`, whose state
    has no signer.) Every byte at or above the entry stack pointer
    (all account data, lamports and token balances) is unchanged except the curve's phase byte, reopened byte
    and the eight frozenAt bytes, and no state field other than memory and the stack pointer changes (in
    particular no CPI is recorded). -/
theorem handleReopen_spec {arr program c : Ptr} {s t : SvmState} (hS : StackOk s)
    (hcd : c = AccountView.dataPtr (s.readU64 (arr + 0))) (hc : InInput c 288)
    (run : (launch% handleReopen) arr program s = .ok () t) :
    s.readU8 (c + OFF_PHASE) = PHASE_FROZEN ∧
    (s.readU64 (c + OFF_FROZEN_AT)).toNat + 600 < 2 ^ 64 ∧
    (s.readU64 (c + OFF_FROZEN_AT)).toNat + 600 ≤ s.unixTimestamp.toNat ∧
    t.readU8 (c + OFF_PHASE) = PHASE_OPEN ∧ t.readU8 (c + OFF_REOPENED) = 1 ∧
    t.readU64 (c + OFF_FROZEN_AT) = 0 ∧
    t = { s with stackSp := s.stackSp - 40, mem := t.mem } ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x ≠ c + OFF_PHASE → x ≠ c + OFF_REOPENED →
      ¬ inSpan (c + OFF_FROZEN_AT) 8 x → t.mem x = s.mem x := by
  launch_unfold handleReopen at run
  launch_flatten at run
  obtain ⟨c', hc', hph, ts, s1, hts, hov, -, hge, rfl⟩ := run
  obtain ⟨-, hcc, -, -⟩ := loadCurve_spec hc'
  rw [← hcd] at hcc
  subst c'
  obtain ⟨rfl, hs1, hframe⟩ := nowTs_spec hS hts
  have hcl := hc.2
  have hch := hc.1
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hspHi := hS.2
  have o8 : (c + OFF_PHASE).toNat = c.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_PHASE]; omega)]; rfl
  have o10 : (c + OFF_REOPENED).toNat = c.toNat + 10 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_REOPENED]; omega)]; rfl
  have o136 : (c + OFF_FROZEN_AT).toNat = c.toNat + 136 := by
    rw [u64_add_toNat_noWrap (by simp [OFF_FROZEN_AT]; omega)]; rfl
  have hfa : s1.readU64 (c + OFF_FROZEN_AT) = s.readU64 (c + OFF_FROZEN_AT) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hframe x (by unfold inSpan at hx; omega)
  have k600 : REOPEN_DELAY_SECONDS.toNat = 600 := by decide
  rw [hfa, k600] at hov
  rw [hfa] at hge
  simp only [beq_iff_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hph hge
  rw [u64_add_toNat_noWrap (by rw [k600]; exact hov), k600] at hge
  have k8 : (8 : UInt64).toNat = 8 := rfl
  have neq810 : c + OFF_PHASE ≠ c + OFF_REOPENED := fun h => by
    have := congrArg UInt64.toNat h; omega
  refine ⟨hph, hov, hge, ?_, ?_, readU64_writeU64_same' _ _ _, ?_, ?_⟩
  · show ((s1.writeU8 _ _).writeU8 _ _ |>.writeU64 _ _).mem _ = _
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [o8, o136, k8]; omega),
      mem_writeU8_ne _ _ _ _ neq810, mem_writeU8_same]
  · show ((s1.writeU8 _ _).writeU8 _ _ |>.writeU64 _ _).mem _ = _
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [o10, o136, k8]; omega),
      mem_writeU8_same]
  · rw [hs1]; rfl
  · intro x hx h8 h10 h136
    show ((s1.writeU8 _ _).writeU8 _ _ |>.writeU64 _ _).mem _ = _
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) h136, mem_writeU8_ne _ _ _ _ h10,
      mem_writeU8_ne _ _ _ _ h8]
    exact hframe x hx

/-- **Graduate gate (S).** A successful `handleGraduate` (slot 0 payer, slot 1 curve) had a payer that signed and
    is writable, and found the curve Open or Frozen with the reserve exactly at the target. -/
theorem handleGraduate_gate {arr program : Ptr} {s t : SvmState}
    (run : (launch% handleGraduate) arr program s = .ok () t) :
    let c := AccountView.dataPtr (s.readU64 (arr + 8))
    s.readU8 (s.readU64 (arr + 0) + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (s.readU64 (arr + 0) + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.readU8 (c + OFF_PHASE) = PHASE_OPEN ∨ s.readU8 (c + OFF_PHASE) = PHASE_FROZEN) ∧
    s.readU64 (c + OFF_RESERVE) = TARGET_NET := by
  intro c
  launch_unfold handleGraduate at run
  launch_flatten at run
  obtain ⟨hsig, c', hc', hph, -⟩ := run
  obtain ⟨-, rfl, -, -⟩ := loadCurve_spec hc'
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hsig hph
  exact ⟨hsig.1, hsig.2, hph.1, hph.2⟩

/-- `pubkeyCopy` writes only the 32 destination bytes. -/
theorem pubkeyCopy_frame {dst src : Ptr} {s s' : SvmState} {u : Unit} (hd : dst.toNat + 32 < 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok u s') : ∀ x, ¬ inSpan dst 32 x → s'.mem x = s.mem x := by
  unfold pubkeyCopy at h
  launch_flatten at h
  subst h
  intro x hx
  have k8 : (8 : UInt64).toNat = 8 := rfl
  have k16 : (16 : UInt64).toNat = 16 := rfl
  have k24 : (24 : UInt64).toNat = 24 := rfl
  have k32 : (32 : UInt64).toNat = 32 := rfl
  have e8 : (dst + 8).toNat = dst.toNat + 8 := by rw [u64_add_toNat_noWrap (by rw [k8]; omega), k8]
  have e16 : (dst + 16).toNat = dst.toNat + 16 := by rw [u64_add_toNat_noWrap (by rw [k16]; omega), k16]
  have e24 : (dst + 24).toNat = dst.toNat + 24 := by rw [u64_add_toNat_noWrap (by rw [k24]; omega), k24]
  unfold inSpan at hx
  rw [k32] at hx
  rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [e24, k8]; omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [e16, k8]; omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [e8, k8]; omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [k8]; omega)]

/-- **Graduate sets Graduated (S).** After a successful `handleGraduate` the curve's phase byte is Graduated. With
    `handleGraduate_gate` (Graduate needs Open or Frozen) and `graduate_refused_when_graduated`, a curve whose phase
    byte is still Graduated cannot graduate again. Assumption: the curve data lies in the input region. -/
theorem handleGraduate_post {arr program : Ptr} {s t : SvmState}
    (hcin : InInput (AccountView.dataPtr (s.readU64 (arr + 8))) 288)
    (run : (launch% handleGraduate) arr program s = .ok () t) :
    t.readU8 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_PHASE) = PHASE_GRADUATED := by
  launch_unfold handleGraduate at run
  launch_flatten at run
  obtain ⟨hsig, c, hc, hph, _, s1, -, _, s2, -, _, s3, -, _, s4, -, _, s5, -, -, _, s6, -, _, s7, -, _, s8, -, _, s9,
    -, _, s10, -, _, s11, -, _, s12, -, _, s13, -, _, _, -, _, _, -, _, _, -, -, _, _, -, _, _, -, _, _, -, -, -, ts,
    s14, -, _, u1, h1, _, u2, h2, _, u3, h3, _, u4, h4, rfl⟩ := run
  obtain ⟨-, rfl, -, -⟩ := loadCurve_spec hc
  have hl := hcin.2
  have hh := hcin.1
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  generalize AccountView.dataPtr (s.readU64 (arr + 8)) = c at *
  have off : ∀ k : Nat, k < 288 → (c + UInt64.ofNat k).toNat = c.toNat + k := fun k hk => by
    rw [u64_add_toNat_noWrap (by simp; omega)]; simp; omega
  have o8 : (c + OFF_PHASE).toNat = c.toNat + 8 := off 8 (by decide)
  have o11 : (c + OFF_SPLIT_BUMP).toNat = c.toNat + 11 := off 11 (by decide)
  have o136 : (c + OFF_FROZEN_AT).toNat = c.toNat + 136 := off 136 (by decide)
  have o144 : (c + OFF_GRADUATED_AT).toNat = c.toNat + 144 := off 144 (by decide)
  have o152 : (c + OFF_MARKET).toNat = c.toNat + 152 := off 152 (by decide)
  have o184 : (c + OFF_VAULT).toNat = c.toNat + 184 := off 184 (by decide)
  have o216 : (c + OFF_RECEIPT).toNat = c.toNat + 216 := off 216 (by decide)
  have o248 : (c + OFF_PORTFOLIO).toNat = c.toNat + 248 := off 248 (by decide)
  have o280 : (c + OFF_MARKET_ID).toNat = c.toNat + 280 := off 280 (by decide)
  have k8 : (8 : UInt64).toNat = 8 := rfl
  have k32 : (32 : UInt64).toNat = 32 := rfl
  have n11 : c + OFF_PHASE ≠ c + OFF_SPLIT_BUMP := fun h => by have := congrArg UInt64.toNat h; omega
  show (SvmState.writeU64 _ _ _).mem _ = _
  rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [o8, o280, k8]; omega),
    pubkeyCopy_frame (by omega) h4 _ (by unfold inSpan; rw [o8, o248, k32]; omega),
    pubkeyCopy_frame (by omega) h3 _ (by unfold inSpan; rw [o8, o216, k32]; omega),
    pubkeyCopy_frame (by omega) h2 _ (by unfold inSpan; rw [o8, o184, k32]; omega),
    pubkeyCopy_frame (by omega) h1 _ (by unfold inSpan; rw [o8, o152, k32]; omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [o8, o144, k8]; omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; rw [o8, o136, k8]; omega),
    mem_writeU8_ne _ _ _ _ n11, mem_writeU8_same]

/-- **No second Graduate (S).** In any state whose curve (slot 1) has phase Graduated, `handleGraduate` fails. -/
theorem graduate_refused_when_graduated {arr program : Ptr} {u : SvmState}
    (h : u.readU8 (AccountView.dataPtr (u.readU64 (arr + 8)) + OFF_PHASE) = PHASE_GRADUATED) :
    ∀ t, (launch% handleGraduate) arr program u ≠ .ok () t := by
  intro t run
  obtain ⟨-, -, hph, -⟩ := handleGraduate_gate run
  rw [h] at hph
  rcases hph with h1 | h1 <;> exact absurd h1 (by decide)

/-- **Open gate (S).** A successful `handleOpen` (slot 0 payer) had a payer that signed and is writable. -/
theorem handleOpen_gate {arr data program : Ptr} {s t : SvmState}
    (run : (launch% handleOpen) arr data program s = .ok () t) :
    s.readU8 (s.readU64 (arr + 0) + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (s.readU64 (arr + 0) + ABI.accIsWritableOffset) ≠ 0 := by
  launch_unfold handleOpen at run
  launch_flatten at run
  obtain ⟨h1, -⟩ := run
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  exact h1

/-- **Claim gate (S).** A successful `handleClaim` (slot 0 holder, slot 1 curve) had a holder that signed and
    found the curve Graduated. -/
theorem handleClaim_gate {arr data program : Ptr} {n : UInt64} {s t : SvmState}
    (run : (launch% handleClaim) arr n data program s = .ok () t) :
    s.readU8 (s.readU64 (arr + 0) + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (AccountView.dataPtr (s.readU64 (arr + 8)) + OFF_PHASE) = PHASE_GRADUATED := by
  launch_unfold handleClaim at run
  launch_flatten at run
  obtain ⟨hsig, c', hc', hph, -⟩ := run
  obtain ⟨-, rfl, -, -⟩ := loadCurve_spec hc'
  simp only [bne_iff_ne, ne_eq, beq_iff_eq] at hsig hph
  exact ⟨hsig, hph⟩

end PerpUpCurveFirst.LaunchProofs.StateMachine
