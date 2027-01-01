/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `finalize` has found in its accounts before it calls the Verifier and the Register: the accounts that the
  curve's record and the release name, and share mint, escrow and vault as the handover left them.
-/
import PerpUpG0004.CurvePhase

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.FinalizeChecked

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
  PerpUpG0004.CallFrame
open PerpUpG0004.CurveHandlers hiding held config_uses
open PerpUpG0004.HandoverMoney (grow off config_uses instruction_wrote held supplyAt nth)

/-- The share mint at `mint`: its supply is the one in the curve record at `c`, only `pool` can mint, and nobody can freeze. -/
structure SharesFinal (s : SvmState) (mint pool c : UInt64) : Prop where
  supply : supplyAt s mint = s.readU64 (c + Crv.supply)
  minted : s.readU32 (mint + 88 + Mint.authorityTag) = 1
  authority : readPubkey s (mint + 88 + Mint.authority) = readPubkey s (pool + 8)
  unfrozen : s.readU32 (mint + 88 + Mint.freezeTag) = 0

/-- **shares_final.** The check writes nothing and passes only for such a mint. -/
theorem shares_final {arr c : UInt64} {u : Unit} {s t : SvmState} (h : finalizeShares arr c s = .ok u t) :
    t = s ∧ SharesFinal s (nth s arr 4) (nth s arr 15) c := by
  unfold finalizeShares requireMintAuthority supply at h
  simp only [Curve.acc, bind_assoc] at h
  lx mint e0 at h
  lx have_ e1 at h
  lx want e2 at h
  bx x1 q1 at h
  obtain ⟨c1, z1⟩ := require_ok.mp q1
  rw [z1] at h
  lx pool e3 at h
  bx x2 q2 at h
  obtain ⟨e4, z2⟩ := load32_ok.mp q2
  rw [z2] at h
  bx x3 q3 at h
  obtain ⟨c4, z3⟩ := require_ok.mp q3
  rw [z3] at h
  bx x4 q4 at h
  obtain ⟨e5, z4⟩ := (pubkeyEq_ok_iff ..).mp q4
  rw [z4] at h
  bx x5 q5 at h
  obtain ⟨c5, z5⟩ := require_ok.mp q5
  rw [z5] at h
  bx x6 q6 at h
  obtain ⟨e6, z6⟩ := load32_ok.mp q6
  rw [z6] at h
  obtain ⟨c6, z7⟩ := require_ok.mp h
  rw [e5, decide_eq_true_eq] at c5
  subst e0 e3
  exact ⟨z7, (e1.symm.trans (eq_of_beq c1)).trans e2, e4.symm.trans (eq_of_beq c4), c5, e6.symm.trans (eq_of_beq c6)⟩

theorem add_ok {a b v : UInt64} {s t : SvmState} (h : Curve.add a b s = .ok v t) : t = s ∧ v.toNat = a.toNat + b.toNat := by
  unfold Curve.add at h
  bx x q at h
  obtain ⟨c, z⟩ := require_ok.mp q
  obtain ⟨e, z'⟩ := pure_ok.mp h
  have l := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c)
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_add] at l
  refine ⟨z'.trans z, ?_⟩
  rw [e, UInt64.toNat_add]
  omega

/-- The money as the handover left it: the escrow holds what the record says, the vault has grown by capital and buffer, and
    the account that received the reserve is gone. -/
structure MoneyFinal (s : SvmState) (escrow vault receiver c : UInt64) : Prop where
  escrow : held s escrow = s.readU64 (c + Crv.escrowAfter)
  vault : (held s vault).toNat = (s.readU64 (c + Crv.vaultBefore)).toNat + (s.readU64 (c + Crv.capitalPaid)).toNat +
    (s.readU64 (c + Crv.bufferPaid)).toNat
  receiver : s.readU64 (receiver + 72) = 0

theorem money_final {arr c : UInt64} {u : Unit} {s t : SvmState} (h : finalizeMoney arr c s = .ok u t) :
    t = s ∧ MoneyFinal s (nth s arr 5) (nth s arr 6) (nth s arr 7) c := by
  unfold finalizeMoney balance at h
  simp only [Curve.acc] at h
  lx escrow e0 at h
  lx have_ e1 at h
  lx want e2 at h
  bx x1 q1 at h
  obtain ⟨c1, z1⟩ := require_ok.mp q1
  rw [z1] at h
  lx capital e3 at h
  lx buffer e4 at h
  bx x2 q2 at h
  obtain ⟨z2, n2⟩ := add_ok q2
  rw [z2] at h
  lx before e5 at h
  bx x3 q3 at h
  obtain ⟨z3, n3⟩ := add_ok q3
  rw [z3] at h
  lx vault e6 at h
  lx now e7 at h
  bx x4 q4 at h
  obtain ⟨c4, z4⟩ := require_ok.mp q4
  rw [z4] at h
  lx receiver e8 at h
  bx x5 q5 at h
  obtain ⟨e9, z5⟩ := raw64_ok.mp q5
  rw [z5] at h
  obtain ⟨c5, z6⟩ := require_ok.mp h
  subst e0 e6 e8
  refine ⟨z6, by unfold held; exact (e1.symm.trans (eq_of_beq c1)).trans e2, ?_, e9.symm.trans (eq_of_beq c5)⟩
  have n := congrArg UInt64.toNat (e7.symm.trans (eq_of_beq c4))
  rw [n3, n2, e3, e4, e5] at n
  unfold held
  exact n.trans (by omega)

/-- What `finalize` has found at the state `s`, for the accounts at `arr`. The record of the curve, account 0, names release,
    pool, share mint, escrow and receiver; the release, account 2, names vault, snapshot and Verifier. -/
structure Final (s : SvmState) (arr : UInt64) : Prop where
  phase : s.readU8 (nth s arr 0 + 88 + Crv.phase) = phaseHandover
  release : readPubkey s (nth s arr 2 + 8) = readPubkey s (nth s arr 0 + 88 + Crv.release)
  pool : readPubkey s (nth s arr 15 + 8) = readPubkey s (nth s arr 0 + 88 + Crv.pool)
  receiver : readPubkey s (nth s arr 7 + 8) = readPubkey s (nth s arr 0 + 88 + Crv.reserveReceiver)
  vault : readPubkey s (nth s arr 6 + 8) = readPubkey s (nth s arr 2 + 88 + Rel.vault)
  preState : readPubkey s (nth s arr 16 + 8) = readPubkey s (nth s arr 2 + 88 + Rel.preState)
  shareMint : readPubkey s (nth s arr 4 + 8) = readPubkey s (nth s arr 0 + 88 + Crv.shareMint)
  escrow : readPubkey s (nth s arr 5 + 8) = readPubkey s (nth s arr 0 + 88 + Crv.escrow)
  verifier : readPubkey s (nth s arr 9 + 8) = readPubkey s (nth s arr 2 + 88 + Rel.verifier)
  shares : SharesFinal s (nth s arr 4) (nth s arr 15) (nth s arr 0 + 88)
  money : MoneyFinal s (nth s arr 5) (nth s arr 6) (nth s arr 7) (nth s arr 0 + 88)

theorem key_same_ok {a key err : UInt64} {u : Unit} {s t : SvmState} (h : Curve.requireKey a key err s = .ok u t) :
    t = s ∧ readPubkey s (a + 8) = readPubkey s key := by
  unfold Curve.requireKey at h
  bx x q at h
  obtain ⟨e, z⟩ := (pubkeyEq_ok_iff ..).mp q
  obtain ⟨c, z'⟩ := require_ok.mp h
  rw [e, decide_eq_true_eq] at c
  exact ⟨z'.trans z, c⟩

theorem top_uses {sysvar program : UInt64} {u : Unit} {s t : SvmState} (h : requireTopLevelLast sysvar program s = .ok u t)
    (room : 32 ≤ s.stackSp.toNat) : Uses 32 s t := by
  unfold requireTopLevelLast at h
  bx x al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (32 : UInt64).toNat ≤ s.stackSp.toNat from room)
  rename_i b
  have n : (32 : UInt64).toNat = 32 := rfl
  rw [n] at e us
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  have us := grow us (instruction_wrote q2 (by omega)) (by omega)
  only_reads_left h
  rw [reads h]
  exact us

/-- The release is account 2, and the curve names it. -/
theorem handover_release {arr c r : UInt64} {s t : SvmState} (h : handoverRelease arr c s = .ok r t) (room : 136 ≤ s.stackSp.toNat) :
    r = nth s arr 2 + 88 ∧ readPubkey s (nth s arr 2 + 8) = readPubkey s (c + Crv.release) ∧ Uses 136 s t := by
  unfold handoverRelease configRecord at h
  simp only [Curve.acc, bind_assoc, pure_bind] at h
  lx release e0 at h
  bx x1 q1 at h
  obtain ⟨z1, k1⟩ := key_same_ok q1
  rw [z1] at h
  lx config e1 at h
  bx x2 q2 at h
  rw [reads q2] at h
  bx x3 q3 at h
  rw [reads q3] at h
  bx x4 q4 at h
  rw [(record_ok q4).2] at h
  bx x5 q5 at h
  rw [reads q5] at h
  bx x6 q6 at h
  have us := config_uses q6 room
  bx x7 q7 at h
  rw [reads q7] at h
  unfold releaseRecord at h
  bx x8 q8 at h
  rw [reads q8] at h
  bx x9 q9 at h
  rw [reads q9] at h
  obtain ⟨er, z⟩ := record_ok h
  subst e0
  exact ⟨er, k1, z ▸ us⟩

theorem commitment_uses {evidence out : UInt64} {k : Nat} {u : Unit} {s0 s t : SvmState} (h : evidenceCommitment evidence out s = .ok u t)
    (us : Uses k s0 s) (room : 56 ≤ s.stackSp.toNat) (below : out.toNat + 32 ≤ s0.stackSp.toNat) : Uses (k + 56) s0 t := by
  have t0 := s0.stackSp.toNat_lt
  have t1 := s.stackSp.toNat_lt
  have low := us.low
  unfold evidenceCommitment at h
  bx x al at h
  obtain ⟨e, -, ua⟩ := alloc_ok al (by decide) (show (56 : UInt64).toNat ≤ s.stackSp.toNat from room)
  rename_i b
  have n : (56 : UInt64).toNat = 56 := rfl
  rw [n] at e ua
  have wb : b.toNat + 56 < 2 ^ 64 := by omega
  bx y1 d1 at h
  have p0 := off (p := b) (o := 0) (n := 0) rfl (by omega)
  have ua := grow ua (stored64 d1 (by omega)) (by omega)
  bx y2 d2 at h
  have ua := grow ua (curve_part (n := 56) d2 (by decide) wb) (by omega)
  bx y3 d3 at h
  have ua := grow ua (curve_part (n := 56) d3 (by decide) wb) (by omega)
  bx y4 d4 at h
  rw [reads d4] at h
  bx y5 d5 at h
  have ua := grow ua (curve_part (n := 56) d5 (by decide) wb) (by omega)
  bx y6 sha at h
  rw [reads h]
  exact grow (us.trans ua) (sha_wrote sha (by omega)) below

theorem quad_same {k : Nat} {x o : UInt64} {s y : SvmState} (us : Uses k s y) (a : Near s (x + 88)) (m : o.toNat ≤ 4096) :
    y.readU32 (x + 88 + o) = s.readU32 (x + 88 + o) := by
  have a1 := a.1
  have a2 := a.2
  have e : (x + 88 + o).toNat = (x + 88).toNat + o.toNat := plus (by omega)
  exact us.r32 (by omega) (by omega)

/-- The checks of `finalize`, with what they read taken at the state `s` in which they begin. -/
theorem checks_final {arr program : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (inp : Input s arr n) (all : 17 ≤ n)
    (room : 1000 ≤ s.stackSp.toNat) (h : finalizeChecks arr (nth s arr 0 + 88) program s = .ok u t) : Final s arr := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := inp.low; have := inp.high; omega
  -- what is read later on is what was there at the beginning
  have slot {k : Nat} {y : SvmState} (us : Uses k s y) (i : UInt64) (l : i.toNat < 17) : nth y arr i = nth s arr i :=
    inp.same us.ran i (by omega)
  have acc (i : UInt64) (l : i.toNat < 17) := near (inp.acc i (by omega)) top
  have name {k : Nat} {y : SvmState} (us : Uses k s y) (i : UInt64) (l : i.toNat < 17) :
      readPubkey y (nth s arr i + 8) = readPubkey s (nth s arr i + 8) := us.name (acc i l).1 (by decide)
  have field {k : Nat} {y : SvmState} (us : Uses k s y) (i o : UInt64) (l : i.toNat < 17) (m : o.toNat ≤ 4096) :
      readPubkey y (nth s arr i + 88 + o) = readPubkey s (nth s arr i + 88 + o) := us.name (acc i l).2 m
  have word {k : Nat} {y : SvmState} (us : Uses k s y) (i o : UInt64) (l : i.toNat < 17) (m : o.toNat ≤ 4096) :
      y.readU64 (nth s arr i + 88 + o) = s.readU64 (nth s arr i + 88 + o) := us.word (acc i l).2 m
  have quad {k : Nat} {y : SvmState} (us : Uses k s y) (i o : UInt64) (l : i.toNat < 17) (m : o.toNat ≤ 4096) :
      y.readU32 (nth s arr i + 88 + o) = s.readU32 (nth s arr i + 88 + o) := quad_same us (acc i l).2 m
  unfold finalizeChecks at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  bx x1 q1 at h
  obtain ⟨e1, z1⟩ := load8_ok.mp q1
  rw [z1] at h
  bx x2 q2 at h
  obtain ⟨c2, z2⟩ := require_ok.mp q2
  rw [z2] at h
  lx sysvar e3 at h
  bx x3 q3 at h
  have u3 := top_uses q3 (by omega)
  have r3 := u3.room
  bx x4 q4 at h
  obtain ⟨er, k2, u4⟩ := handover_release q4 (by omega)
  rw [er] at h
  have us := u3.trans u4
  have r4 := us.room
  have l4 := us.low
  rw [slot u3 2 (by decide), name u3 2 (by decide), field u3 0 Crv.release (by decide) (by decide)] at k2
  rw [slot u3 2 (by decide)] at h
  lx a15 e15 at h
  replace e15 := e15.trans (slot us 15 (by decide))
  bx x5 q5 at h
  obtain ⟨z5, k15⟩ := key_same_ok q5
  rw [z5] at h
  lx a7 e7 at h
  replace e7 := e7.trans (slot us 7 (by decide))
  bx x6 q6 at h
  obtain ⟨z6, k7⟩ := key_same_ok q6
  rw [z6] at h
  lx a6 e6 at h
  replace e6 := e6.trans (slot us 6 (by decide))
  bx x7 q7 at h
  obtain ⟨z7, k6⟩ := key_same_ok q7
  rw [z7] at h
  lx a16 e16 at h
  replace e16 := e16.trans (slot us 16 (by decide))
  bx x8 q8 at h
  obtain ⟨z8, k16⟩ := key_same_ok q8
  rw [z8] at h
  lx a4 e4 at h
  replace e4 := e4.trans (slot us 4 (by decide))
  bx x9 q9 at h
  obtain ⟨z9, k4⟩ := key_same_ok q9
  rw [z9] at h
  lx a5 e5 at h
  replace e5 := e5.trans (slot us 5 (by decide))
  bx x10 q10 at h
  obtain ⟨z10, k5⟩ := key_same_ok q10
  rw [z10] at h
  subst e15 e7 e6 e16 e4 e5
  rw [name us 15 (by decide), field us 0 Crv.pool (by decide) (by decide)] at k15
  rw [name us 7 (by decide), field us 0 Crv.reserveReceiver (by decide) (by decide)] at k7
  rw [name us 6 (by decide), field us 2 Rel.vault (by decide) (by decide)] at k6
  rw [name us 16 (by decide), field us 2 Rel.preState (by decide) (by decide)] at k16
  rw [name us 4 (by decide), field us 0 Crv.shareMint (by decide) (by decide)] at k4
  rw [name us 5 (by decide), field us 0 Crv.escrow (by decide) (by decide)] at k5
  -- the hash of the evidence, in a block of its own
  have next := bind_ok.mp h
  clear h
  obtain ⟨hash, x11, al, h⟩ := next
  obtain ⟨eh, -, ua⟩ := alloc_ok al (by decide) (show (32 : UInt64).toNat ≤ x4.stackSp.toNat by change 32 ≤ _; omega)
  have n32 : (32 : UInt64).toNat = 32 := rfl
  rw [n32] at eh ua
  have us := us.trans ua
  have r11 := us.room
  lx a3 _e3 at h
  bx x12 q12 at h
  have us := commitment_uses q12 us (by omega) (by omega)
  bx x13 q13 at h
  obtain ⟨-, z13⟩ := (pubkeyEq_ok_iff ..).mp q13
  rw [z13] at h
  bx x14 q14 at h
  rw [(require_ok.mp q14).2] at h
  bx x15 q15 at h
  obtain ⟨z15, shares⟩ := shares_final q15
  rw [z15] at h
  bx xv qv at h
  rw [reads qv] at h
  bx xw qw at h
  rw [reads qw] at h
  bx x16 q16 at h
  obtain ⟨z16, money⟩ := money_final q16
  rw [z16] at h
  lx a9 e9 at h
  replace e9 := e9.trans (slot us 9 (by decide))
  bx x17 q17 at h
  obtain ⟨-, k9⟩ := key_same_ok q17
  subst e9
  rw [name us 9 (by decide), field us 2 Rel.verifier (by decide) (by decide)] at k9
  rw [slot us 4 (by decide), slot us 15 (by decide)] at shares
  rw [slot us 5 (by decide), slot us 6 (by decide), slot us 7 (by decide)] at money
  obtain ⟨m1, m2, m3, m4⟩ := shares
  obtain ⟨n1, n2, n3⟩ := money
  unfold supplyAt at m1
  rw [word us 4 Mint.supply (by decide) (by decide), word us 0 Crv.supply (by decide) (by decide)] at m1
  rw [quad us 4 Mint.authorityTag (by decide) (by decide)] at m2
  rw [field us 4 Mint.authority (by decide) (by decide), name us 15 (by decide)] at m3
  rw [quad us 4 Mint.freezeTag (by decide) (by decide)] at m4
  unfold held at n1 n2
  rw [word us 5 Tok.amount (by decide) (by decide), word us 0 Crv.escrowAfter (by decide) (by decide)] at n1
  rw [word us 6 Tok.amount (by decide) (by decide), word us 0 Crv.vaultBefore (by decide) (by decide),
    word us 0 Crv.capitalPaid (by decide) (by decide), word us 0 Crv.bufferPaid (by decide) (by decide)] at n2
  rw [us.word (acc 7 (by decide)).1 (by decide)] at n3
  exact ⟨e1.symm.trans (eq_of_beq c2), k2, k15, k7, k6, k16, k4, k5, k9, ⟨m1, m2, m3, m4⟩, ⟨by unfold held; exact n1, by unfold held; exact n2, n3⟩⟩

/-- **finalize_checked.** An accepted `finalize` has found all this at its entry: the supply of the share mint is the one that
    the curve recorded, only the pool that the curve names can mint, nobody can freeze, and escrow and vault hold what the
    handover left. -/
theorem finalize_checked {arr data program count : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (inp : Input s arr n) (all : 17 ≤ n)
    (room : 100000 ≤ s.stackSp.toNat) (h : finalize arr data program count s = .ok u t) : Final s arr := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := inp.low; have := inp.high; omega
  have acc (i : UInt64) (l : i.toNat < 17) := near (inp.acc i (by omega)) top
  unfold finalize at h
  bx x1 q1 at h
  rw [reads q1] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨a0, x2, q2, h⟩ := next
  obtain ⟨e2, z2⟩ := load64_ok.mp q2
  rw [z2] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨c, x3, q3, h⟩ := next
  obtain ⟨ec, us, -⟩ := curve_ok q3 (by omega)
  bx x4 q4 at h
  clear h
  have r3 := us.room
  have l3 := us.low
  have slot (i : UInt64) (l : i.toNat < 17) : nth x3 arr i = nth s arr i := inp.same us.ran i (by omega)
  have name (i : UInt64) (l : i.toNat < 17) : readPubkey x3 (nth s arr i + 8) = readPubkey s (nth s arr i + 8) :=
    us.name (acc i l).1 (by decide)
  have field (i o : UInt64) (l : i.toNat < 17) (m : o.toNat ≤ 4096) :
      readPubkey x3 (nth s arr i + 88 + o) = readPubkey s (nth s arr i + 88 + o) := us.name (acc i l).2 m
  have word (i o : UInt64) (l : i.toNat < 17) (m : o.toNat ≤ 4096) :
      x3.readU64 (nth s arr i + 88 + o) = s.readU64 (nth s arr i + 88 + o) := us.word (acc i l).2 m
  have quad (i o : UInt64) (l : i.toNat < 17) (m : o.toNat ≤ 4096) :
      x3.readU32 (nth s arr i + 88 + o) = s.readU32 (nth s arr i + 88 + o) := quad_same us (acc i l).2 m
  have inp3 : Input x3 arr n := by
    refine ⟨Nat.le_trans l3 inp.low, inp.high, fun i l => ?_, fun i j li lj => ?_⟩
    · rw [inp.same us.ran i l]; exact inp.acc i l
    · rw [inp.same us.ran i li, inp.same us.ran j lj]; exact inp.apart i j li lj
  rw [ec, e2, show s.readU64 (arr + 8 * 0) = nth x3 arr 0 from (slot 0 (by decide)).symm] at q4
  have f := checks_final inp3 all (by omega) q4
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, ⟨m1, m2, m3, m4⟩, ⟨n1, n2, n3⟩⟩ := f
  simp only [slot 0 (by decide), slot 2 (by decide), slot 4 (by decide), slot 5 (by decide), slot 6 (by decide), slot 7 (by decide),
    slot 9 (by decide), slot 15 (by decide), slot 16 (by decide)] at *
  unfold supplyAt at m1
  unfold held at n1 n2
  rw [us.byte (acc 0 (by decide)).2 (by decide)] at f1
  rw [name 2 (by decide), field 0 Crv.release (by decide) (by decide)] at f2
  rw [name 15 (by decide), field 0 Crv.pool (by decide) (by decide)] at f3
  rw [name 7 (by decide), field 0 Crv.reserveReceiver (by decide) (by decide)] at f4
  rw [name 6 (by decide), field 2 Rel.vault (by decide) (by decide)] at f5
  rw [name 16 (by decide), field 2 Rel.preState (by decide) (by decide)] at f6
  rw [name 4 (by decide), field 0 Crv.shareMint (by decide) (by decide)] at f7
  rw [name 5 (by decide), field 0 Crv.escrow (by decide) (by decide)] at f8
  rw [name 9 (by decide), field 2 Rel.verifier (by decide) (by decide)] at f9
  rw [word 4 Mint.supply (by decide) (by decide), word 0 Crv.supply (by decide) (by decide)] at m1
  rw [quad 4 Mint.authorityTag (by decide) (by decide)] at m2
  rw [field 4 Mint.authority (by decide) (by decide), name 15 (by decide)] at m3
  rw [quad 4 Mint.freezeTag (by decide) (by decide)] at m4
  rw [word 5 Tok.amount (by decide) (by decide), word 0 Crv.escrowAfter (by decide) (by decide)] at n1
  rw [word 6 Tok.amount (by decide) (by decide), word 0 Crv.vaultBefore (by decide) (by decide),
    word 0 Crv.capitalPaid (by decide) (by decide), word 0 Crv.bufferPaid (by decide) (by decide)] at n2
  rw [us.word (acc 7 (by decide)).1 (by decide)] at n3
  exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, ⟨m1, m2, m3, m4⟩, ⟨by unfold held; exact n1, by unfold held; exact n2, n3⟩⟩

/-! ### What the Register record takes -/

theorem core_account {a owner size : UInt64} {magic : UInt32} {u : Unit} {s t : SvmState}
    (h : requireCoreAccount a owner size magic s = .ok u t) :
    t = s ∧ readPubkey s (a + 40) = readPubkey s owner ∧ s.readU64 (a + 80) = size ∧ s.readU32 (a + 88 + 0) = magic := by
  unfold requireCoreAccount at h
  obtain ⟨_, x1, p1, h1⟩ := bind_ok.mp h
  obtain ⟨e, rfl⟩ := (pubkeyEq_ok_iff ..).mp p1
  obtain ⟨_, x2, q1, h2⟩ := bind_ok.mp h1
  obtain ⟨c1, rfl⟩ := require_ok.mp q1
  subst e
  obtain ⟨_, x3, p2, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, rfl⟩ := load64_ok.mp p2
  obtain ⟨_, x4, p3, h4⟩ := bind_ok.mp h3
  obtain ⟨c2, rfl⟩ := require_ok.mp p3
  obtain ⟨_, x5, p4, h5⟩ := bind_ok.mp h4
  obtain ⟨rfl, rfl⟩ := load32_ok.mp p4
  obtain ⟨c3, rfl⟩ := require_ok.mp h5
  exact ⟨rfl, of_decide_eq_true c1, eq_of_beq c2, eq_of_beq c3⟩

/-- **finalize_copies_checked.** What `finalize` copies into the Register record comes from a market and a portfolio that the
    program of the release's DEX (account 16's owner) holds, each with the length and mark of its kind, and the price unit of
    the data is the one that the price account of the length of a record names. -/
theorem finalize_copies_checked {arr data : UInt64} {u : Unit} {s t : SvmState} (h : finalizeCopied arr data s = .ok u t) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    t = s ∧
      readPubkey s (a 17 + 40) = readPubkey s (a 16 + 40) ∧ s.readU64 (a 17 + 80) = coreMarketSize ∧
      s.readU32 (a 17 + 88 + 0) = coreMarketMagic ∧
      readPubkey s (a 18 + 40) = readPubkey s (a 16 + 40) ∧ s.readU64 (a 18 + 80) = corePortfolioSize ∧
      s.readU32 (a 18 + 88 + 0) = corePortfolioMagic ∧
      s.readU64 (a 3 + 80) = sourceSize ∧ s.readU64 (data + 9) = (s.readU8 (a 3 + 88 + sourceUnit)).toUInt64 := by
  intro a
  unfold finalizeCopied at h
  simp only [Curve.acc] at h
  obtain ⟨_, x1, q1, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q1
  obtain ⟨_, x2, q2, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q2
  obtain ⟨_, x3, q3, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, o1, s1, m1⟩ := core_account q3
  obtain ⟨_, x4, q4, h4⟩ := bind_ok.mp h3
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q4
  obtain ⟨_, x5, q5, h5⟩ := bind_ok.mp h4
  obtain ⟨rfl, o2, s2, m2⟩ := core_account q5
  obtain ⟨_, x6, q6, h6⟩ := bind_ok.mp h5
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q6
  obtain ⟨_, x7, q7, h7⟩ := bind_ok.mp h6
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q7
  obtain ⟨_, x8, q8, h8⟩ := bind_ok.mp h7
  obtain ⟨c1, rfl⟩ := require_ok.mp q8
  obtain ⟨_, x9, q9, h9⟩ := bind_ok.mp h8
  obtain ⟨rfl, rfl⟩ := load64_ok.mp q9
  obtain ⟨_, x10, q10, h10⟩ := bind_ok.mp h9
  obtain ⟨rfl, rfl⟩ := load8_ok.mp q10
  obtain ⟨c2, rfl⟩ := require_ok.mp h10
  exact ⟨rfl, o1, s1, m1, o2, s2, m2, eq_of_beq c1, eq_of_beq c2⟩

end PerpUpG0004.FinalizeChecked
