/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A market whose pool has no share left: what the Verifier's assertion reads, and that such a pool mints no share for a
  deposit. Every theorem is about the function that the program calls, for every state of the memory.
-/
import PerpUpG0003.Steps
import PerpUpG0004.Verifier.Ended
import PerpUpG0004.LpRuns

set_option autoImplicit false

namespace PerpUpG0004.EmptiedProofs

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004

/-! ### emptied_only_by_assertion, the Verifier's half: **assert_emptied_reads** -/

theorem key_read {p w0 w1 w2 w3 : UInt64} {b : Bool} {s t : SvmState} (h : Verifier.keyIs p w0 w1 w2 w3 s = .ok b t) :
    t = s ∧ (b = true → readPubkey s p = ⟨w0, w1, w2, w3⟩) := by
  unfold Verifier.keyIs at h
  obtain ⟨_, _, h0, h⟩ := bind_ok.mp h
  obtain ⟨e0, x0⟩ := load64_ok.mp h0
  rw [x0] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := load64_ok.mp h3
  rw [x3] at h
  obtain ⟨eb, et⟩ := pure_ok.mp h
  refine ⟨et, fun yes => ?_⟩
  rw [eb, e0, e1, e2, e3] at yes
  simp only [Bool.and_eq_true, beq_iff_eq] at yes
  have z : p + 0 = p := by simp
  simp only [readPubkey, Pubkey.mk.injEq]
  exact ⟨by simpa [z] using yes.1.1.1, yes.1.1.2, yes.1.2, yes.2⟩

/-- The share mint `mint` belongs to Token and counts no share, and the pool record at `l` has none locked, none
    waiting for a redemption and none owed. -/
structure NoShares (s : SvmState) (mint l : UInt64) : Prop where
  token : readPubkey s (mint + 40) =
    ⟨Verifier.TOKEN_PROGRAM_0, Verifier.TOKEN_PROGRAM_1, Verifier.TOKEN_PROGRAM_2, Verifier.TOKEN_PROGRAM_3⟩
  size : s.readU64 (mint + 80) = Verifier.mintSize
  initialized : s.readU8 (mint + 88 + Verifier.Mnt.initialized) = 1
  supply : s.readU64 (mint + 88 + Verifier.Mnt.supply) = 0
  locked : s.readU64 (l + Verifier.Pool.lockedShares) = 0
  pending : s.readU64 (l + Verifier.Pool.pendingRedeem) = 0
  owed : s.readU64 (l + Verifier.Pool.owedShares) = 0

theorem no_shares {mint l : UInt64} {u : Unit} {s t : SvmState} (h : Verifier.checkNoShares mint l s = .ok u t) :
    t = s ∧ NoShares s mint l := by
  unfold Verifier.checkNoShares at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨x1, owner⟩ := key_read h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨len, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := len_ok.mp h3
  rw [x3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, x4⟩ := require_ok.mp h4
  rw [x4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨e5, x5⟩ := load8_ok.mp h5
  rw [x5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨c6, x6⟩ := require_ok.mp h6
  rw [x6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨e7, x7⟩ := load64_ok.mp h7
  rw [x7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h
  obtain ⟨c8, x8⟩ := require_ok.mp h8
  rw [x8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨e9, x9⟩ := load64_ok.mp h9
  rw [x9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  obtain ⟨c10, x10⟩ := require_ok.mp h10
  rw [x10] at h
  obtain ⟨_, _, h11, h⟩ := bind_ok.mp h
  obtain ⟨e11, x11⟩ := load64_ok.mp h11
  rw [x11] at h
  obtain ⟨_, _, h12, h⟩ := bind_ok.mp h
  obtain ⟨c12, x12⟩ := require_ok.mp h12
  rw [x12] at h
  obtain ⟨_, _, h13, h⟩ := bind_ok.mp h
  obtain ⟨e13, x13⟩ := load64_ok.mp h13
  rw [x13] at h
  obtain ⟨c14, x14⟩ := require_ok.mp h
  have data : AccountView.dataPtr mint = mint + 88 := rfl
  rw [data] at e5 e7
  refine ⟨x14, ⟨owner c2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [e3] using c4
  · simpa [e5] using c6
  · simpa [e7] using c8
  · simpa [e9] using c10
  · simpa [e11] using c12
  · simpa [e13] using c14

theorem same_ok {a b err : UInt64} {u : Unit} {s t : SvmState} (h : Verifier.requireSame a b err s = .ok u t) :
    t = s ∧ readPubkey s a = readPubkey s b := by
  unfold Verifier.requireSame at h
  obtain ⟨c, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨ec, x1⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [x1] at h
  obtain ⟨c2, x2⟩ := require_ok.mp h
  rw [ec, decide_eq_true_eq] at c2
  exact ⟨x2, c2⟩

theorem release_read {a program d : UInt64} {s t : SvmState} (h : Verifier.releaseRecord a program s = .ok d t) :
    t = s ∧ d = a + 88 ∧
      readPubkey s (a + 40) =
        ⟨Verifier.REGISTER_PROGRAM_0, Verifier.REGISTER_PROGRAM_1, Verifier.REGISTER_PROGRAM_2, Verifier.REGISTER_PROGRAM_3⟩ ∧
      s.readU64 (a + 80) = Verifier.releaseSize ∧ readPubkey s (a + 88 + Verifier.Rel.verifier) = readPubkey s program := by
  unfold Verifier.releaseRecord at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨x1, owner⟩ := key_read h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := len_ok.mp h3
  rw [x3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, x4⟩ := require_ok.mp h4
  rw [x4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨-, x5⟩ := load64_ok.mp h5
  rw [x5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨-, x6⟩ := require_ok.mp h6
  rw [x6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨x7, verifier⟩ := same_ok h7
  rw [x7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h
  obtain ⟨-, x8⟩ := load16_ok.mp h8
  rw [x8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨-, x9⟩ := require_ok.mp h9
  rw [x9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  obtain ⟨-, x10⟩ := load64_ok.mp h10
  rw [x10] at h
  obtain ⟨_, _, h11, h⟩ := bind_ok.mp h
  obtain ⟨-, x11⟩ := require_ok.mp h11
  rw [x11] at h
  obtain ⟨_, _, h12, h⟩ := bind_ok.mp h
  obtain ⟨-, x12⟩ := load8_ok.mp h12
  rw [x12] at h
  obtain ⟨_, _, h13, h⟩ := bind_ok.mp h
  obtain ⟨-, x13⟩ := require_ok.mp h13
  rw [x13] at h
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  exact ⟨eb, ea, owner c2, e3 ▸ eq_of_beq c4, verifier⟩

theorem pool_read {a wrapper d : UInt64} {s t : SvmState} (h : Verifier.poolRecord a wrapper s = .ok d t) :
    t = s ∧ d = a + 88 ∧ readPubkey s (a + 40) = readPubkey s wrapper ∧ s.readU64 (a + 80) = Verifier.poolSize := by
  unfold Verifier.poolRecord at h
  obtain ⟨c, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨ec, x1⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := len_ok.mp h3
  rw [x3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, x4⟩ := require_ok.mp h4
  rw [x4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨-, x5⟩ := load64_ok.mp h5
  rw [x5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨-, x6⟩ := require_ok.mp h6
  rw [x6] at h
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  rw [ec, decide_eq_true_eq] at c2
  exact ⟨eb, ea, c2, e3 ▸ eq_of_beq c4⟩

/-- What `AssertEmptiedV1` has read of its accounts [release, market, pool, share mint]. -/
structure Emptied (s : SvmState) (program release market pool mint : UInt64) : Prop where
  register : readPubkey s (release + 40) =
    ⟨Verifier.REGISTER_PROGRAM_0, Verifier.REGISTER_PROGRAM_1, Verifier.REGISTER_PROGRAM_2, Verifier.REGISTER_PROGRAM_3⟩
  releaseSize : s.readU64 (release + 80) = Verifier.releaseSize
  verifier : readPubkey s (release + 88 + Verifier.Rel.verifier) = readPubkey s program
  poolSize : s.readU64 (pool + 80) = Verifier.poolSize
  owner : readPubkey s (pool + 40) = readPubkey s (release + 88 + Verifier.Rel.wrapper)
  market : readPubkey s (pool + 88 + Verifier.Pool.market) = readPubkey s (market + 8)
  release : readPubkey s (pool + 88 + Verifier.Pool.release) = readPubkey s (release + 8)
  shareMint : readPubkey s (pool + 88 + Verifier.Pool.shareMint) = readPubkey s (mint + 8)
  shares : NoShares s mint (pool + 88)

/-- **assert_emptied_reads.** A successful assertion writes nothing and has found the pool of this release, market
    and share mint without any share. The release is a record of the Register that names the program whose id is at `program`. -/
theorem assert_emptied_reads {arr program : UInt64} {u : Unit} {s t : SvmState}
    (h : Verifier.assertEmptied arr program s = .ok u t) :
    t = s ∧ Emptied s program (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 2))
      (s.readU64 (arr + 8 * 3)) := by
  unfold Verifier.assertEmptied at h
  obtain ⟨a0, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨r, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨x2, er, register, releaseSize, verifier⟩ := release_read h2
  rw [x2] at h
  obtain ⟨a2, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := load64_ok.mp h3
  rw [x3] at h
  obtain ⟨l, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨x4, el, owner, poolSize⟩ := pool_read h4
  rw [x4] at h
  obtain ⟨k1, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨a1, _, h5a, h5b⟩ := bind_ok.mp h5
  obtain ⟨e5, x5⟩ := load64_ok.mp h5a
  obtain ⟨ek1, y1⟩ := pure_ok.mp h5b
  rw [y1, x5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨x6, market⟩ := same_ok h6
  rw [x6] at h
  obtain ⟨k0, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨a0', _, h7a, h7b⟩ := bind_ok.mp h7
  obtain ⟨e7, x7⟩ := load64_ok.mp h7a
  obtain ⟨ek0, y0⟩ := pure_ok.mp h7b
  rw [y0, x7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h
  obtain ⟨x8, release⟩ := same_ok h8
  rw [x8] at h
  obtain ⟨k3, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨a3, _, h9a, h9b⟩ := bind_ok.mp h9
  obtain ⟨e9, x9⟩ := load64_ok.mp h9a
  obtain ⟨ek3, y3⟩ := pure_ok.mp h9b
  rw [y3, x9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  obtain ⟨x10, shareMint⟩ := same_ok h10
  rw [x10] at h
  obtain ⟨a, _, h11, h⟩ := bind_ok.mp h
  obtain ⟨e11, x11⟩ := load64_ok.mp h11
  rw [x11] at h
  obtain ⟨et, shares⟩ := no_shares h
  subst e1 e3 er el ek1 e5 ek0 e7 ek3 e9 e11
  exact ⟨et, ⟨register, releaseSize, verifier, poolSize, owner, market, release, shareMint, shares⟩⟩

/-! ### empty_stays_empty: a pool without a share mints none -/

theorem nothing_minted (amount minOut base : UInt64) :
    Wrapper.mintedShares amount minOut 0 base = 0 := by
  unfold Wrapper.mintedShares
  simp

theorem nothing_deposited (amount minOut equity profit buffer : UInt64) :
    Wrapper.depositShares amount minOut 0 equity profit buffer = 0 := by
  unfold Wrapper.depositShares
  simp [nothing_minted]

theorem nothing_joined (amount minOut equity profit buffer rise : UInt64) :
    Wrapper.joinShares amount minOut 0 equity profit buffer rise = 0 := by
  unfold Wrapper.joinShares
  simp [nothing_deposited]

/-- The execution of a deposit, asked for before or after the mark, is its return when the pool counts no share: a
    successful run is one by the user of the request, account 0, and a successful run of the return from the same memory. -/
theorem empty_deposit_returns {arr way r v : UInt64} {u : Unit} {s t : SvmState}
    (zero : s.readU64 (v + Wrapper.PoolVal.total) = 0) (h : Wrapper.executeDeposit arr way r v s = .ok u t) :
    readPubkey s (s.readU64 (arr + 8 * 0) + 8) = readPubkey s (r + Wrapper.Req.user) ∧
      Wrapper.returnAsset arr way r s = .ok u t := by
  unfold Wrapper.executeDeposit at h
  obtain ⟨amount, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨total, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2] at h
  obtain ⟨equity, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨-, x3⟩ := load64_ok.mp h3
  rw [x3] at h
  obtain ⟨profit, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, x4⟩ := load64_ok.mp h4
  rw [x4] at h
  obtain ⟨buffer, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨-, x5⟩ := load64_ok.mp h5
  rw [x5] at h
  obtain ⟨least, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨-, x6⟩ := load64_ok.mp h6
  rw [x6] at h
  obtain ⟨rise, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨-, x7⟩ := load64_ok.mp h7
  rw [x7] at h
  rw [show total = 0 from e2.trans zero, nothing_joined] at h
  exact LpRuns.holder_ok h

end PerpUpG0004.EmptiedProofs
