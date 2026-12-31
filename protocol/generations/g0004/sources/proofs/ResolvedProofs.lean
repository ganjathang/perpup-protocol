/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A market that has ended: what the Verifier's assertion reads before the Register records a market as resolved. Every
  theorem is about the function that the program calls, for every state of the memory.
-/
import PerpUpG0004.EmptiedProofs

set_option autoImplicit false

namespace PerpUpG0004.ResolvedProofs

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004 PerpUpG0004.EmptiedProofs

/-- `market` holds the market that the pool record at `l` names by number, in the DEX of the release record at `r`. -/
def OfPool (s : SvmState) (market r l : UInt64) : Prop :=
  readPubkey s (market + 88 + Verifier.Mkt.dex) = readPubkey s (r + Verifier.Rel.preState) ∧
    s.readU64 (market + 88 + Verifier.Mkt.marketId) = s.readU64 (l + Verifier.Pool.marketId)

/-- The four ways in which the market of a pool has ended. -/
inductive Ended (s : SvmState) (market r l : UInt64) : Prop
  /-- The account is not Core's any more. -/
  | left (owner : readPubkey s (market + 40) ≠ readPubkey s (r + Verifier.Rel.core))
  /-- Core has closed it. -/
  | closed (long : 4 ≤ s.readU64 (market + 80)) (marker : s.readU32 (market + 88) = Verifier.closedMagic)
  /-- Core keeps another market there. -/
  | replaced (size : s.readU64 (market + 80) = Verifier.marketSize) (marker : s.readU32 (market + 88) = Verifier.marketMagic)
      (other : ¬ OfPool s market r l)
  /-- It is the pool's market and Core has resolved it. -/
  | resolved (size : s.readU64 (market + 80) = Verifier.marketSize) (marker : s.readU32 (market + 88) = Verifier.marketMagic)
      (same : OfPool s market r l) (status : s.readU8 (market + 88 + Verifier.Mkt.status) = 2)

theorem same_pool {market r l : UInt64} {b : Bool} {s t : SvmState} (h : Verifier.samePoolMarket (market + 88) r l s = .ok b t) :
    t = s ∧ (b = true ↔ OfPool s market r l) := by
  unfold Verifier.samePoolMarket at h
  obtain ⟨c, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨ec, x1⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [x1] at h
  unfold OfPool
  split at h
  · rename_i no
    obtain ⟨eb, et⟩ := pure_ok.mp h
    refine ⟨et, ?_⟩
    rw [ec] at no
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at no
    rw [eb]
    exact ⟨fun z => Bool.noConfusion z, fun z => absurd z.1 no⟩
  · rename_i yes
    rw [ec] at yes
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at yes
    obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
    obtain ⟨e2, x2⟩ := load64_ok.mp h2
    rw [x2] at h
    obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
    obtain ⟨e3, x3⟩ := load64_ok.mp h3
    rw [x3] at h
    obtain ⟨eb, et⟩ := pure_ok.mp h
    refine ⟨et, ?_⟩
    rw [eb, e2, e3, beq_iff_eq]
    exact ⟨fun z => ⟨yes, z⟩, fun z => z.2⟩

/-- **terminal_ok.** The check writes nothing and passes only for a market that has ended. -/
theorem terminal_ok {market r l : UInt64} {u : Unit} {s t : SvmState} (h : Verifier.requireTerminal market r l s = .ok u t) :
    t = s ∧ Ended s market r l := by
  unfold Verifier.requireTerminal at h
  have data : AccountView.dataPtr market = market + 88 := rfl
  have owner : AccountView.ownerPtr market = market + 40 := rfl
  simp only [data, owner] at h
  obtain ⟨c, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨ec, x1⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [x1] at h
  split at h
  · obtain ⟨len, _, h2, h⟩ := bind_ok.mp h
    obtain ⟨e2, x2⟩ := len_ok.mp h2
    rw [x2] at h
    obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
    obtain ⟨c3, x3⟩ := require_ok.mp h3
    rw [x3] at h
    obtain ⟨magic, _, h4, h⟩ := bind_ok.mp h
    obtain ⟨e4, x4⟩ := load32_ok.mp h4
    rw [x4] at h
    rw [UInt64.add_zero] at e4
    split at h
    · rename_i dead
      exact ⟨(pure_ok.mp h).2, .closed (e2 ▸ of_decide_eq_true c3) (e4 ▸ eq_of_beq dead)⟩
    · obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
      obtain ⟨c5, x5⟩ := require_ok.mp h5
      rw [x5] at h
      rw [Bool.and_eq_true] at c5
      have marker := e4.symm.trans (eq_of_beq c5.1)
      have size := e2.symm.trans (eq_of_beq c5.2)
      obtain ⟨b, _, h6, h⟩ := bind_ok.mp h
      obtain ⟨x6, same⟩ := same_pool h6
      rw [x6] at h
      split at h
      · rename_i no
        refine ⟨(pure_ok.mp h).2, .replaced size marker fun z => ?_⟩
        rw [same.mpr z] at no
        exact absurd no (by decide)
      · rename_i yes
        obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
        obtain ⟨e7, x7⟩ := load8_ok.mp h7
        rw [x7] at h
        obtain ⟨c8, x8⟩ := require_ok.mp h
        refine ⟨x8, .resolved size marker (same.mp ?_) (e7.symm.trans (eq_of_beq c8))⟩
        cases b with
        | true => rfl
        | false => exact absurd rfl yes
  · rename_i no
    rw [ec, decide_eq_true_eq] at no
    exact ⟨(pure_ok.mp h).2, .left no⟩

/-- What `AssertResolvedV1` has read of its accounts [release, market, pool]. -/
structure Resolved (s : SvmState) (program release market pool : UInt64) : Prop where
  register : readPubkey s (release + 40) =
    ⟨Verifier.REGISTER_PROGRAM_0, Verifier.REGISTER_PROGRAM_1, Verifier.REGISTER_PROGRAM_2, Verifier.REGISTER_PROGRAM_3⟩
  releaseSize : s.readU64 (release + 80) = Verifier.releaseSize
  verifier : readPubkey s (release + 88 + Verifier.Rel.verifier) = readPubkey s program
  poolSize : s.readU64 (pool + 80) = Verifier.poolSize
  owner : readPubkey s (pool + 40) = readPubkey s (release + 88 + Verifier.Rel.wrapper)
  ofMarket : readPubkey s (pool + 88 + Verifier.Pool.market) = readPubkey s (market + 8)
  ofRelease : readPubkey s (pool + 88 + Verifier.Pool.release) = readPubkey s (release + 8)
  ended : Ended s market (release + 88) (pool + 88)

/-- **assert_resolved_reads.** A successful assertion writes nothing and has found the pool of this release and market, and
    that market has ended. The release is a record of the Register that names the program whose id is at `program`. -/
theorem assert_resolved_reads {arr program : UInt64} {u : Unit} {s t : SvmState} (h : Verifier.assertResolved arr program s = .ok u t) :
    t = s ∧ Resolved s program (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 2)) := by
  unfold Verifier.assertResolved at h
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
  obtain ⟨a, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨e9, x9⟩ := load64_ok.mp h9
  rw [x9] at h
  obtain ⟨et, ended⟩ := terminal_ok h
  subst e1 e3 er el ek1 e5 ek0 e7 e9
  exact ⟨et, ⟨register, releaseSize, verifier, poolSize, owner, market, release, ended⟩⟩

end PerpUpG0004.ResolvedProofs
