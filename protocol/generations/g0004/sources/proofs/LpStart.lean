/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the Verifier's checks of a graduation say of the shares of the new pool: the pool record belongs to the program that
  the release names, no share is locked, the lock epoch is zero, nothing is unpaid, and the release escrow that the record
  names is an empty token account. The offsets of the Verifier are those of the Wrapper.
-/
import PerpUpG0004.LpCollected
import PerpUpG0004.Verifier.Pool

set_option autoImplicit false

namespace PerpUpG0004.LpStart

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier
open PerpUpG0004.LpSteps (tokenProgram)

theorem loop_same {p i n acc v : UInt64} {s t : SvmState} (h : orLoop p i n acc s = .ok v t) : t = s := by
  unfold orLoop at h
  split at h
  · obtain ⟨w, u, l, h⟩ := bind_ok.mp h
    obtain ⟨-, q⟩ := load64_ok.mp l
    rw [q] at h
    exact loop_same h
  · exact (pure_ok.mp h).2
termination_by (n - i).toNat
decreasing_by exact loop_step (by assumption)

/-- A loop that ends in zero has read zero words only. -/
theorem loop_zero {p i n acc v : UInt64} {s t : SvmState} (h : orLoop p i n acc s = .ok v t) (z : v = 0) :
    acc = 0 ∧ ∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < n.toNat → s.readU64 (p + 8 * j) = 0 := by
  unfold orLoop at h
  split at h
  case isTrue lt =>
    obtain ⟨w, u, l, h⟩ := bind_ok.mp h
    obtain ⟨e, q⟩ := load64_ok.mp l
    rw [q] at h
    obtain ⟨both, rest⟩ := loop_zero h z
    rw [e, UInt64.or_eq_zero_iff] at both
    refine ⟨both.1, fun j a b => ?_⟩
    have le : i.toNat < n.toNat := lt
    have big := n.toNat_lt
    have next : (i + 1).toNat = i.toNat + 1 := plus (by simp; omega)
    by_cases same : j = i
    · rw [same]; exact both.2
    · have : j.toNat ≠ i.toNat := fun x => same (UInt64.toNat_inj.mp x)
      exact rest j (by omega) b
  case isFalse le =>
    obtain ⟨e, -⟩ := pure_ok.mp h
    refine ⟨e.symm.trans z, fun j a b => absurd ?_ le⟩
    exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt a b)
termination_by (n - i).toNat
decreasing_by exact loop_step (by assumption)

theorem zero_ok {p n e : UInt64} {u : Unit} {s t : SvmState} (h : requireZero p n e s = .ok u t) :
    t = s ∧ ∀ j : UInt64, j.toNat < n.toNat → s.readU64 (p + 8 * j) = 0 := by
  steps [requireZero] at h
  obtain ⟨v, w, l, z, rfl⟩ := h
  exact ⟨loop_same l, fun j b => (loop_zero l (eq_of_beq z)).2 j (Nat.zero_le _) b⟩

/-- **No locked share, epoch zero, nothing unpaid.** `l` is the place of the pool's data; the three offsets are the Wrapper's
    `lockedShares`, `lockEpoch` and `settledUnpaid`. -/
theorem zeros_ok {l : UInt64} {u : Unit} {s t : SvmState} (h : checkPoolZeros l s = .ok u t) :
    s.readU64 (l + Wrapper.Pool.lockedShares) = 0 ∧ s.readU64 (l + Wrapper.Pool.lockEpoch) = 0 ∧
      s.readU64 (l + Wrapper.Pool.settledUnpaid) = 0 := by
  steps [checkPoolZeros] at h
  obtain ⟨-, _, _, a, _, _, b, c⟩ := h
  obtain ⟨rfl, za⟩ := zero_ok a
  obtain ⟨rfl, zb⟩ := zero_ok b
  obtain ⟨-, zc⟩ := zero_ok c
  have x := za 1 (by decide)
  have y := za 2 (by decide)
  have z := zc 0 (by decide)
  rw [UInt64.add_assoc] at x y z
  exact ⟨x, y, z⟩

/-- The pool record belongs to the program whose id is at `wrapper`, and has the length and the mark of a pool. -/
theorem record_ok {pool wrapper l : UInt64} {s t : SvmState} (h : poolRecord pool wrapper s = .ok l t) :
    l = pool + 88 ∧ readPubkey s (pool + 40) = readPubkey s wrapper ∧ s.readU64 (pool + 80) = poolSize ∧
      s.readU64 (pool + 88) = poolMagic := by
  steps [poolRecord] at h
  obtain ⟨a, b, c, rfl, -⟩ := h
  exact ⟨rfl, of_decide_eq_true a, eq_of_beq b, eq_of_beq c⟩

theorem same_ok {a b e : UInt64} {u : Unit} {s t : SvmState} (h : requireSame a b e s = .ok u t) :
    readPubkey s a = readPubkey s b ∧ t = s := by
  steps [requireSame] at h
  exact ⟨of_decide_eq_true h.1, h.2⟩

/-- The accounts that the pool record names: the release escrow is the account at position 12 of the graduation, the share mint is
    the one of the data, and the others are at the positions 5, 6, 10, 11 and 13. -/
theorem keys_ok {arr l data : UInt64} {u : Unit} {s t : SvmState} (h : checkPoolKeys arr l data s = .ok u t) :
    readPubkey s (l + Wrapper.Pool.releaseEscrow) = readPubkey s (s.readU64 (arr + 8 * 12) + 8) ∧
      readPubkey s (l + Wrapper.Pool.shareMint) = readPubkey s (data + Dat.shareMint) ∧
      readPubkey s (l + Wrapper.Pool.market) = readPubkey s (s.readU64 (arr + 8 * 5) + 8) ∧
      readPubkey s (l + Wrapper.Pool.portfolio) = readPubkey s (s.readU64 (arr + 8 * 6) + 8) ∧
      readPubkey s (l + Wrapper.Pool.feeEscrow) = readPubkey s (s.readU64 (arr + 8 * 13) + 8) ∧
      readPubkey s (l + Wrapper.Pool.depositEscrow) = readPubkey s (s.readU64 (arr + 8 * 10) + 8) ∧
      readPubkey s (l + Wrapper.Pool.shareEscrow) = readPubkey s (s.readU64 (arr + 8 * 11) + 8) := by
  steps [checkPoolKeys, keyAt, acc] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5, _, _, h6, _, _, h7, _, _, h8, _, _, h9, _, _, h10, _, _, h11, _, _, h12,
    _, _, h13, -⟩ := h
  obtain rfl := (same_ok h1).2; obtain rfl := (same_ok h2).2; obtain rfl := (same_ok h3).2; obtain rfl := (same_ok h4).2
  obtain rfl := (same_ok h5).2; obtain rfl := (same_ok h6).2; obtain rfl := (same_ok h7).2; obtain rfl := (same_ok h8).2
  obtain rfl := (same_ok h9).2; obtain rfl := (same_ok h10).2
  obtain rfl := (same_ok h11).2; obtain rfl := (same_ok h12).2
  exact ⟨(same_ok h11).1, (same_ok h3).1, (same_ok h4).1, (same_ok h5).1, (same_ok h10).1, (same_ok h12).1, (same_ok h13).1⟩

theorem key_is {p a b c d : UInt64} {r : Bool} {s t : SvmState} (h : keyIs p a b c d s = .ok r t) :
    r = decide (readPubkey s p = ⟨a, b, c, d⟩) ∧ t = s := by
  steps [keyIs] at h
  refine ⟨h.1.trans ?_, h.2⟩
  rw [Bool.eq_iff_iff]; simp [readPubkey, and_assoc]

/-- The account belongs to the Token program, has the length of a token account and the authority asked for, and is empty. -/
theorem escrow_ok {escrow mint authority errors : UInt64} {u : Unit} {s t : SvmState}
    (h : checkEscrow escrow mint authority errors s = .ok u t) :
    readPubkey s (escrow + 40) = tokenProgram ∧ s.readU64 (escrow + 80) = tokenSize ∧
      readPubkey s (escrow + 88 + Tok.owner) = readPubkey s authority ∧ s.readU64 (escrow + 88 + Tok.amount) = 0 := by
  steps [checkEscrow, requireWord] at h
  obtain ⟨_, _, form, own, size, -, _, _, h1, _, _, h2, amount, -⟩ := h
  obtain rfl := (same_ok h1).2
  obtain ⟨authority', rfl⟩ := same_ok h2
  obtain ⟨r, rfl⟩ := key_is form
  rw [r] at own
  exact ⟨of_decide_eq_true own, eq_of_beq size, authority', eq_of_beq amount⟩

end PerpUpG0004.LpStart
