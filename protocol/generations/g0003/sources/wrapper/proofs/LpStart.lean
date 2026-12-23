/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The start of a pool's history: what the graduation verifier's check of the pool record says about the three words of the
  locked shares. About `checkPoolValues`, the function that the verifier program calls.
-/
import PerpUpG0003.Verifier.Pool
import PerpUpG0003.Steps

namespace PerpUpG0003.LpStart

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Verifier

/-- The verifier's loop over three words is the OR of the words. -/
theorem three_words {p : UInt64} {s t : SvmState} {v : UInt64} (h : orLoop p 0 3 0 s = .ok v t) :
    v = 0 ||| s.readU64 (p + 8 * 0) ||| s.readU64 (p + 8 * 1) ||| s.readU64 (p + 8 * 2) := by
  rw [orLoop, dite_eq_left (by decide)] at h
  obtain ⟨a, u, l, h⟩ := bind_ok.mp h
  obtain ⟨e, q⟩ := load64_ok.mp l
  rw [q, e, orLoop, dite_eq_left (by decide)] at h
  obtain ⟨b, u', l, h⟩ := bind_ok.mp h
  obtain ⟨e', q'⟩ := load64_ok.mp l
  rw [q', e', orLoop, dite_eq_left (by decide)] at h
  obtain ⟨c, u'', l, h⟩ := bind_ok.mp h
  obtain ⟨e'', q''⟩ := load64_ok.mp l
  rw [q'', e'', orLoop, dite_eq_right (by decide)] at h
  exact (pure_ok.mp h).1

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

theorem data_same {arr i x : UInt64} {s t : SvmState} (h : dataAt arr i s = .ok x t) : t = s := by
  steps [dataAt, acc] at h
  exact h.2

theorem byte_same {p o x : UInt64} {s t : SvmState} (h : byteAt p o s = .ok x t) : t = s := by
  steps [byteAt] at h
  exact h.2

/-- **A pool record that the verifier's check passes has no locked share, is in epoch zero and has nothing unpaid.** `l` is
    the data of the pool account; the offsets are 504, 512 and 608, the wrapper's `lockedShares`, `lockEpoch` and
    `settledUnpaid`. -/
theorem checked_words {arr l data values : UInt64} {s t : SvmState} {u : Unit} (h : checkPoolValues arr l data values s = .ok u t) :
    s.readU64 (l + 504) = 0 ∧ s.readU64 (l + 512) = 0 ∧ s.readU64 (l + 608) = 0 := by
  steps [checkPoolValues, requireWord, requireZero] at h
  obtain ⟨_, _, d1, -, _, _, d5, -, _, _, b1, _, _, b2, -, -, -, -, -, -, _, ⟨_, _, carry, zero, e⟩, _, ⟨_, _, rest, -, e'⟩, unpaid, -⟩ := h
  rw [byte_same b2, byte_same b1, data_same d5, data_same d1] at carry
  have same := loop_same carry
  have word := three_words carry
  rw [same] at e
  rw [e] at rest
  rw [e', loop_same rest] at unpaid
  have z : _ = (0 : UInt64) := eq_of_beq zero
  rw [word] at z
  simp only [UInt64.or_eq_zero_iff] at z
  have e1 : l + Pool.feeCarry + 8 * 1 = l + 504 := by
    rw [UInt64.add_assoc]; rfl
  have e2 : l + Pool.feeCarry + 8 * 2 = l + 512 := by
    rw [UInt64.add_assoc]; rfl
  rw [e1, e2] at z
  exact ⟨z.1.2, z.2, eq_of_beq unpaid⟩

end PerpUpG0003.LpStart
