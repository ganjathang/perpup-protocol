/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a successful search for a program address has found and written.
-/
import PerpUpG0004.LpSteps

set_option autoImplicit false

namespace PerpUpG0004.AddressSearch

open LeanSVM LeanSVM.CPI LeanSVM.Verify

theorem key_bytes (s : SvmState) (p : UInt64) : s.readBytes p 32 = pubkeyToBytes (readPubkey s p) :=
  (SvmState.readBytes_eq_memReadBytes ..).trans (memReadBytes_32_eq_pubkeyToBytes s p)

/-- A search that reports success has found the canonical address of the decoded seeds, and written it. -/
theorem search_found {v n g a b : UInt64} {s t : SvmState} (h : sysTryFindProgramAddress v n g a b s = .ok 0 t) :
    ∃ seeds address bump, decodeSignerSeedGroup s.mem v n.toNat = some seeds ∧
      tryFindPda seeds (s.readBytes g 32) = some (address, bump) ∧
      t = (s.writeU8 b bump).writeBytes a address := by
  unfold sysTryFindProgramAddress at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i seeds decoded
  split at h
  · simp only [SvmStep.ok.injEq] at h; exact absurd h.1 (by decide)
  unfold tryFindPdaDecoded at h
  dsimp only at h
  cases f : tryFindPda seeds (s.readBytes g 32) with
  | none => rw [f] at h; simp only [applyPdaResult, SvmStep.ok.injEq] at h; exact absurd h.1 (by decide)
  | some r =>
    rw [f] at h
    obtain ⟨d, y⟩ := r
    unfold applyPdaResult at h
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq, true_and] at h
    exact ⟨seeds, d, y, decoded, f, h.symm⟩

end PerpUpG0004.AddressSearch
