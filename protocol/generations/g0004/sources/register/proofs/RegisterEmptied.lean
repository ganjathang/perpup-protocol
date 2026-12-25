/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A successful run of `markEmptied` has asked the Verifier about the accounts the market record names, and the flag is
  written only after that call succeeded.
-/
import PerpUpG0004.RegisterHandlers

namespace PerpUpG0004.RegisterEmptied

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Register

/-- The run is its checks, then `assertEmptied`, then the flag. -/
theorem mark_after_assertion {arr program : UInt64} {u : Unit} {s t : SvmState}
    (h : markEmptied arr program s = .ok u t) :
    ∃ record v w x, assertEmptied arr v = .ok () w ∧ storeU8 record Mkt.emptied 1 w = .ok () x := by
  unfold markEmptied at h
  iterate 6 obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨m, _, _, h⟩ := bind_ok.mp h
  iterate 11 obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, w, asked, h⟩ := bind_ok.mp h
  obtain ⟨_, x, written, _⟩ := bind_ok.mp h
  exact ⟨m, _, w, x, asked, written⟩

end PerpUpG0004.RegisterEmptied
