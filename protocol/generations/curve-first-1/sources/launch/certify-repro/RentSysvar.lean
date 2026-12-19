-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
/-
  Minimal reproduction: lean-svm 3a065765 strict lowering certification (`--certify`) refuses a program that
  calls `LeanSVM.sysGetRent` (LeanSVM/Runtime.lean, `sol_get_rent_sysvar`) with
    "[lean-svm] Strict lowering certification failed ...: replayed lowering certificate rejected".
  The same program with `sysGetClock` in place of `sysGetRent` (and a 40-byte buffer) certifies. The Launch
  therefore reads the Rent sysvar account instead (Launch.lean `rentExempt`). Run: `check.sh` in this directory.
-/
import LeanSVM

open LeanSVM

namespace PerpUpScaffold.RentSysvar

def rentEntrypoint (input : Ptr) : SolanaM Unit := do
  let _ := input
  let buf ← stackAlloc 24
  let rc ← sysGetRent buf
  SolanaM.require (rc == 0) rc

def clockEntrypoint (input : Ptr) : SolanaM Unit := do
  let _ := input
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc

end PerpUpScaffold.RentSysvar
