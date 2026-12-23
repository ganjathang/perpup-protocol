/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program in the Wrapper's place. It answers `Identity` for the commitments that
  testing/generate.mjs computes for the test bundle with 0 to 4 components, and refuses every other
  commitment with 1400.
-/
import PerpUpG0003.Register.Support
import PerpUpG0003.RegisterTest.Commitments

open LeanSVM PerpUpG0003.Register

namespace PerpUpG0003.RegisterTest.Wrapper

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, _, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (n == 0 && ix.len == 33) 1401
  SolanaM.require ((← loadU8 ix.ptr 0) == 1) 1401
  let known ← accepted (ix.ptr + 1)
  SolanaM.require (known == 1) 1400

end PerpUpG0003.RegisterTest.Wrapper
