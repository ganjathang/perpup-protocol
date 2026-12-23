/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program that succeeds and does nothing. In the place of Curve or Core it shows that the
  Wrapper checks what a call left behind.
-/
import LeanSVM

open LeanSVM

namespace PerpUpG0003.WrapperTest.Idle

def entrypoint (_ : Ptr) : SolanaM Unit := return ()

end PerpUpG0003.WrapperTest.Idle
