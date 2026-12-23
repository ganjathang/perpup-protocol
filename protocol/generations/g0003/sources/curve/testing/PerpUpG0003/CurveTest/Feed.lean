/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program in the place of FEED: [evidence W], data [offset u16, value u64]. It writes the value
  and checks nothing else, so a case can give an evidence account any time and slot.
-/
import PerpUpG0003.Curve.Support

open LeanSVM PerpUpG0003.Curve

namespace PerpUpG0003.CurveTest.Feed

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (n == 1 && ix.len == 10) 1098
  let offset := (← loadU16 ix.ptr 0).toUInt64
  SolanaM.require (offset + 8 <= (← AccountView.dataLen a)) 1098
  storeU64 (AccountView.dataPtr a) offset (← loadU64 ix.ptr 2)

end PerpUpG0003.CurveTest.Feed
