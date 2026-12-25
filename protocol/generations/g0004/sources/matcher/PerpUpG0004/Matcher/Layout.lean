-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# The matcher's account

One account per pool, 232 bytes. Its first bytes are the answer that Core reads (`MatcherAnswerAt`: `MRET`, status 0,
the request's number, price and quantity of the one row); Core asks for at least 144 bytes of room there. The settings
follow and are written only by `Init`.
-/
set_option autoImplicit false

namespace PerpUpG0004.Matcher

open LeanSVM LeanSVM.Verify Percolator

def contextSize : UInt64 := 232

svm_struct Context marker "MRET" error Percolator.PErr.invalidMagic where
  | status     : u32    @ 4
  | seq        : u64    @ 8
  | price      : u64    @ 16
  | qty        : u64    @ 24
  | portfolio  : pubkey @ 144
  | marketId   : u64    @ 176
  | depth      : u64    @ 184
  | halfSpread : u64    @ 192
  | skew       : u64    @ 200
  | slope      : u64    @ 208
  | maxOi      : u64    @ 216
  | baseCapacity : u64  @ 224

end PerpUpG0004.Matcher
