-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# The matcher's account

One account per pool, 232 bytes. Its first bytes are the answer that Core reads (`MatcherAnswerAt`: `MRET`, status 0,
the request's number, price and quantity of the one row); Core asks for at least 144 bytes of room there. The settings
follow and are written only by `Init`; the Adapter's key among the answer's room as well, and what `CheckMark` records.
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
  -- written by `CheckMark` alone: the slot and mark it accepted, 0 and 0 if it did not, and in basis points what a Pyth
  -- price adds to the half-spread, 0 for a pool price
  | checkSlot  : u64    @ 32
  | checkMark  : u64    @ 40
  | checkGap   : u64    @ 48
  -- the Adapter state of the pool's market, written by `Init`
  | adapter    : pubkey @ 56
  -- written by `CheckMark` alone: the price and the slot of the pool's last look, 0 and 0 for a Pyth price
  | lookPrice  : u64    @ 88
  | lookSlot   : u64    @ 96
  -- written by `CheckMark` alone: the follower `M` of the pool price, 0 for a Pyth price
  | follower   : u64    @ 104
  -- written by `CheckMark` alone: the highest and lowest look that it recorded in the 32-slot bucket of `lookSlot` and in
  -- the bucket before that one, 0 for none
  | high       : u64    @ 112
  | low        : u64    @ 120
  | priorHigh  : u64    @ 128
  | priorLow   : u64    @ 136
  | portfolio  : pubkey @ 144
  | marketId   : u64    @ 176
  | depth      : u64    @ 184
  | halfSpread : u64    @ 192
  | skew       : u64    @ 200
  | slope      : u64    @ 208
  | maxOi      : u64    @ 216
  | baseCapacity : u64  @ 224

end PerpUpG0004.Matcher
