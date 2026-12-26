/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The depositor's instructions, one runner each with its exact account count and data length. The
  opcodes are the released ones; the released line's capacity refresh has none. AssertPortfolio is for
  every trader, not only for a depositor.
-/
import PerpUpG0004.Wrapper.LpRequest
import PerpUpG0004.Wrapper.LpCollect
import PerpUpG0004.Wrapper.LpExecute
import PerpUpG0004.Wrapper.LpSettle
import PerpUpG0004.Wrapper.LpAssert

open LeanSVM

namespace PerpUpG0004.Wrapper

@[inline] def lpShape (input count len : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == len) errMalformed
  SolanaM.require ((← loadU64 input 0) == count) errAccounts

@[noinline] def runRequestDeposit (input : UInt64) : SolanaM Unit := do
  lpShape input 11 29
  let arr ← stackAlloc 88
  collect (← loadU64 input 8) arr 11
  requestDeposit arr (← loadU64 input 16) (← loadU64 input 32)

/-! Without a reserved lot the request stands in its place in the list as well: the certificate needs
    an account at every position that any path reads. -/

/-- The flags are data, so they come before the account count, which depends on them. -/
@[noinline] def runRequestRedeem (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 50) errMalformed
  let flags := (← loadU8 (← loadU64 input 16) 17).toUInt64
  SolanaM.require (flags &&& (0xff ^^^ (flagAcceptZero ||| flagNoLock)) == 0) errMalformed
  let arr ← stackAlloc 88
  let count ← loadU64 input 0
  if flags &&& flagNoLock == 0 then
    SolanaM.require (count == 11) errAccounts
    collect (← loadU64 input 8) arr 11
  else
    SolanaM.require (count == 10) errAccounts
    collect (← loadU64 input 8) arr 10
    storeU64 arr 80 (← acc arr 4)
  requestRedeem arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runCollectRequest (input : UInt64) : SolanaM Unit := do
  lpShape input 10 1
  let arr ← stackAlloc 128
  collectPaired (← loadU64 input 8) arr 10 collectAliases
  collectRequest arr (← loadU64 input 32)

@[noinline] def runCollectLocked (input : UInt64) : SolanaM Unit := do
  lpShape input 8 1
  let arr ← stackAlloc 64
  collect (← loadU64 input 8) arr 8
  collectLocked arr (← loadU64 input 32)

/-- One account more when a lot is reserved; which count is right is known once the request has been
    read. The counts are literals so that the compiler can bound the array. -/
@[noinline] def runExecuteLpRequest (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 1) errMalformed
  let arr ← stackAlloc 168
  let count ← loadU64 input 0
  if count == 21 then collectPaired (← loadU64 input 8) arr 21 executeAliases
  else
    SolanaM.require (count == 20) errAccounts
    collectPaired (← loadU64 input 8) arr 20 executeAliases
    storeU64 arr 160 (← acc arr 14)
  executeLpRequest arr (← loadU64 input 32) count

@[noinline] def runCancelLpRequest (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 1) errMalformed
  let arr ← stackAlloc 128
  let count ← loadU64 input 0
  if count == 12 then collectPaired (← loadU64 input 8) arr 12 cancelAliases
  else
    SolanaM.require (count == 11) errAccounts
    collectPaired (← loadU64 input 8) arr 11 cancelAliases
    storeU64 arr 88 (← acc arr 5)
  cancelLpRequest arr (← loadU64 input 32) count

@[noinline] def runSettleLocked (input : UInt64) : SolanaM Unit := do
  lpShape input 17 9
  let arr ← stackAlloc 136
  collect (← loadU64 input 8) arr 17
  settleLocked arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runRedeemResolved (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 18) errMalformed
  SolanaM.require ((← loadU8 (← loadU64 input 16) 17) <= 1) errMalformed
  SolanaM.require ((← loadU64 input 0) == 16) errAccounts
  let arr ← stackAlloc 128
  collect (← loadU64 input 8) arr 16
  redeemResolved arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runRecoverOrphan (input : UInt64) : SolanaM Unit := do
  lpShape input 13 1
  let arr ← stackAlloc 104
  collect (← loadU64 input 8) arr 13
  recoverOrphan arr (← loadU64 input 32)

@[noinline] def runSettleFees (input : UInt64) : SolanaM Unit := do
  lpShape input 10 1
  let arr ← stackAlloc 80
  collect (← loadU64 input 8) arr 10
  settleFeesAlone arr (← loadU64 input 32)

@[noinline] def runClaimFees (input : UInt64) : SolanaM Unit := do
  lpShape input 5 1
  let arr ← stackAlloc 40
  collect (← loadU64 input 8) arr 5
  claimFees arr (← loadU64 input 32)

@[noinline] def runAssertPortfolio (input : UInt64) : SolanaM Unit := do
  lpShape input 2 51
  let arr ← stackAlloc 16
  collect (← loadU64 input 8) arr 2
  assertPortfolio (← acc arr 0) (← acc arr 1) (← loadU64 input 16)

/-- Every other opcode is no instruction of this program. -/
@[noinline] def runLp (input op : UInt64) : SolanaM Unit := do
  if op == 7 then runRedeemResolved input
  else if op == 9 then runSettleFees input
  else if op == 10 then runClaimFees input
  else if op == 12 then runRequestDeposit input
  else if op == 13 then runSettleLocked input
  else if op == 14 then runCollectLocked input
  else if op == 15 then runRecoverOrphan input
  else if op == 16 then runRequestRedeem input
  else if op == 17 then runAssertPortfolio input
  else if op == 21 then runExecuteLpRequest input
  else if op == 22 then runCancelLpRequest input
  else if op == 23 then runCollectRequest input
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0004.Wrapper
