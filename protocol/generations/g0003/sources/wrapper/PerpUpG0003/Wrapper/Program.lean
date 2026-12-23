/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Dispatcher of the Wrapper: one opcode, one exact account count and one exact data length per
  instruction (INTERFACE.md section 11.1). One runner per instruction keeps every account list at a
  literal length, so further instructions add a runner and leave the others as they are.
-/
import PerpUpG0003.Wrapper.Graduate
import PerpUpG0003.Wrapper.LpRequest
import PerpUpG0003.Wrapper.LpCollect
import PerpUpG0003.Wrapper.LpExecute
import PerpUpG0003.Wrapper.LpSettle
import PerpUpG0003.Wrapper.LpCapacity
import PerpUpG0003.Wrapper.LpAssert

open LeanSVM

namespace PerpUpG0003.Wrapper

/-- Data length before account count (11.10). Input words handed to every runner: [account count,
    first account, data, data length, program]. -/
@[inline] def shape (input count len : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == len) errMalformed
  SolanaM.require ((← loadU64 input 0) == count) errAccounts

/-- Opcode 1: succeeds only for the commitment compiled into this program (11.1). -/
@[noinline] def runIdentity (input : UInt64) : SolanaM Unit := do
  shape input 0 33
  let given := (← loadU64 input 16) + 1
  SolanaM.require (← keyIs given COMMITMENT_0 COMMITMENT_1 COMMITMENT_2 COMMITMENT_3) errIdentity

@[noinline] def runGraduate (input : UInt64) : SolanaM Unit := do
  shape input 30 37
  let arr ← stackAlloc 240
  collect (← loadU64 input 8) arr 30
  graduate arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runRequestDeposit (input : UInt64) : SolanaM Unit := do
  shape input 11 29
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
  shape input 10 1
  let arr ← stackAlloc 128
  collectPaired (← loadU64 input 8) arr 10 collectAliases
  collectRequest arr (← loadU64 input 32)

@[noinline] def runCollectLocked (input : UInt64) : SolanaM Unit := do
  shape input 8 1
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
  shape input 17 9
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
  shape input 13 1
  let arr ← stackAlloc 104
  collect (← loadU64 input 8) arr 13
  recoverOrphan arr (← loadU64 input 32)

@[noinline] def runSettleFees (input : UInt64) : SolanaM Unit := do
  shape input 10 1
  let arr ← stackAlloc 80
  collect (← loadU64 input 8) arr 10
  settleFeesAlone arr (← loadU64 input 32)

@[noinline] def runClaimFees (input : UInt64) : SolanaM Unit := do
  shape input 5 1
  let arr ← stackAlloc 40
  collect (← loadU64 input 8) arr 5
  claimFees arr (← loadU64 input 32)

@[noinline] def runRefreshCapacity (input : UInt64) : SolanaM Unit := do
  shape input 11 9
  let arr ← stackAlloc 88
  collect (← loadU64 input 8) arr 11
  refreshCapacity arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runAssertPortfolio (input : UInt64) : SolanaM Unit := do
  shape input 2 51
  let arr ← stackAlloc 16
  collect (← loadU64 input 8) arr 2
  assertPortfolio (← acc arr 0) (← acc arr 1) (← loadU64 input 16)

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) errMalformed
  let input ← stackAlloc 40
  storeU64 input 0 n
  storeU64 input 8 a0
  storeU64 input 16 ix.ptr
  storeU64 input 24 ix.len
  storeU64 input 32 program
  let op ← loadU8 ix.ptr 0
  if op == 1 then runIdentity input
  else if op == 6 then runGraduate input
  else if op == 7 then runRedeemResolved input
  else if op == 9 then runSettleFees input
  else if op == 10 then runClaimFees input
  else if op == 12 then runRequestDeposit input
  else if op == 13 then runSettleLocked input
  else if op == 14 then runCollectLocked input
  else if op == 15 then runRecoverOrphan input
  else if op == 16 then runRequestRedeem input
  else if op == 17 then runAssertPortfolio input
  else if op == 19 then runRefreshCapacity input
  else if op == 21 then runExecuteLpRequest input
  else if op == 22 then runCancelLpRequest input
  else if op == 23 then runCollectRequest input
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0003.Wrapper
