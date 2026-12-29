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
  lpShape input 11 37
  let arr ← stackAlloc 88
  collect (← loadU64 input 8) arr 11
  requestDeposit arr (← loadU64 input 16) (← loadU64 input 32)

/-- The flags are data, so an unknown one is refused before the accounts are read. -/
@[noinline] def runRequestRedeem (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 38) errMalformed
  let flags := (← loadU8 (← loadU64 input 16) 17).toUInt64
  SolanaM.require (flags &&& (0xff ^^^ (flagAcceptZero ||| flagTakeFree)) == 0) errMalformed
  SolanaM.require ((← loadU64 input 0) == 10) errAccounts
  let arr ← stackAlloc 80
  collect (← loadU64 input 8) arr 10
  requestRedeem arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runCollectRequest (input : UInt64) : SolanaM Unit := do
  lpShape input 10 1
  let arr ← stackAlloc 128
  collectPaired (← loadU64 input 8) arr 10 collectAliases
  collectRequest arr (← loadU64 input 32)

@[noinline] def runExecuteLpRequest (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 1) errMalformed
  SolanaM.require ((← loadU64 input 0) == 19) errAccounts
  let arr ← stackAlloc 152
  collectPaired (← loadU64 input 8) arr 19 executeAliases
  executeLpRequest arr (← loadU64 input 32)

@[noinline] def runCancelLpRequest (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 1) errMalformed
  SolanaM.require ((← loadU64 input 0) == 10) errAccounts
  -- `collectPaired` wants room for sixteen words.
  let arr ← stackAlloc 128
  collectPaired (← loadU64 input 8) arr 10 cancelAliases
  cancelLpRequest arr (← loadU64 input 32)

@[noinline] def runRedeemResolved (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 18) errMalformed
  SolanaM.require ((← loadU8 (← loadU64 input 16) 17) <= 1) errMalformed
  SolanaM.require ((← loadU64 input 0) == 15) errAccounts
  let arr ← stackAlloc 120
  collect (← loadU64 input 8) arr 15
  redeemResolved arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runRecoverOrphan (input : UInt64) : SolanaM Unit := do
  lpShape input 12 1
  let arr ← stackAlloc 96
  collect (← loadU64 input 8) arr 12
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

@[noinline] def runRefreshIfStale (input : UInt64) : SolanaM Unit := do
  lpShape input 5 1
  let arr ← stackAlloc 40
  collect (← loadU64 input 8) arr 5
  refreshIfStale arr

/-- Every other opcode is no instruction of this program. 13 and 14 were those of locked shares and are
    not reused. -/
@[noinline] def runLp (input op : UInt64) : SolanaM Unit := do
  if op == 7 then runRedeemResolved input
  else if op == 9 then runSettleFees input
  else if op == 10 then runClaimFees input
  else if op == 12 then runRequestDeposit input
  else if op == 15 then runRecoverOrphan input
  else if op == 16 then runRequestRedeem input
  else if op == 17 then runAssertPortfolio input
  else if op == 21 then runExecuteLpRequest input
  else if op == 22 then runCancelLpRequest input
  else if op == 23 then runCollectRequest input
  else if op == 25 then runRefreshIfStale input
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0004.Wrapper
