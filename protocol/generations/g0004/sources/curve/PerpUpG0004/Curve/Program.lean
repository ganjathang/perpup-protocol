/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Dispatcher of the Curve: one opcode, one exact account count and one exact data length per
  instruction; only the release tail of FinalizeHandoverV1 is variable (INTERFACE.md section 7).
-/
import PerpUpG0004.Curve.Finalize

open LeanSVM

namespace PerpUpG0004.Curve

/-- Input words handed to every runner: [account count, first account, data, data length, program]. -/
@[inline] def shape (input count len : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 0) == count && (← loadU64 input 24) == len) errMalformed

/-- The permitted alias (section 0), as `position * 256 + earlier position`. -/
abbrev noAlias : UInt64 := 0
abbrev aliasNoLastMarket : UInt64 := 12 * 256 + 7

/-- One runner per instruction keeps the account list of each path at one literal length. -/
@[inline] def withAccounts (input arr count len alias : UInt64) : SolanaM Unit := do
  shape input count len
  collect (← loadU64 input 8) arr count alias

@[noinline] def runTrade (input arr : UInt64) (op : UInt8) : SolanaM Unit := do
  let data ← loadU64 input 16
  let program ← loadU64 input 32
  if op == 0 then
    withAccounts input arr 13 104 aliasNoLastMarket
    openCurve arr data program
  else if op == 2 then
    withAccounts input arr 10 35 noAlias
    buy arr data program
  else if op == 3 then
    withAccounts input arr 9 18 noAlias
    sell arr data program
  else
    withAccounts input arr 1 1 noAlias
    reopen arr program

@[noinline] def runReset (input arr : UInt64) (op : UInt8) : SolanaM Unit := do
  let program ← loadU64 input 32
  if op == 12 then
    withAccounts input arr 7 1 noAlias
    sweep arr program
  else
    withAccounts input arr 6 1 noAlias
    recoveryReset arr program

@[noinline] def runHandover (input arr : UInt64) : SolanaM Unit := do
  withAccounts input arr 15 10 noAlias
  handover arr (← loadU64 input 16) (← loadU64 input 32)

/-- The tail starts where the prefix ended, at account 16. -/
@[noinline] def runFinalize (input : UInt64) : SolanaM Unit := do
  let data ← loadU64 input 16
  let len ← loadU64 input 24
  let count ← loadU64 input 0
  SolanaM.require (len >= 18) errMalformed
  SolanaM.require (len == 18 + (← loadU8 data 17).toUInt64) errMalformed
  SolanaM.require (count >= 17 && count <= finalizeAccountsMax) errMalformed
  SolanaM.require (count >= 19) errTail
  let arr ← stackAlloc finalizeList
  collect (← loadU64 input 8) arr 17 noAlias
  collectTail (← acc arr 16) arr 17 count
  finalize arr data (← loadU64 input 32) count

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) errMalformed
  let input ← stackAlloc 40
  let arr ← stackAlloc 128
  storeU64 input 0 n
  storeU64 input 8 a0
  storeU64 input 16 ix.ptr
  storeU64 input 24 ix.len
  storeU64 input 32 program
  let op ← loadU8 ix.ptr 0
  if op == 0 || op == 2 || op == 3 || op == 5 then runTrade input arr op
  else if op == 12 || op == 13 then runReset input arr op
  else if op == 30 then runHandover input arr
  else if op == 31 then runFinalize input
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0004.Curve
