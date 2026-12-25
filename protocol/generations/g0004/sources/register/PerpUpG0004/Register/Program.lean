/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Dispatcher of the Register: one opcode, one exact account count and one exact data length per
  instruction (INTERFACE.md of the released line, section 6).
-/
import PerpUpG0004.Register.Market

open LeanSVM

namespace PerpUpG0004.Register

/-- Input words handed to every runner: [account count, first account, data, data length, program]. -/
@[inline] def shape (input count len : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 0) == count && (← loadU64 input 24) == len) errMalformed

/-- Permitted aliases (section 0), as `position * 256 + earlier position`. -/
abbrev noAlias : UInt64 := 0
abbrev aliasOperatorPays : UInt64 := 256
abbrev aliasNoLastMarket : UInt64 := 5 * 256 + 4

@[noinline] def runInitialize (input arr : UInt64) : SolanaM Unit := do
  shape input 3 65
  collect (← loadU64 input 8) arr 3 noAlias
  initializeConfig arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runTwoAccounts (input arr len : UInt64) : SolanaM Unit := do
  shape input 2 len
  collect (← loadU64 input 8) arr 2 noAlias

@[noinline] def runThreeAccounts (input arr : UInt64) : SolanaM Unit := do
  shape input 3 1
  collect (← loadU64 input 8) arr 3 noAlias

/-- One path per component count from the account list to the end of the proposal: where paths with
    different lists meet, the compiler no longer knows the entries that only one of them has. -/
@[inline] def proposeWith (input arr accounts components : UInt64) : SolanaM Unit := do
  collect (← loadU64 input 8) arr accounts aliasOperatorPays
  proposeRelease arr (← loadU64 input 16) (← loadU64 input 32) components

/-- The data length comes first because the account count depends on `componentCount`. -/
@[noinline] def runProposeRelease (input arr : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == Prop5.length) errMalformed
  let count := (← loadU8 (← loadU64 input 16) Prop5.count).toUInt64
  SolanaM.require ((← loadU64 input 0) == 15 + 2 * count) errMalformed
  SolanaM.require (count <= MAX_COMPONENTS) errComponentCount
  if count == 0 then proposeWith input arr 15 0
  else if count == 1 then proposeWith input arr 17 1
  else if count == 2 then proposeWith input arr 19 2
  else if count == 3 then proposeWith input arr 21 3
  else proposeWith input arr 23 4

@[noinline] def runMarket (input arr : UInt64) (op : UInt8) : SolanaM Unit := do
  let a0 ← loadU64 input 8
  let data ← loadU64 input 16
  let program ← loadU64 input 32
  if op == 8 then
    shape input 6 44
    collect a0 arr 6 aliasNoLastMarket
    reserveCurve arr data program
  else if op == 9 then
    shape input 7 220
    collect a0 arr 7 noAlias
    commitGraduation arr data program
  else if op == 10 then
    shape input 6 1
    collect a0 arr 6 noAlias
    markResolved arr program
  else
    shape input 13 1
    collect a0 arr 13 noAlias
    recommendMarket arr program

@[noinline] def runEmptied (input arr : UInt64) : SolanaM Unit := do
  shape input 7 1
  collect (← loadU64 input 8) arr 7 noAlias
  markEmptied arr (← loadU64 input 32)

@[noinline] def runGovernance (input arr : UInt64) (op : UInt8) : SolanaM Unit := do
  let data ← loadU64 input 16
  let program ← loadU64 input 32
  if op == 1 then
    runTwoAccounts input arr 25
    setParams arr data program
  else if op == 2 then
    runTwoAccounts input arr 41
    proposeOperator arr data program
  else if op == 3 then
    runThreeAccounts input arr
    acceptOperator arr program
  else if op == 4 then
    runTwoAccounts input arr 1
    cancelOperator arr program
  else if op == 6 then
    runThreeAccounts input arr
    activateRelease arr program
  else if op == 7 then
    runThreeAccounts input arr
    cancelRelease arr program
  else
    runThreeAccounts input arr
    clearRecommendation arr program

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) errMalformed
  let input ← stackAlloc 40
  let arr ← stackAlloc 184
  storeU64 input 0 n
  storeU64 input 8 a0
  storeU64 input 16 ix.ptr
  storeU64 input 24 ix.len
  storeU64 input 32 program
  let op ← loadU8 ix.ptr 0
  if op == 0 then runInitialize input arr
  else if op == 5 then runProposeRelease input arr
  else if op >= 8 && op <= 11 then runMarket input arr op
  else if op <= 12 then runGovernance input arr op
  else if op == 13 then runEmptied input arr
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0004.Register
