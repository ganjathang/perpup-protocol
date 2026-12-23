/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Dispatcher of the FEED: one opcode, one exact data length (1000) and one exact account count
  (1001) per instruction (INTERFACE.md section 8.3).
-/
import PerpUpG0003.Feed.Transition
import PerpUpG0003.Feed.Publish

open LeanSVM

namespace PerpUpG0003.Feed

/-- `input` = [account count, first account, data, data length, program]. -/
@[noinline] def accounts (input arr count len alias : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == len) errMalformed
  SolanaM.require ((← loadU64 input 0) == count) errAccounts
  collect (← loadU64 input 8) arr count alias

abbrev noAlias : UInt64 := 0
/-- Two records per publisher that has to sign. -/
abbrev aggregateAccounts : UInt64 := 3 + 2 * THRESHOLD
/-- Accounts 3 and 4 of `Aggregate`, both the system program. -/
abbrev aliasNoReferences : UInt64 := 4 * 256 + 3

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) errMalformed
  let input ← stackAlloc 40
  let arr ← stackAlloc 64 -- at most seven entries; the alias index is bounded by a mask of 7
  storeU64 input 0 n
  storeU64 input 8 a0
  storeU64 input 16 ix.ptr
  storeU64 input 24 ix.len
  storeU64 input 32 program
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    accounts input arr 4 9 noAlias
    observe arr ix.ptr program
  else if op == 1 then
    accounts input arr aggregateAccounts 1 aliasNoReferences
    aggregate arr program
  else if op == 3 then
    accounts input arr 3 41 noAlias
    initMintRef arr ix.ptr program
  else if op == 4 then
    accounts input arr 4 10 noAlias
    initPrice arr ix.ptr program
  else if op == 5 then
    accounts input arr 2 1 noAlias
    publish arr program
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0003.Feed
