/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Dispatcher of the Verifier: one exact account count and data length per operation. The program
  never writes, signs or calls.
-/
import PerpUpG0004.Verifier.Graduation
import PerpUpG0004.Verifier.Operating

open LeanSVM

namespace PerpUpG0004.Verifier

/-- Input words handed to every runner: [account count, first account, data, data length, program]. -/
@[inline] def shape (input count len : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 0) == count && (← loadU64 input 24) == len) errMalformed

@[noinline] def runGraduation (input : UInt64) : SolanaM Unit := do
  shape input 14 Dat.size
  let arr ← stackAlloc 112
  collect (← loadU64 input 8) arr 14
  assertGraduation arr (← loadU64 input 16) (← loadU64 input 32)

/-- The component count is judged before the account list, whose length depends on it. -/
@[noinline] def runRelease (input : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == 12) errMalformed
  let data ← loadU64 input 16
  SolanaM.require ((← loadU8 data 11) == COMPONENTS) errComponentCount
  shape input 8 12
  let arr ← stackAlloc 64
  collect (← loadU64 input 8) arr 8
  assertRelease arr data

@[noinline] def runOperating (input : UInt64) : SolanaM Unit := do
  shape input 8 1
  let arr ← stackAlloc 64
  collect (← loadU64 input 8) arr 8
  assertOperating arr (← loadU64 input 32)

@[noinline] def runResolved (input : UInt64) : SolanaM Unit := do
  shape input 3 1
  let arr ← stackAlloc 24
  collect (← loadU64 input 8) arr 3
  assertResolved arr (← loadU64 input 32)

@[noinline] def runEmptied (input : UInt64) : SolanaM Unit := do
  shape input 4 1
  let arr ← stackAlloc 32
  collect (← loadU64 input 8) arr 4
  assertEmptied arr (← loadU64 input 32)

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
  if op == 0 then runGraduation input
  else if op == 1 then runRelease input
  else if op == 2 then runOperating input
  else if op == 3 then runResolved input
  else if op == 4 then runEmptied input
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0004.Verifier
