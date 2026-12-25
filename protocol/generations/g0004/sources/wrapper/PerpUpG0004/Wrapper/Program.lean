/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Dispatcher of the Wrapper: one opcode, one exact account count and one exact data length per
  instruction. The released Register asks a release's Wrapper for its identity, so that opcode is
  here beside the two steps of a graduation. LpDispatch.lean has the depositor's instructions.
-/
import PerpUpG0004.Wrapper.Reserve
import PerpUpG0004.Wrapper.Graduate
import PerpUpG0004.Wrapper.LpDispatch

open LeanSVM

namespace PerpUpG0004.Wrapper

/-- Data length before account count. Input words handed to every runner: [account count, first
    account, data, data length, program]. -/
@[inline] def shape (input count len : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 input 24) == len) errMalformed
  SolanaM.require ((← loadU64 input 0) == count) errAccounts

/-- Opcode 1: succeeds only for the commitment compiled into this program. -/
@[noinline] def runIdentity (input : UInt64) : SolanaM Unit := do
  shape input 0 33
  let given := (← loadU64 input 16) + 1
  SolanaM.require (← keyIs given COMMITMENT_0 COMMITMENT_1 COMMITMENT_2 COMMITMENT_3) errIdentity

@[noinline] def runGraduate (input : UInt64) : SolanaM Unit := do
  shape input 30 45
  let arr ← stackAlloc 240
  collect (← loadU64 input 8) arr 30
  graduate arr (← loadU64 input 16) (← loadU64 input 32)

@[noinline] def runReserveMarket (input : UInt64) : SolanaM Unit := do
  shape input 10 25
  let arr ← stackAlloc 80
  collect (← loadU64 input 8) arr 10
  reserveMarket arr (← loadU64 input 16) (← loadU64 input 32)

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
  else if op == 24 then runReserveMarket input
  else runLp input op.toUInt64

end PerpUpG0004.Wrapper
