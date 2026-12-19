/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Local entrypoint for compiling and testing the pre-graduation handlers in isolation.
-/
import PerpUpGen1.Launch.Accounts
import PerpUpGen1.Launch.Pre

open LeanSVM
namespace PerpUpGen1.Launch.PreHarness

def process (input : Ptr) : SolanaM Unit := do
  let (count, a0, ix, program) ← Input.parseIxOnly input
  SolanaM.require (ix.len > 0) Err.invalidInstructionData
  let opcode ← loadU8 ix.ptr 0
  let arr ← stackAlloc 104
  if opcode == 0 && count == 11 && ix.len == 34 then
    collect11 a0 arr
    handleOpen arr ix.ptr program
  else if opcode == 8 && count == 13 && ix.len == 34 then
    collect13 a0 arr
    handleRelaunch arr ix.ptr program
  else if opcode == 1 && count == 9 && ix.len == 17 then
    collect9 a0 arr
    handleBuy arr ix.ptr program
  else if opcode == 3 && count == 9 && ix.len == 18 then
    collect9 a0 arr
    handleSell arr ix.ptr program
  else if opcode == 5 && count == 1 && ix.len == 1 then
    collect1 a0 arr
    handleReopen arr ix.ptr program
  else if opcode == 10 && count == 5 && ix.len == 1 then
    collect5 a0 arr
    handleSweep arr ix.ptr program
  else if opcode == 11 && count == 7 && ix.len == 2 then
    collect7 a0 arr
    handleResetEmptyCurve arr ix.ptr program
  else
    SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (process input) s

end PerpUpGen1.Launch.PreHarness
