/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors
-/
import PerpUpGen1.Launch.Launch

open LeanSVM PerpUpGen1.Launch

private def rewardState (bump : UInt8) (firstRewardWord : UInt64) : SvmState :=
  let s := SvmState.empty
  let s := s.writeBytes (AccountView.keyPtr 0x400000000) (List.replicate 32 0x21)
  let s := s.writeBytes 0x400001000 (List.replicate 32 0x42)
  let reward := AccountView.keyPtr 0x400002000
  let s := s.writeU64 reward firstRewardWord
  let s := s.writeU64 (reward + 8) 0x2f83c36d1dd20d0b
  let s := s.writeU64 (reward + 16) 0x248fc5731fc5cd6b
  let s := s.writeU64 (reward + 24) 0x552bfd599e2f9228
  s.writeU8 (0x400003000 + 15) bump

private def requireError (s : SvmState) : IO Unit := do
  match checkReward 0x400002000 0x400000000 0x400003000 0x400001000 s with
  | .err 901 _ => pure ()
  | _ => throw (IO.userError "Expected reward binding error 901")

private def checkNoncanonical (s : SvmState) : IO Unit := do
  let descriptors : Ptr := 0x400004000
  let seed : Ptr := 0x400004040
  let curve := AccountView.keyPtr 0x400000000
  let reward := AccountView.keyPtr 0x400002000
  let bump : UInt8 := 253
  let s := s.writeU32 seed rewardTag
  let s := s.writeU8 (seed + 4) bump
  let s := s.writeU8 (0x400003000 + 15) bump
  let s := s.writeU64 descriptors seed
  let s := s.writeU64 (descriptors + 8) 4
  let s := s.writeU64 (descriptors + 16) curve
  let s := s.writeU64 (descriptors + 24) 32
  let s := s.writeU64 (descriptors + 32) (seed + 4)
  let s := s.writeU64 (descriptors + 40) 1
  match sysCreateProgramAddress descriptors 3 0x400001000 reward s with
  | .ok 0 next => requireError next
  | _ => throw (IO.userError "Fixture bump must derive a valid noncanonical authority")

def main : IO Unit := do
  let rewardWord : UInt64 := 0x1cd86c77d77c7659
  match checkReward 0x400002000 0x400000000 0x400003000 0x400001000
      (rewardState 254 rewardWord) with
  | .ok () _ => pure ()
  | _ => throw (IO.userError "Rejected canonical reward authority and bump")
  requireError (rewardState 253 rewardWord)
  requireError (rewardState 254 (rewardWord + 1))
  checkNoncanonical (rewardState 254 rewardWord)
  IO.println "Launch reward binding: canonical accepted, bump change, key change, and valid noncanonical pair rejected."
