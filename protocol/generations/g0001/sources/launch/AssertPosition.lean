/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  SPEC 9.3 and 16. The dispatcher has checked the opcode, instruction
  length and account count. This final instruction reads both accounts.
-/
import LeanSVM
import PerpUpGen1.Launch.Terms

open LeanSVM

namespace PerpUpGen1.Launch

@[noinline] private def checkCoreOwner (account : AccountView) : SolanaM Unit := do
  let owner := AccountView.ownerPtr account
  SolanaM.require ((← loadU64 owner 0) == CORE_PROGRAM_0 &&
    (← loadU64 owner 8) == CORE_PROGRAM_1 &&
    (← loadU64 owner 16) == CORE_PROGRAM_2 &&
    (← loadU64 owner 24) == CORE_PROGRAM_3) 901

-- Zero denotes no match. A real leg starts inside the account data.
@[noinline] private def matchLeg (leg market previous : Ptr) : SolanaM Ptr := do
  if (← loadU8 leg 0) == 0 then return previous
  if !(← pubkeyEq (leg + 16) market) then return previous
  SolanaM.require (previous == 0) 901
  return leg

@[noinline] def handleAssertPosition (arr data : Ptr) : SolanaM Unit := do
  let side ← loadU8 data 1
  let basis ← loadU64 data 2
  SolanaM.require (side <= 2 && ((side == 0) == (basis == 0))) 902
  let portfolio ← loadU64 arr 0
  let market ← loadU64 arr 8
  SolanaM.require ((← rawLoadU8 portfolio) == ABI.nonDupMarker &&
    (← rawLoadU8 market) == ABI.nonDupMarker) 901
  checkCoreOwner portfolio
  let p := AccountView.dataPtr portfolio
  SolanaM.require ((← AccountView.dataLen portfolio) == 976) 901
  SolanaM.require ((← loadU32 p 0) == 0x4f4c4650) 901
  checkCoreOwner market
  let m := AccountView.dataPtr market
  SolanaM.require ((← AccountView.dataLen market) == 464) 901
  SolanaM.require ((← loadU32 m 0) == 0x50544b4d && (← pubkeyEq (m + 16) (p + 24))) 901

  let key := AccountView.keyPtr market
  let first := p + 144
  let leg ← matchLeg first key 0
  let leg ← matchLeg (first + 104) key leg
  let leg ← matchLeg (first + 208) key leg
  let leg ← matchLeg (first + 312) key leg
  let leg ← matchLeg (first + 416) key leg
  let leg ← matchLeg (first + 520) key leg
  let leg ← matchLeg (first + 624) key leg
  let leg ← matchLeg (first + 728) key leg

  if side == 0 then
    if leg == 0 then return ()
  else
    SolanaM.require ((← loadU64 m 208) == (← loadU64 m 224) &&
      (← loadU64 m 216) == (← loadU64 m 232)) 925
    SolanaM.require (leg != 0) 926
  SolanaM.require ((← loadU8 leg 1) == side && (← loadU64 leg 48) == basis) 926

end PerpUpGen1.Launch
