/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 1 Launch. Account cursor and CPI construction follow the curve-first-1 Launch.
-/
import LeanSVM
import PerpUpGen1.Launch.Accounts
import PerpUpGen1.Launch.AssertPosition
import PerpUpGen1.Launch.Graduate
import PerpUpGen1.Launch.Terms
import PerpUpGen1.Launch.PoolMath
import PerpUpGen1.Launch.Pre

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpGen1.Launch

abbrev badState : UInt64 := 900
abbrev badAccount : UInt64 := 901
abbrev badAmount : UInt64 := 902
abbrev slippage : UInt64 := 903
abbrev badAccounting : UInt64 := 904
abbrev badEvidence : UInt64 := 905
abbrev staleEvidence : UInt64 := 906
abbrev dust : UInt64 := 911
abbrev residualPending : UInt64 := 912
abbrev staleLeg : UInt64 := 922
abbrev spotMismatch : UInt64 := 927
abbrev notSettleable : UInt64 := 929
abbrev lotUsed : UInt64 := 930

abbrev curveMagic : UInt64 := 0x3345565255435550
abbrev lotMagic : UInt64 := 0x313030544f4c5550
abbrev epochEndMagic : UInt64 := 0x3130444e454c5550
abbrev curveTag : UInt32 := 0x76727563
abbrev rewardTag : UInt32 := 0x64727772
abbrev lotTag : UInt32 := 0x5f746f6c
abbrev epochEndTag : UInt32 := 0x646e656c

@[noinline] private def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  return (← loadU64 p 0) == w0 && (← loadU64 p 8) == w1 &&
    (← loadU64 p 16) == w2 && (← loadU64 p 24) == w3

@[inline] private def quoteKey (p : Ptr) : SolanaM Bool :=
  keyIs p QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3

@[inline] private def dexKey (p : Ptr) : SolanaM Bool :=
  keyIs p DEX_0 DEX_1 DEX_2 DEX_3

@[inline] private def tokenKey (p : Ptr) : SolanaM Bool :=
  keyIs p TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

@[inline] private def coreKey (p : Ptr) : SolanaM Bool :=
  keyIs p CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3

@[inline] private def systemKey (p : Ptr) : SolanaM Bool := keyIs p 0 0 0 0

@[noinline] private def requireTokenProgram (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.keyPtr a)) badAccount
  SolanaM.require (← AccountView.isExecutable a) badAccount

@[noinline] private def requireCoreProgram (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← coreKey (AccountView.keyPtr a)) badAccount
  SolanaM.require (← AccountView.isExecutable a) badAccount

@[inline] private def sameKey (account : AccountView) (key : Ptr) : SolanaM Unit :=
  do SolanaM.require (← pubkeyEq (AccountView.keyPtr account) key) badAccount

@[noinline] private def plainQuote (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.ownerPtr a)) badAccount
  SolanaM.require ((← AccountView.dataLen a) == 165) badAccount
  let d := AccountView.dataPtr a
  SolanaM.require (← quoteKey d) badAccount
  SolanaM.require ((← loadU8 d 108) == 1) badAccount
  SolanaM.require ((← loadU32 d 72) == 0) badAccount
  SolanaM.require ((← loadU32 d 129) == 0) badAccount

@[noinline] private def burnSource (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.ownerPtr a)) badAccount
  SolanaM.require ((← AccountView.dataLen a) == 165) badAccount
  let owner := AccountView.dataPtr a + 32
  SolanaM.require (!(← systemKey owner)) badAccount
  SolanaM.require (!(← keyIs owner INCINERATOR_0 INCINERATOR_1 INCINERATOR_2 INCINERATOR_3)) badAccount

@[noinline] private def curveData (a : AccountView) (program : Ptr) (writable : Bool) : SolanaM Ptr := do
  let d := AccountView.dataPtr a
  SolanaM.require ((!writable || (← AccountView.isWritable a)) &&
    (← pubkeyEq (AccountView.ownerPtr a) program) && (← AccountView.dataLen a) == 408) badAccount
  SolanaM.require ((← loadU64 d 0) == curveMagic) badAccount
  return d

@[inline] private def legBase (portfolio : Ptr) : Ptr := portfolio + 144

@[noinline] private def corePortfolio (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← coreKey (AccountView.ownerPtr a)) &&
    (← AccountView.dataLen a) == 976) badAccount
  SolanaM.require ((← loadU32 (AccountView.dataPtr a) 0) == 0x4f4c4650) badAccount

@[inline] private def liveMarket (a : AccountView) : SolanaM Bool := do
  if !(← coreKey (AccountView.ownerPtr a)) || (← AccountView.lamports a) == 0 ||
    (← AccountView.dataLen a) != 464 then return false
  return (← loadU32 (AccountView.dataPtr a) 0) == 0x50544b4d

/-- The active and side bytes of a leg header are independently nonzero for a position. -/
@[inline] private def positionedBit (header : UInt64) : UInt64 :=
  (((header &&& 0xff) + 0xff) >>> 8) &&& (((header >>> 8) + 0xff) >>> 8)

@[inline] private def isPosition (p : Ptr) : SolanaM Bool := do
  let header ← loadU16 p 0
  return positionedBit header.toUInt64 != 0

@[noinline] private def hasPosition (p : Ptr) : SolanaM UInt64 := do
  let a := legBase p
  let h0 ← loadU16 a 0
  let h1 ← loadU16 a 104
  let h2 ← loadU16 a 208
  let h3 ← loadU16 a 312
  let h4 ← loadU16 a 416
  let h5 ← loadU16 a 520
  let h6 ← loadU16 a 624
  let h7 ← loadU16 a 728
  return positionedBit h0.toUInt64 ||| positionedBit h1.toUInt64 ||| positionedBit h2.toUInt64 ||| positionedBit h3.toUInt64 |||
    positionedBit h4.toUInt64 ||| positionedBit h5.toUInt64 ||| positionedBit h6.toUInt64 ||| positionedBit h7.toUInt64

/-- Collapse a nonzero word to 1 without a branch in the outlined scanner. -/
@[inline] private def nonzeroBit (x : UInt64) : UInt64 := (x ||| ((0 : UInt64) - x)) >>> 63

@[inline] private def hasMarketId (p : Ptr) (id : UInt64) : SolanaM UInt64 := do
  let active ← loadU8 p 0
  let marketId ← loadU64 p 8
  return nonzeroBit active.toUInt64 &&& (1 ^^^ nonzeroBit (marketId ^^^ id))

@[noinline] private def hasMarketLeg (p : Ptr) (id : UInt64) : SolanaM UInt64 := do
  let a := legBase p
  let l0 ← hasMarketId a id
  let l1 ← hasMarketId (a + 104) id
  let l2 ← hasMarketId (a + 208) id
  let l3 ← hasMarketId (a + 312) id
  let l4 ← hasMarketId (a + 416) id
  let l5 ← hasMarketId (a + 520) id
  let l6 ← hasMarketId (a + 624) id
  let l7 ← hasMarketId (a + 728) id
  return l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5 ||| l6 ||| l7

@[inline] private def legResidual (p : Ptr) : SolanaM UInt64 := do
  if (← loadU8 p 0) == 0 then return 0
  loadU64 p 64

@[noinline] private def pendingProfit (p : Ptr) : SolanaM UInt64 := do
  let a := legBase p
  let b ← checkedAdd64 (← legResidual a) (← legResidual (a + 104))
  let b ← checkedAdd64 b (← legResidual (a + 208))
  let b ← checkedAdd64 b (← legResidual (a + 312))
  let b ← checkedAdd64 b (← legResidual (a + 416))
  let b ← checkedAdd64 b (← legResidual (a + 520))
  let b ← checkedAdd64 b (← legResidual (a + 624))
  checkedAdd64 b (← legResidual (a + 728))

/-- Stack layout shared by every address derivation and PDA signer. The seed descriptors
    begin at offset 16, and their count determines which descriptor receives the bump. -/
@[inline] private def seedStart (s : Ptr) (tag : UInt32) (key : Ptr) : SolanaM Unit := do
  storeU32 s 0 tag
  storeU64 s 16 s
  storeU64 s 24 4
  storeU64 s 32 key
  storeU64 s 40 32

@[inline] private def seedSlot (s : Ptr) (i : UInt64) (key : Ptr) (size : UInt64) : SolanaM Unit := do
  storeU64 s (16 + 16 * i) key
  storeU64 s (24 + 16 * i) size

@[inline] private def signer (s : Ptr) (n : UInt64) : SolanaM Ptr := do
  seedSlot s n (s + 4) 1
  storeU64 s 112 (s + 16)
  storeU64 s 120 (n + 1)
  return s + 112

@[inline] private def curveSigner (s c : Ptr) : SolanaM Ptr := do
  seedStart s curveTag (c + 16)
  storeU8 s 4 (← loadU8 c 9)
  seedSlot s 2 (c + 12) 2
  signer s 3

/-- The freeze-time reward bump must still be canonical and bind the supplied key. -/
@[noinline] def checkReward (reward curve : AccountView) (c program : Ptr) : SolanaM Unit := do
  let s ← stackAlloc 96
  storeU32 s 0 rewardTag
  storeU64 s 8 s
  storeU64 s 16 4
  storeU64 s 24 (AccountView.keyPtr curve)
  storeU64 s 32 32
  let rc ← sysTryFindProgramAddress (s + 8) 2 program (s + 40) (s + 72)
  SolanaM.require (rc == 0) badAccount
  SolanaM.require ((← loadU8 s 72) == (← loadU8 c 15)) badAccount
  SolanaM.require (← pubkeyEq (AccountView.keyPtr reward) (s + 40)) badAccount

@[inline] private def lotSeeds (s : Ptr) (curve holder : AccountView) (epoch : UInt64) (lot : UInt32) : SolanaM Unit := do
  seedStart s lotTag (AccountView.keyPtr curve)
  storeU64 s 168 epoch
  storeU32 s 176 lot
  seedSlot s 2 (AccountView.keyPtr holder) 32
  seedSlot s 3 (s + 168) 8
  seedSlot s 4 (s + 176) 4

@[inline] private def endSeeds (s : Ptr) (curve : AccountView) (epoch : UInt64) : SolanaM Unit := do
  seedStart s epochEndTag (AccountView.keyPtr curve)
  storeU64 s 168 epoch
  seedSlot s 2 (s + 168) 8

@[inline] private def findAddress (s : Ptr) (n : UInt64) (a : AccountView) (program : Ptr) : SolanaM UInt8 := do
  let rc ← sysTryFindProgramAddress (s + 16) n program (s + 128) (s + 160)
  SolanaM.require (rc == 0) badAccount
  sameKey a (s + 128)
  loadU8 s 160

@[noinline] private def rentMinimum (size : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← sysGetRent buf
  SolanaM.require (rc == 0) rc
  let factor ← loadU64 buf 8
  SolanaM.require (factor == 0x3ff0000000000000 || factor == 0x4000000000000000) badAccount
  let bytes := size + 128
  mulDiv64 (← loadU64 buf 0) (if factor == 0x4000000000000000 then bytes * 2 else bytes) 1

@[noinline] private def allocatePda (system target : AccountView) (size : UInt64) (seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 128
  writeMeta (buf + 40) target 1 1
  writeAccountInfo (buf + 56) target
  storeU32 buf 112 8
  storeU64 buf 116 size
  writeInstruction buf (AccountView.keyPtr system) (buf + 40) 1 (buf + 112) 12
  let rc ← sysInvokeSignedC buf (buf + 56) 1 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def assignPda (system target : AccountView) (owner seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 152
  writeMeta (buf + 40) target 1 1
  writeAccountInfo (buf + 56) target
  storeU32 buf 112 1
  pubkeyCopy (buf + 116) owner
  writeInstruction buf (AccountView.keyPtr system) (buf + 40) 1 (buf + 112) 36
  let rc ← sysInvokeSignedC buf (buf + 56) 1 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def createPda (payer target system : AccountView) (owner : Ptr) (size : UInt64)
    (seeds : Ptr) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen target) == 0 && (← systemKey (AccountView.ownerPtr target))) badState
  SolanaM.require (← AccountView.isWritable target) badAccount
  let need ← rentMinimum size
  let held ← AccountView.lamports target
  if held < need then systemTransfer system payer target (need - held)
  allocatePda system target size seeds
  assignPda system target owner seeds

@[noinline] private def transferCurve (token source quote dest authority : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 472
  writeMeta (buf + 40) source 1 0
  writeAccountInfo (buf + 104) source
  writeMeta (buf + 56) quote 0 0
  writeAccountInfo (buf + 160) quote
  writeMeta (buf + 72) dest 1 0
  writeAccountInfo (buf + 216) dest
  writeMeta (buf + 88) authority 0 1
  writeAccountInfo (buf + 272) authority
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 QUOTE_DECIMALS
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 4 data 10
  let seeds ← curveSigner (buf + 344) c
  let rc ← sysInvokeSignedC buf (buf + 104) 4 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def mintCurve (token mint dest authority : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 400
  writeMeta (buf + 40) mint 1 0
  writeAccountInfo (buf + 88) mint
  writeMeta (buf + 56) dest 1 0
  writeAccountInfo (buf + 144) dest
  writeMeta (buf + 72) authority 0 1
  writeAccountInfo (buf + 200) authority
  let data := buf + 256
  storeU8 data 0 7
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 3 data 9
  let seeds ← curveSigner (buf + 272) c
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def depositCurve (core dex portfolio authority source quote vault token : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 688
  writeMeta (buf + 40) dex 1 0
  writeAccountInfo (buf + 152) dex
  writeMeta (buf + 56) portfolio 1 0
  writeAccountInfo (buf + 208) portfolio
  writeMeta (buf + 72) authority 0 1
  writeAccountInfo (buf + 264) authority
  writeMeta (buf + 88) source 1 0
  writeAccountInfo (buf + 320) source
  writeMeta (buf + 104) quote 0 0
  writeAccountInfo (buf + 376) quote
  writeMeta (buf + 120) vault 1 0
  writeAccountInfo (buf + 432) vault
  writeMeta (buf + 136) token 0 0
  writeAccountInfo (buf + 488) token
  let data := buf + 544
  storeU8 data 0 6
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr core) (buf + 40) 7 data 9
  let seeds ← curveSigner (buf + 560) c
  let rc ← sysInvokeSignedC buf (buf + 152) 7 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def depositSigner (core dex portfolio authority source quote vault token : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 560
  writeMeta (buf + 40) dex 1 0
  writeAccountInfo (buf + 152) dex
  writeMeta (buf + 56) portfolio 1 0
  writeAccountInfo (buf + 208) portfolio
  writeMeta (buf + 72) authority 0 1
  writeAccountInfo (buf + 264) authority
  writeMeta (buf + 88) source 1 0
  writeAccountInfo (buf + 320) source
  writeMeta (buf + 104) quote 0 0
  writeAccountInfo (buf + 376) quote
  writeMeta (buf + 120) vault 1 0
  writeAccountInfo (buf + 432) vault
  writeMeta (buf + 136) token 0 0
  writeAccountInfo (buf + 488) token
  let data := buf + 544
  storeU8 data 0 6
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr core) (buf + 40) 7 data 9
  let rc ← sysInvokeSignedC buf (buf + 152) 7 0 0
  SolanaM.require (rc == 0) rc

@[noinline] private def withdrawFlat (core dex portfolio authority dest quote vault token : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 688
  writeMeta (buf + 40) dex 1 0
  writeAccountInfo (buf + 152) dex
  writeMeta (buf + 56) portfolio 1 0
  writeAccountInfo (buf + 208) portfolio
  writeMeta (buf + 72) authority 0 1
  writeAccountInfo (buf + 264) authority
  writeMeta (buf + 88) dest 1 0
  writeAccountInfo (buf + 320) dest
  writeMeta (buf + 104) quote 0 0
  writeAccountInfo (buf + 376) quote
  writeMeta (buf + 120) vault 1 0
  writeAccountInfo (buf + 432) vault
  writeMeta (buf + 136) token 0 0
  writeAccountInfo (buf + 488) token
  let data := buf + 544
  storeU8 data 0 7
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr core) (buf + 40) 7 data 9
  let seeds ← curveSigner (buf + 560) c
  let rc ← sysInvokeSignedC buf (buf + 152) 7 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def withdrawPosition (core dex portfolio authority dest quote vault token market : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 760
  writeMeta (buf + 40) dex 1 0
  writeAccountInfo (buf + 168) dex
  writeMeta (buf + 56) portfolio 1 0
  writeAccountInfo (buf + 224) portfolio
  writeMeta (buf + 72) authority 0 1
  writeAccountInfo (buf + 280) authority
  writeMeta (buf + 88) dest 1 0
  writeAccountInfo (buf + 336) dest
  writeMeta (buf + 104) quote 0 0
  writeAccountInfo (buf + 392) quote
  writeMeta (buf + 120) vault 1 0
  writeAccountInfo (buf + 448) vault
  writeMeta (buf + 136) token 0 0
  writeAccountInfo (buf + 504) token
  writeMeta (buf + 152) market 0 0
  writeAccountInfo (buf + 560) market
  let data := buf + 616
  storeU8 data 0 7
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr core) (buf + 40) 8 data 9
  let seeds ← curveSigner (buf + 632) c
  let rc ← sysInvokeSignedC buf (buf + 168) 8 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def claimReward (core dex market reward quote vault dest token : AccountView) (curve : AccountView) (bump : UInt8) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 688
  writeMeta (buf + 40) dex 1 0
  writeAccountInfo (buf + 152) dex
  writeMeta (buf + 56) market 1 0
  writeAccountInfo (buf + 208) market
  writeMeta (buf + 72) reward 0 1
  writeAccountInfo (buf + 264) reward
  writeMeta (buf + 88) quote 0 0
  writeAccountInfo (buf + 320) quote
  writeMeta (buf + 104) vault 1 0
  writeAccountInfo (buf + 376) vault
  writeMeta (buf + 120) dest 1 0
  writeAccountInfo (buf + 432) dest
  writeMeta (buf + 136) token 0 0
  writeAccountInfo (buf + 488) token
  let data := buf + 544
  storeU8 data 0 21
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr core) (buf + 40) 7 data 9
  let s := buf + 560
  seedStart s rewardTag (AccountView.keyPtr curve)
  storeU8 s 4 bump
  let seeds ← signer s 2
  let rc ← sysInvokeSignedC buf (buf + 152) 7 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def claimResolved (core dex market portfolio : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 272
  writeMeta (buf + 40) dex 1 0
  writeAccountInfo (buf + 88) dex
  writeMeta (buf + 56) market 1 0
  writeAccountInfo (buf + 144) market
  writeMeta (buf + 72) portfolio 1 0
  writeAccountInfo (buf + 200) portfolio
  let data := buf + 256
  storeU8 data 0 17
  writeInstruction buf (AccountView.keyPtr core) (buf + 40) 3 data 1
  let rc ← sysInvokeSignedC buf (buf + 88) 3 0 0
  SolanaM.require (rc == 0) rc

/-- Shared pool account block, starting at index 1 in signer instructions or index 0
    in RecoverOrphan. SettleFees has the same fee accounts, without mint or feed. -/
@[inline] private def acc (arr : Ptr) (i : UInt64) : SolanaM AccountView :=
  loadU64 arr (8 * i)

@[noinline] private def checkFeeAccounts (arr : Ptr) (curve market portfolio : AccountView)
    (c program : Ptr) : SolanaM Unit := do
  let reward ← acc arr 0
  let fee ← acc arr 1
  let dex ← acc arr 2
  let quote ← acc arr 4
  let token ← acc arr 5
  let core ← acc arr 6
  sameKey market (c + 192)
  sameKey portfolio (c + 224)
  sameKey fee (c + 112)
  checkReward reward curve c program
  SolanaM.require (← dexKey (AccountView.keyPtr dex)) badAccount
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) badAccount
  requireCoreProgram core
  requireTokenProgram token
  corePortfolio portfolio
  SolanaM.require (← pubkeyEq (AccountView.dataPtr portfolio + 56) (AccountView.keyPtr curve)) badAccount

@[noinline] private def poolBindings (arr program : Ptr) : SolanaM Ptr := do
  let curve ← acc arr 0
  let c ← curveData curve program true
  SolanaM.require ((← loadU8 c 8) == 2) badState
  sameKey (← acc arr 1) (c + 48)
  let market ← acc arr 2
  let portfolio ← acc arr 3
  sameKey market (c + 192)
  sameKey portfolio (c + 224)
  sameKey (← acc arr 4) (c + 320)
  checkFeeAccounts (arr + 40) curve market portfolio c program
  return c

@[inline] private def balance (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) 64

@[inline] private def supply (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) 36

@[inline] private def capital (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) 88

@[noinline] private def settleFees (arr : Ptr) (curve market portfolio : AccountView) (c : Ptr) : SolanaM UInt64 := do
  let reward ← acc arr 0
  let fee ← acc arr 1
  let dex ← acc arr 2
  let vault ← acc arr 3
  let quote ← acc arr 4
  let token ← acc arr 5
  let core ← acc arr 6
  let m := AccountView.dataPtr market
  let carry ← loadU64 c 384
  let before ← balance fee
  let f ← capital portfolio
  let mut accrued : UInt64 := 0
  let mut lpPart : UInt64 := 0
  let mut nextCarry := carry
  let live ← liveMarket market
  if live then
    accrued ← loadU64 m 304
    if accrued > 0 then
      claimReward core dex market reward quote vault fee token curve (← loadU8 c 15) accrued
      if (← loadU8 m 4) != 2 then
        let parts := feeSplit accrued carry
        lpPart := parts.1
        nextCarry := parts.2
  if lpPart > 0 then depositCurve core dex portfolio curve fee quote vault token c lpPart
  let expectFee ← checkedSub64 (← checkedAdd64 before accrued) lpPart
  SolanaM.require ((← balance fee) == expectFee) badAccounting
  let expectCapital ← checkedAdd64 f lpPart
  SolanaM.require ((← capital portfolio) == expectCapital) badAccounting
  if accrued > 0 then SolanaM.require ((← loadU64 m 304) == 0) badAccounting
  return nextCarry

@[inline] private def readClock (clock : Ptr) : SolanaM Unit := do
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc

@[inline] private def freshTime (now timestamp age : UInt64) : Bool :=
  now < 0x8000000000000000 && timestamp < 0x8000000000000000 &&
    (if timestamp > now then timestamp - now <= MAX_CLOCK_SKEW_SECONDS else now - timestamp <= age)

@[noinline] private def checkFeed (feed : AccountView) (c : Ptr) : SolanaM UInt64 := do
  let d := AccountView.dataPtr feed
  SolanaM.require ((← keyIs (AccountView.ownerPtr feed) FEED_PROGRAM_0 FEED_PROGRAM_1 FEED_PROGRAM_2 FEED_PROGRAM_3) &&
    (← AccountView.dataLen feed) == 240) badEvidence
  SolanaM.require ((← loadU64 d 0) == 0xcdf47e9d6323f122 &&
    (← loadU8 d 40) == 1 && (← loadU32 d 89) == 0xfffffffa &&
    (← pubkeyEq (d + 41) (c + 16))) badEvidence
  let price ← loadU64 d 73
  SolanaM.require (price > 0 && price <= MAX_PRICE) badEvidence
  SolanaM.require ((← loadU64 d 81) <= (← mulDiv64 price MAX_CONF_BPS BPS)) badEvidence
  return price

@[noinline] private def margin (effective dust rawBasis m bps : UInt64) : SolanaM UInt64 := do
  let k ← if effective == 0 then pure 0
    else do
      let notion ← mulDiv64Ceil effective (← loadU64 m 80) POS_SCALE
      checkedAdd64 (← mulDiv64Ceil notion bps BPS) dust
  if rawBasis == 0 then return k
  return max (← loadU64 m 296) k

@[noinline] private def priceLeg (leg c m slot : Ptr) : SolanaM Unit := do
  unless ← isPosition leg do return
  SolanaM.require ((← pubkeyEq (leg + 16) (c + 192)) && (← loadU64 leg 88) == slot &&
    (← loadU8 leg 2) == 0) staleLeg
  let side ← loadU8 leg 1
  SolanaM.require (side == 1 || side == 2) staleLeg
  let offset := if side == 1 then 0 else 8
  SolanaM.require ((← loadU64 leg 56) == (← loadU64 m (256 + offset)) &&
    ((← loadU64 m 88) != slot || (← loadU8 leg 3) == 1)) staleLeg
  let mm ← loadU64 leg 72
  SolanaM.require ((← loadU64 leg 96) >= mm) staleLeg
  let rawBasis ← loadU64 leg 48
  let oi ← loadU64 m (208 + offset)
  let raw ← loadU64 m (224 + offset)
  let eff ← if raw == 0 then pure 0 else if oi >= raw then pure rawBasis
    else mulDiv64Ceil rawBasis oi raw
  let dust := if raw == 0 || oi >= raw || eff == 0 then 0 else (eff - 1) / 2000000 + 1
  SolanaM.require (mm == (← margin eff dust rawBasis m (← loadU64 m 136))) staleLeg
  SolanaM.require ((← loadU64 leg 80) == (← margin eff dust rawBasis m (← loadU64 m 128))) staleLeg

@[noinline] private def positionedNav (arr c p m : Ptr) (deposit : Bool) : SolanaM Unit := do
  let clock ← stackAlloc 40
  readClock clock
  let slot ← loadU64 clock 0
  let a := legBase p
  priceLeg a c m slot
  priceLeg (a + 104) c m slot
  priceLeg (a + 208) c m slot
  priceLeg (a + 312) c m slot
  priceLeg (a + 416) c m slot
  priceLeg (a + 520) c m slot
  priceLeg (a + 624) c m slot
  priceLeg (a + 728) c m slot
  if (← loadU8 m 4) == 0 then
    let feed ← acc arr 4
    let d := AccountView.dataPtr feed
    let price ← checkFeed feed c
    let now ← loadU64 clock 32
    SolanaM.require (freshTime now (← loadU64 d 93) ADAPTER_MAX_FEED_AGE_SECONDS &&
      (← loadU64 d 125) <= slot) staleEvidence
    SolanaM.require ((← loadU64 m 80) == price) spotMismatch
  if deposit then SolanaM.require ((← loadU64 m 88) == slot) spotMismatch

@[noinline] private def resolvePool (arr c : Ptr) (market portfolio : AccountView) : SolanaM Unit := do
  let live ← liveMarket market
  if !live then return ()
  let status ← loadU8 (AccountView.dataPtr market) 4
  if status != 2 then return ()
  let id ← loadU64 c 352
  let matched ← hasMarketLeg (AccountView.dataPtr portfolio) id
  if matched != 0 then
    let core ← acc arr 11
    let dex ← acc arr 7
    claimResolved core dex market portfolio

@[noinline] private def poolNav (arr c : Ptr) (deposit : Bool) : SolanaM Unit := do
  let market ← acc arr 2
  let portfolio ← acc arr 3
  let m := AccountView.dataPtr market
  let p := AccountView.dataPtr portfolio
  resolvePool arr c market portfolio
  let positioned ← hasPosition p
  if positioned == 0 then return ()
  SolanaM.require (← liveMarket market) badAccount
  SolanaM.require ((← dexKey (m + 16)) && (← loadU8 m 4) <= 2) badAccount
  positionedNav arr c p m deposit

/-- Pool values are read after the fee and NAV operations, in specification order. -/
@[noinline] private def readPool (arr c v : Ptr) : SolanaM Unit := do
  let a ← supply (← acc arr 1)
  let l ← loadU64 c 392
  let total ← checkedAdd64 a l
  let p := AccountView.dataPtr (← acc arr 3)
  let f ← loadU64 p 88
  let e ← checkedAdd64 f (← loadU64 p 16)
  let i ← loadU64 p 104
  let residual ← pendingProfit p
  storeU64 v 0 a
  storeU64 v 8 l
  storeU64 v 16 total
  storeU64 v 24 f
  storeU64 v 32 e
  storeU64 v 40 i
  storeU64 v 48 residual
  storeU64 v 56 (availableQuote f e i)

@[noinline] private def withdrawPool (arr c : Ptr) (dest : AccountView) (amount : UInt64) (positioned : Bool) : SolanaM Unit := do
  let core ← acc arr 11
  let dex ← acc arr 7
  let portfolio ← acc arr 3
  let curve ← acc arr 0
  let quote ← acc arr 9
  let vault ← acc arr 8
  let token ← acc arr 10
  if positioned then withdrawPosition core dex portfolio curve dest quote vault token (← acc arr 2) c amount
  else withdrawFlat core dex portfolio curve dest quote vault token c amount

@[inline] private def settlePoolFees (arr c : Ptr) : SolanaM UInt64 := do
  settleFees (arr + 40) (← acc arr 0) (← acc arr 2) (← acc arr 3) c

@[noinline] private def prepareLot (arr c program : Ptr) (lot : UInt32) (lock : UInt64) : SolanaM UInt8 := do
  let s ← stackAlloc 184
  let holder ← acc arr 0
  let curve ← acc arr 1
  let lockLot ← acc arr 14
  let epoch ← loadU64 c 400
  SolanaM.require (epoch != 0xffffffffffffffff) badState
  lotSeeds s curve holder epoch lot
  let bump ← findAddress s 5 lockLot program
  SolanaM.require ((← AccountView.dataLen lockLot) == 0) lotUsed
  let _ ← checkedAdd64 (← loadU64 c 392) lock
  storeU8 s 4 bump
  createPda holder lockLot (← acc arr 16) program 104 (← signer s 5)
  return bump

@[noinline] private def recordLot (arr c : Ptr) (lot : UInt32) (lock : UInt64) (bump : UInt8) : SolanaM Unit := do
  let d := AccountView.dataPtr (← acc arr 14)
  let start ← loadU64 c 392
  storeU64 d 0 lotMagic
  storeU64 d 8 0
  storeU8 d 8 bump
  storeU32 d 12 lot
  storeU64 d 16 (← loadU64 c 400)
  pubkeyCopy (d + 24) (AccountView.keyPtr (← acc arr 1))
  pubkeyCopy (d + 56) (AccountView.keyPtr (← acc arr 0))
  storeU64 d 88 start
  storeU64 d 96 lock
  storeU64 c 392 (start + lock)

@[noinline] private def handleRedeem (arr data program : Ptr) : SolanaM Unit := do
  let values ← stackAlloc 64
  let holder ← acc arr 0
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable holder) Err.missingRequiredSignature
  let pool := arr + 8
  let c ← poolBindings pool program
  let holderQuote ← acc arr 15
  plainQuote holderQuote
  SolanaM.require (← systemKey (AccountView.keyPtr (← acc arr 16))) badAccount
  let holderShares ← acc arr 13
  burnSource holderShares
  let flags ← loadU8 data 17
  SolanaM.require (flags <= 3) badAmount
  let carry ← settlePoolFees pool c
  poolNav pool c false
  let positioned ← hasPosition (AccountView.dataPtr (← acc pool 3))
  readPool pool c values
  let ordinary ← loadU64 values 0
  let total ← loadU64 values 16
  let f ← loadU64 values 24
  let equity ← loadU64 values 32
  let q ← loadU64 values 56
  let shares ← loadU64 data 1
  SolanaM.require (shares > 0 && shares <= ordinary) badAmount
  let paidShares ← redeemShares shares ordinary total equity q
  let lock := shares - paidShares
  let pay ← mulDiv64 paidShares equity total
  SolanaM.require (pay > 0 || flags &&& FLAG_ACCEPT_ZERO != 0) dust
  let forfeit ← mulDiv64 paidShares (← loadU64 values 48) total
  SolanaM.require (forfeit == 0 || flags &&& FLAG_FORFEIT_RESIDUAL != 0) residualPending
  SolanaM.require (pay >= (← loadU64 data 9)) slippage
  let lot ← loadU32 data 18
  let bump ← if lock > 0 then prepareLot arr c program lot lock else pure 0
  let before ← balance holderQuote
  let mint ← acc pool 1
  tokenBurn (← acc pool 10) holderShares mint holder shares
  if pay > 0 then withdrawPool pool c holderQuote pay (positioned != 0)
  SolanaM.require ((← supply mint) == ordinary - shares) badAccounting
  let nextCapital ← checkedSub64 f pay
  SolanaM.require ((← capital (← acc pool 3)) == nextCapital) badAccounting
  let nextBalance ← checkedAdd64 before pay
  SolanaM.require ((← balance holderQuote) == nextBalance) badAccounting
  storeU64 c 384 carry
  unless lock == 0 do recordLot arr c lot lock bump

@[noinline] private def checkEpochEnd (curve epochEnd : AccountView) (program : Ptr) (epoch : UInt64) : SolanaM UInt8 := do
  let s ← stackAlloc 184
  endSeeds s curve epoch
  let bump ← findAddress s 3 epochEnd program
  SolanaM.require ((← AccountView.dataLen epochEnd) == 0) badAccount
  return bump

@[noinline] private def createEpochEnd (arr program : Ptr) (epoch locked pay : UInt64) (bump : UInt8) : SolanaM Unit := do
  let s ← stackAlloc 184
  endSeeds s (← acc arr 1) epoch
  storeU8 s 4 bump
  let _ ← signer s 3
  let epochEnd ← acc arr 14
  createPda (← acc arr 0) epochEnd (← acc arr 15) program 32 (s + 112)
  let d := AccountView.dataPtr epochEnd
  storeU64 d 0 epochEndMagic
  storeU64 d 8 epoch
  storeU64 d 16 locked
  storeU64 d 24 pay

@[noinline] private def handleSettleLocked (arr program : Ptr) : SolanaM Unit := do
  let values ← stackAlloc 64
  let payer ← acc arr 0
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.missingRequiredSignature
  let pool := arr + 8
  let c ← poolBindings pool program
  let release ← acc arr 13
  let epochEnd ← acc arr 14
  let system ← acc arr 15
  sameKey release (c + 288)
  SolanaM.require (← systemKey (AccountView.keyPtr system)) badAccount
  let epoch ← loadU64 c 400
  let bump ← checkEpochEnd (← acc pool 0) epochEnd program epoch
  let carry ← settlePoolFees pool c
  poolNav pool c false
  let positioned ← hasPosition (AccountView.dataPtr (← acc pool 3))
  readPool pool c values
  let l ← loadU64 values 8
  let f ← loadU64 values 24
  let e ← loadU64 values 32
  SolanaM.require (l > 0 && (← loadU64 values 40) == 0 && f == e) notSettleable
  SolanaM.require ((← loadU64 values 48) == 0) residualPending
  let pay ← mulDiv64 l e (← loadU64 values 16)
  let before ← balance release
  if pay > 0 then withdrawPool pool c release pay (positioned != 0)
  let nextCapital ← checkedSub64 f pay
  SolanaM.require ((← capital (← acc pool 3)) == nextCapital) badAccounting
  let nextBalance ← checkedAdd64 before pay
  SolanaM.require ((← balance release) == nextBalance) badAccounting
  createEpochEnd arr program epoch l pay bump
  storeU64 c 384 carry
  storeU64 c 392 0
  storeU64 c 400 (← checkedAdd64 epoch 1)

@[noinline] private def handleCollectLocked (arr program : Ptr) : SolanaM Unit := do
  let s ← stackAlloc 184
  let holder ← acc arr 0
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program false
  let lot ← acc arr 2
  let d := AccountView.dataPtr lot
  SolanaM.require ((← AccountView.isWritable lot) &&
    (← pubkeyEq (AccountView.ownerPtr lot) program) && (← AccountView.dataLen lot) == 104) badAccount
  SolanaM.require ((← loadU64 d 0) == lotMagic &&
    (← pubkeyEq (d + 24) (AccountView.keyPtr curve)) &&
    (← pubkeyEq (d + 56) (AccountView.keyPtr holder))) badAccount
  let epoch ← loadU64 d 16
  lotSeeds s curve holder epoch (← loadU32 d 12)
  let _ ← findAddress s 5 lot program
  let release ← acc arr 4
  sameKey release (c + 288)
  let quote ← acc arr 6
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) badAccount
  let token ← acc arr 7
  requireTokenProgram token
  SolanaM.require ((← loadU8 d 9) == 0) lotUsed
  let epochEnd ← acc arr 3
  endSeeds s curve epoch
  let _ ← findAddress s 3 epochEnd program
  let e := AccountView.dataPtr epochEnd
  SolanaM.require ((← pubkeyEq (AccountView.ownerPtr epochEnd) program) &&
    (← AccountView.dataLen epochEnd) == 32) notSettleable
  SolanaM.require ((← loadU64 e 0) == epochEndMagic && (← loadU64 e 8) == epoch) notSettleable
  let due ← lotPayment (← loadU64 d 88) (← loadU64 d 96) (← loadU64 e 16) (← loadU64 e 24)
  let before ← balance release
  if due > 0 then transferCurve token release quote (← acc arr 5) curve c due
  let next ← checkedSub64 before due
  SolanaM.require ((← balance release) == next) badAccounting
  storeU8 d 9 1

@[noinline] private def handleSettleFees (arr program : Ptr) : SolanaM Unit := do
  let curve ← acc arr 0
  let c ← curveData curve program true
  SolanaM.require ((← loadU8 c 8) == 2) badState
  let market ← acc arr 1
  let portfolio ← acc arr 2
  checkFeeAccounts (arr + 24) curve market portfolio c program
  let carry ← settleFees (arr + 24) curve market portfolio c
  storeU64 c 384 carry

@[noinline] private def handleDeposit (arr data program : Ptr) : SolanaM Unit := do
  let values ← stackAlloc 64
  let depositor ← acc arr 0
  SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
  let pool := arr + 8
  let c ← poolBindings pool program
  let market ← acc pool 2
  SolanaM.require (← liveMarket market) badState
  SolanaM.require ((← loadU8 (AccountView.dataPtr market) 4) == 0) badState
  let carry ← settlePoolFees pool c
  poolNav pool c true
  readPool pool c values
  let ordinary ← loadU64 values 0
  let total ← loadU64 values 16
  let f ← loadU64 values 24
  let e ← loadU64 values 32
  SolanaM.require ((← loadU64 values 48) == 0) residualPending
  SolanaM.require (e > 0 && total > 0) 928
  let amount ← loadU64 data 1
  SolanaM.require (amount > 0) badAmount
  let minted ← mulDiv64 amount total e
  SolanaM.require (minted > 0 && minted >= (← loadU64 data 9)) slippage
  let _ ← checkedAdd64 total minted
  let cost ← mulDiv64Ceil minted e total
  let portfolio ← acc pool 3
  let token ← acc pool 10
  let mint ← acc pool 1
  depositSigner (← acc pool 11) (← acc pool 7) portfolio depositor (← acc arr 13)
    (← acc pool 9) (← acc pool 8) token cost
  mintCurve token mint (← acc arr 14) (← acc pool 0) c minted
  let nextCapital ← checkedAdd64 f cost
  SolanaM.require ((← capital portfolio) == nextCapital) badAccounting
  let nextSupply ← checkedAdd64 ordinary minted
  SolanaM.require ((← supply mint) == nextSupply) badAccounting
  storeU64 c 384 carry

@[noinline] private def treasuryAccount (a : AccountView) : SolanaM Unit := do
  plainQuote a
  SolanaM.require (← keyIs (AccountView.dataPtr a + 32)
    TREASURY_OWNER_0 TREASURY_OWNER_1 TREASURY_OWNER_2 TREASURY_OWNER_3) badAccount

@[noinline] private def handleRecoverOrphan (arr program : Ptr) : SolanaM Unit := do
  let values ← stackAlloc 64
  let c ← poolBindings arr program
  let treasury ← acc arr 12
  treasuryAccount treasury
  let carry ← settlePoolFees arr c
  poolNav arr c false
  let positioned ← hasPosition (AccountView.dataPtr (← acc arr 3))
  readPool arr c values
  SolanaM.require ((← loadU64 values 16) == 0) 919
  let pay ← loadU64 values 56
  SolanaM.require (pay > 0) dust
  let before ← balance treasury
  withdrawPool arr c treasury pay (positioned != 0)
  let nextCapital ← checkedSub64 (← loadU64 values 24) pay
  SolanaM.require ((← capital (← acc arr 3)) == nextCapital) badAccounting
  let nextBalance ← checkedAdd64 before pay
  SolanaM.require ((← balance treasury) == nextBalance) badAccounting
  storeU64 c 384 carry

@[noinline] private def runRedeem (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 17 && len == 22) Err.invalidInstructionData
  let arr ← stackAlloc 136
  collect17 a0 arr
  handleRedeem arr data program

@[noinline] private def runSettleFees (n a0 _data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 10 && len == 1) Err.invalidInstructionData
  let arr ← stackAlloc 80
  collect10 a0 arr
  handleSettleFees arr program

@[noinline] private def runDeposit (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 15 && len == 17) Err.invalidInstructionData
  let arr ← stackAlloc 120
  collect15 a0 arr
  handleDeposit arr data program

@[noinline] private def runSettleLocked (n a0 _data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 16 && len == 1) Err.invalidInstructionData
  let arr ← stackAlloc 128
  collect16 a0 arr
  handleSettleLocked arr program

@[noinline] private def runCollectLocked (n a0 _data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 8 && len == 1) Err.invalidInstructionData
  let arr ← stackAlloc 64
  collect8 a0 arr
  handleCollectLocked arr program

@[noinline] private def runRecoverOrphan (n a0 _data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 13 && len == 1) Err.invalidInstructionData
  let arr ← stackAlloc 104
  collect13 a0 arr
  handleRecoverOrphan arr program

@[noinline] private def runAssertPosition (n a0 data len : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 2 && len == 10) Err.invalidInstructionData
  let arr ← stackAlloc 16
  collect2 a0 arr
  handleAssertPosition arr data

@[noinline] private def runOpen (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 11 && len == 34) Err.invalidInstructionData
  let arr ← stackAlloc 88
  collect11 a0 arr
  handleOpen arr data program

@[noinline] private def runBuy (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 9 && len == 17) Err.invalidInstructionData
  let arr ← stackAlloc 72
  collect9 a0 arr
  handleBuy arr data program

@[noinline] private def runSell (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 9 && len == 18) Err.invalidInstructionData
  let arr ← stackAlloc 72
  collect9 a0 arr
  handleSell arr data program

@[noinline] private def runReopen (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 1 && len == 1) Err.invalidInstructionData
  let arr ← stackAlloc 8
  collect1 a0 arr
  handleReopen arr data program

@[noinline] private def runRelaunch (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 13 && len == 34) Err.invalidInstructionData
  let arr ← stackAlloc 104
  collect13 a0 arr
  handleRelaunch arr data program

@[noinline] private def runSweep (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 5 && len == 1) Err.invalidInstructionData
  let arr ← stackAlloc 40
  collect5 a0 arr
  handleSweep arr data program

@[noinline] private def runResetEmptyCurve (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 7 && len == 2) Err.invalidInstructionData
  let arr ← stackAlloc 56
  collect7 a0 arr
  handleResetEmptyCurve arr data program

@[noinline] private def runGraduate (n a0 data len program : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 20 && len == 1) Err.invalidInstructionData
  let arr ← stackAlloc 160
  collect20 a0 arr
  handleGraduate arr data program

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then runOpen n a0 ix.ptr ix.len program
  else if op == 1 then runBuy n a0 ix.ptr ix.len program
  else if op == 3 then runSell n a0 ix.ptr ix.len program
  else if op == 5 then runReopen n a0 ix.ptr ix.len program
  else if op == 6 then runGraduate n a0 ix.ptr ix.len program
  else if op == 8 then runRelaunch n a0 ix.ptr ix.len program
  else if op == 10 then runSweep n a0 ix.ptr ix.len program
  else if op == 11 then runResetEmptyCurve n a0 ix.ptr ix.len program
  else if op == 7 then runRedeem n a0 ix.ptr ix.len program
  else if op == 9 then runSettleFees n a0 ix.ptr ix.len program
  else if op == 12 then runDeposit n a0 ix.ptr ix.len program
  else if op == 13 then runSettleLocked n a0 ix.ptr ix.len program
  else if op == 14 then runCollectLocked n a0 ix.ptr ix.len program
  else if op == 15 then runRecoverOrphan n a0 ix.ptr ix.len program
  else if op == 17 then runAssertPosition n a0 ix.ptr ix.len
  else SolanaM.fail Err.invalidInstructionData

end PerpUpGen1.Launch
