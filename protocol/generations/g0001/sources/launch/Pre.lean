/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 1 curve operations before graduation, plus permissionless Sweep.
  Launch's dispatcher checks exact forms and duplicate accounts first.
-/
import LeanSVM
import PerpUpGen1.Launch.Terms

open LeanSVM LeanSVM.Math LeanSVM.CPI
namespace PerpUpGen1.Launch
namespace Pre

private abbrev badState : UInt64 := 900
private abbrev badAccount : UInt64 := 901
private abbrev badAmount : UInt64 := 902
private abbrev slippage : UInt64 := 903
private abbrev badAccounting : UInt64 := 904
private abbrev tooEarly : UInt64 := 909
private abbrev dust : UInt64 := 911
private abbrev noHolders : UInt64 := 913
private abbrev hasShares : UInt64 := 919
private abbrev badTier : UInt64 := 920
private abbrev previousActive : UInt64 := 921

private abbrev curveMagic : UInt64 := 0x3345565255435550
private abbrev mintStateMagic : UInt64 := 0x3130544e494d5550
private abbrev curveTag : UInt32 := 0x76727563
private abbrev mintStateTag : UInt32 := 0x73746e6d
private abbrev shareTag : UInt32 := 0x72616873
private abbrev escrowTag : UInt32 := 0x72637365
private abbrev feeTag : UInt32 := 0x63736566
private abbrev curveSize : UInt64 := 408
private abbrev mintStateSize : UInt64 := 64
private abbrev mintSize : UInt64 := 82
private abbrev tokenSize : UInt64 := 165

namespace CurveOff
  abbrev phase : UInt64 := 8
  abbrev bump : UInt64 := 9
  abbrev reopened : UInt64 := 10
  abbrev tier : UInt64 := 11
  abbrev epoch : UInt64 := 12
  abbrev mint : UInt64 := 16
  abbrev shares : UInt64 := 48
  abbrev escrow : UInt64 := 80
  abbrev feeEscrow : UInt64 := 112
  abbrev target : UInt64 := 144
  abbrev virtualQuote : UInt64 := 152
  abbrev virtualShares : UInt64 := 160
  abbrev reserve : UInt64 := 168
  abbrev frozenAt : UInt64 := 176
  abbrev market : UInt64 := 192
end CurveOff

@[noinline] private def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  return (← loadU64 p 0) == w0 && (← loadU64 p 8) == w1 &&
    (← loadU64 p 16) == w2 && (← loadU64 p 24) == w3

@[inline] private def quoteKey (p : Ptr) : SolanaM Bool :=
  keyIs p QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3

@[inline] private def tokenKey (p : Ptr) : SolanaM Bool :=
  keyIs p TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

@[inline] private def coreKey (p : Ptr) : SolanaM Bool :=
  keyIs p CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3

@[inline] private def systemKey (p : Ptr) : SolanaM Bool := keyIs p 0 0 0 0

@[inline] private def sameKey (account : AccountView) (key : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr account) key) badAccount

@[noinline] private def tokenProgram (account : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKey (AccountView.keyPtr account)) &&
    (← AccountView.isExecutable account)) badAccount

@[noinline] private def plainQuote (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKey (AccountView.ownerPtr a)) && (← AccountView.dataLen a) == tokenSize) badAccount
  let d := AccountView.dataPtr a
  SolanaM.require ((← quoteKey d) && (← loadU8 d 108) == 1 && (← loadU32 d 72) == 0 &&
    (← loadU32 d 129) == 0) badAccount

@[noinline] private def treasuryAccount (a : AccountView) : SolanaM Unit := do
  plainQuote a
  SolanaM.require (← keyIs (AccountView.dataPtr a + 32)
    TREASURY_OWNER_0 TREASURY_OWNER_1 TREASURY_OWNER_2 TREASURY_OWNER_3) badAccount

@[noinline] private def curveData (a : AccountView) (program : Ptr) (writable : Bool) : SolanaM Ptr := do
  SolanaM.require ((!writable || (← AccountView.isWritable a)) &&
    (← pubkeyEq (AccountView.ownerPtr a) program) && (← AccountView.dataLen a) == curveSize) badAccount
  let d := AccountView.dataPtr a
  SolanaM.require ((← loadU64 d 0) == curveMagic) badAccount
  return d

@[noinline] private def targetOf (tier : UInt8) : SolanaM UInt64 := do
  let target := tierTarget tier
  SolanaM.require (target > 0) badTier
  return target

@[noinline] private def nowBits : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  loadU64 clock 32

@[noinline] private def requirePda (target : AccountView) (program : Ptr) (tag : UInt32)
    (key : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 88
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 key
  storeU64 buf 32 32
  let rc ← sysTryFindProgramAddress (buf + 8) 2 program (buf + 40) (buf + 72)
  SolanaM.require (rc == 0) badAccount
  sameKey target (buf + 40)
  loadU8 buf 72

@[noinline] private def requireCurvePda (target : AccountView) (program mint : Ptr)
    (epoch : UInt16) : SolanaM UInt8 := do
  let buf ← stackAlloc 104
  storeU32 buf 0 curveTag
  storeU16 buf 4 epoch
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 mint
  storeU64 buf 32 32
  storeU64 buf 40 (buf + 4)
  storeU64 buf 48 2
  let rc ← sysTryFindProgramAddress (buf + 8) 3 program (buf + 56) (buf + 88)
  SolanaM.require (rc == 0) badAccount
  sameKey target (buf + 56)
  loadU8 buf 88

@[noinline] private def fundNew (payer target sysProg : AccountView) (space : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen target) == 0 &&
    (← systemKey (AccountView.ownerPtr target))) badState
  SolanaM.require (← AccountView.isWritable target) badAccount
  let rent ← stackAlloc 24
  let rc ← sysGetRent rent
  SolanaM.require (rc == 0) rc
  let rate ← loadU64 rent 0
  let bits ← loadU64 rent 8
  SolanaM.require (bits == 0x3ff0000000000000 || bits == 0x4000000000000000) badAccount
  let bytes := space + 128
  let need ← mulDiv64 rate (if bits == 0x4000000000000000 then bytes * 2 else bytes) 1
  let held ← AccountView.lamports target
  if held < need then systemTransfer sysProg payer target (need - held)

@[noinline] private def createTwoSeed (payer target sysProg : AccountView) (owner : Ptr) (space : UInt64)
    (tag : UInt32) (key : Ptr) (bump : UInt8) : SolanaM Unit := do
  fundNew payer target sysProg space
  systemAllocateSigned sysProg target space tag key bump
  systemAssignSigned sysProg target owner tag key bump

@[noinline] private def createCurve (payer curve sysProg : AccountView) (program mint : Ptr)
    (epoch : UInt16) (bump : UInt8) : SolanaM Unit := do
  fundNew payer curve sysProg curveSize
  let buf ← stackAlloc 240
  let metas := buf + 40
  let info := buf + 56
  let data := buf + 112
  let seed := buf + 232
  storeU32 seed 0 curveTag
  storeU16 seed 4 epoch
  storeU8 seed 6 bump
  let signers ← writePdaSignerSeeds4 (buf + 152) seed 4 mint 32 (seed + 4) 2 (seed + 6) 1
  writeMeta metas curve 1 1
  writeAccountInfo info curve
  storeU32 data 0 8
  storeU64 data 4 curveSize
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc
  writeAccountInfo info curve
  storeU32 data 0 1
  pubkeyCopy (data + 4) program
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf info 1 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] private def initMint (tokProg mint : AccountView) (authority : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 152
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  storeU8 data 0 20
  storeU8 data 1 SHARE_DECIMALS
  pubkeyCopy (data + 2) authority
  storeU8 data 34 0
  writeMeta metas mint 1 0
  writeAccountInfo infos mint
  writeInstruction buf (AccountView.keyPtr tokProg) metas 1 data 35
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- All signed curve CPIs bind the epoch that was stored at the curve's creation. -/
@[inline] private def curveSigner (buf c : Ptr) : SolanaM Ptr := do
  storeU32 buf 0 curveTag
  writePdaSignerSeeds4 (buf + 8) buf 4 (c + CurveOff.mint) 32 (c + CurveOff.epoch) 2
    (c + CurveOff.bump) 1

@[noinline] private def mintShares (tokProg mint dest curve : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 360
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let signers ← curveSigner (buf + 272) (AccountView.dataPtr curve)
  storeU8 data 0 7
  storeU64 data 1 amount
  writeMeta metas mint 1 0
  writeMeta (metas + 16) dest 1 0
  writeMeta (metas + 32) curve 0 1
  writeAccountInfo infos mint
  writeAccountInfo (infos + 56) dest
  writeAccountInfo (infos + 112) curve
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
  let rc ← sysInvokeSignedC buf infos 3 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] private def transferByCurve (tokProg source mint dest curve : AccountView)
    (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 432
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  let signers ← curveSigner (buf + 344) (AccountView.dataPtr curve)
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 QUOTE_DECIMALS
  writeMeta metas source 1 0
  writeMeta (metas + 16) mint 0 0
  writeMeta (metas + 32) dest 1 0
  writeMeta (metas + 48) curve 0 1
  writeAccountInfo infos source
  writeAccountInfo (infos + 56) mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) curve
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let rc ← sysInvokeSignedC buf infos 4 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] private def bootstrapInputs (arr : Ptr) : SolanaM Unit := do
  let payer ← loadU64 arr 0
  let quote ← loadU64 arr 48
  let tokProg ← loadU64 arr 56
  let sysProg ← loadU64 arr 64
  let dex ← loadU64 arr 72
  let vault ← loadU64 arr 80
  SolanaM.require ((← AccountView.isSigner payer) &&
    (← AccountView.isWritable payer)) Err.missingRequiredSignature
  tokenProgram tokProg
  SolanaM.require (← systemKey (AccountView.keyPtr sysProg)) badAccount
  SolanaM.require ((← quoteKey (AccountView.keyPtr quote)) && (← tokenKey (AccountView.ownerPtr quote)) &&
    (← AccountView.dataLen quote) == mintSize && (← AccountView.readDataU8 quote 45) == 1 &&
    (← AccountView.readDataU8 quote 44) == QUOTE_DECIMALS) badAccount
  let d := AccountView.dataPtr dex
  SolanaM.require ((← keyIs (AccountView.keyPtr dex) DEX_0 DEX_1 DEX_2 DEX_3) &&
    (← coreKey (AccountView.ownerPtr dex)) && (← AccountView.dataLen dex) == 136 &&
    (← loadU32 d 0) == 0x58454450 && (← quoteKey (d + 8)) &&
    (← loadU8 d 6) == QUOTE_DECIMALS) badAccount
  sameKey vault (d + 40)
  plainQuote vault
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr vault)) badAccount

/-- The tier bounds in SPEC 6 ensure both scaled virtual balances fit. -/
@[noinline] private def initReserves (c : Ptr) (tier : UInt8) (target : UInt64) : SolanaM Unit := do
  storeU8 c CurveOff.tier tier
  storeU64 c CurveOff.target target
  storeU64 c CurveOff.virtualQuote (VIRTUAL_QUOTE_MULT * target)
  storeU64 c CurveOff.virtualShares (VIRTUAL_SHARES_MULT * target)
  storeU64 c CurveOff.reserve 0
  storeU8 c CurveOff.phase 0
  storeU8 c CurveOff.reopened 0
  storeU64 c CurveOff.frozenAt 0

/-- Shared ordered creation of the four curve accounts. Epoch zero also creates mintState first. -/
@[noinline] private def createEpoch (arr data program : Ptr) (target : UInt64) (epoch : UInt16)
    (stateBump : UInt8) : SolanaM Unit := do
  let payer ← loadU64 arr 0
  let state ← loadU64 arr 8
  let curve ← loadU64 arr 16
  let shares ← loadU64 arr 24
  let escrow ← loadU64 arr 32
  let feeEscrow ← loadU64 arr 40
  let quote ← loadU64 arr 48
  let tokProg ← loadU64 arr 56
  let sysProg ← loadU64 arr 64
  let mint := data + 1
  let curveKey := AccountView.keyPtr curve
  let curveBump ← requireCurvePda curve program mint epoch
  let shareBump ← requirePda shares program shareTag curveKey
  let escrowBump ← requirePda escrow program escrowTag curveKey
  let feeBump ← requirePda feeEscrow program feeTag curveKey
  if epoch == 0 then
    createTwoSeed payer state sysProg program mintStateSize mintStateTag mint stateBump
  createCurve payer curve sysProg program mint epoch curveBump
  let tokOwner := AccountView.keyPtr tokProg
  createTwoSeed payer shares sysProg tokOwner mintSize shareTag curveKey shareBump
  initMint tokProg shares curveKey
  createTwoSeed payer escrow sysProg tokOwner tokenSize escrowTag curveKey escrowBump
  tokenInitializeAccount3 tokProg escrow quote curveKey
  createTwoSeed payer feeEscrow sysProg tokOwner tokenSize feeTag curveKey feeBump
  tokenInitializeAccount3 tokProg feeEscrow quote curveKey
  let ms := AccountView.dataPtr state
  if epoch == 0 then
    storeU64 ms 0 mintStateMagic
    storeU8 ms 8 stateBump
    pubkeyCopy (ms + 16) mint
  storeU16 ms 10 epoch
  let c := AccountView.dataPtr curve
  storeU64 c 0 curveMagic
  storeU8 c CurveOff.bump curveBump
  storeU16 c CurveOff.epoch epoch
  pubkeyCopy (c + CurveOff.mint) mint
  pubkeyCopy (c + CurveOff.shares) (AccountView.keyPtr shares)
  pubkeyCopy (c + CurveOff.escrow) (AccountView.keyPtr escrow)
  pubkeyCopy (c + CurveOff.feeEscrow) (AccountView.keyPtr feeEscrow)
  initReserves c (← loadU8 data 33) target

@[noinline] def openCurve (arr data program : Ptr) : SolanaM Unit := do
  bootstrapInputs arr
  let mint := data + 1
  SolanaM.require (!(← systemKey mint) &&
    !(← keyIs mint FEED_QUOTE_MINT_0 FEED_QUOTE_MINT_1 FEED_QUOTE_MINT_2 FEED_QUOTE_MINT_3)) badAccount
  let target ← targetOf (← loadU8 data 33)
  let state ← loadU64 arr 8
  let bump ← requirePda state program mintStateTag mint
  createEpoch arr data program target 0 bump

@[noinline] private def requirePriorMarket (market : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr market
  if (← coreKey (AccountView.ownerPtr market)) && (← AccountView.lamports market) > 0 &&
      (← AccountView.dataLen market) == 464 && (← loadU32 d 0) == 0x50544b4d then
    SolanaM.require ((← loadU8 d 4) == 2) previousActive

@[noinline] def relaunch (arr data program : Ptr) : SolanaM Unit := do
  bootstrapInputs arr
  let target ← targetOf (← loadU8 data 33)
  let mint := data + 1
  let state ← loadU64 arr 8
  let _ ← requirePda state program mintStateTag mint
  SolanaM.require ((← AccountView.isWritable state) && (← pubkeyEq (AccountView.ownerPtr state) program) &&
    (← AccountView.dataLen state) == mintStateSize) badAccount
  let ms := AccountView.dataPtr state
  SolanaM.require ((← loadU64 ms 0) == mintStateMagic && (← pubkeyEq (ms + 16) mint)) badAccount
  let epoch ← loadU16 ms 10
  SolanaM.require (epoch < 65535) badState
  let prevCurve ← loadU64 arr 88
  let _ ← requireCurvePda prevCurve program mint epoch
  let prev ← curveData prevCurve program false
  SolanaM.require ((← loadU8 prev CurveOff.phase) == 2) previousActive
  let prevMarket ← loadU64 arr 96
  sameKey prevMarket (prev + CurveOff.market)
  requirePriorMarket prevMarket
  createEpoch arr data program target (epoch + 1) 0

@[noinline] private def tradeAccounts (arr c : Ptr) : SolanaM Unit := do
  tokenProgram (← loadU64 arr 64)
  sameKey (← loadU64 arr 16) (c + CurveOff.shares)
  sameKey (← loadU64 arr 40) (c + CurveOff.escrow)
  sameKey (← loadU64 arr 56) (c + CurveOff.feeEscrow)
  SolanaM.require (← quoteKey (AccountView.keyPtr (← loadU64 arr 32))) badAccount

@[noinline] private def buyTransfers (arr : Ptr) (spend fee minted : UInt64) : SolanaM Unit := do
  let buyer ← loadU64 arr 0
  let tokProg ← loadU64 arr 64
  let source ← loadU64 arr 48
  let quote ← loadU64 arr 32
  tokenTransferChecked tokProg source quote (← loadU64 arr 40) buyer spend QUOTE_DECIMALS
  tokenTransferChecked tokProg source quote (← loadU64 arr 56) buyer fee QUOTE_DECIMALS
  mintShares tokProg (← loadU64 arr 16) (← loadU64 arr 24) (← loadU64 arr 8) minted

@[noinline] def buy (arr data program : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner (← loadU64 arr 0)) Err.missingRequiredSignature
  let c ← curveData (← loadU64 arr 8) program true
  tradeAccounts arr c
  SolanaM.require ((← loadU8 c CurveOff.phase) == 0) badState
  let reserve ← loadU64 c CurveOff.reserve
  let target ← loadU64 c CurveOff.target
  SolanaM.require (reserve < target) badState
  let shareMint ← loadU64 arr 16
  let supply ← AccountView.readDataU64 shareMint 36
  SolanaM.require (supply > 0 || reserve == 0) noHolders
  let amount ← loadU64 data 1
  let budget ← mulDiv64 amount BPS (BPS + CURVE_FEE_BPS)
  let spend := min budget (target - reserve)
  SolanaM.require (spend > 0) badAmount
  let vq ← loadU64 c CurveOff.virtualQuote
  let vs ← loadU64 c CurveOff.virtualShares
  let nextQuote ← checkedAdd64 vq spend
  let minted ← mulDiv64 spend vs nextQuote
  SolanaM.require (minted > 0 && minted < vs && minted >= (← loadU64 data 9)) slippage
  let fee ← mulDiv64Ceil spend CURVE_FEE_BPS BPS
  SolanaM.require ((← checkedAdd64 spend fee) <= amount) badAmount
  let escrow ← loadU64 arr 40
  let feeEscrow ← loadU64 arr 56
  let escrowBefore ← AccountView.readDataU64 escrow 64
  SolanaM.require (escrowBefore >= reserve) badAccounting
  let feeBefore ← AccountView.readDataU64 feeEscrow 64
  buyTransfers arr spend fee minted
  SolanaM.require ((← AccountView.readDataU64 escrow 64) == (← checkedAdd64 escrowBefore spend) &&
    (← AccountView.readDataU64 feeEscrow 64) == (← checkedAdd64 feeBefore fee) &&
    (← AccountView.readDataU64 shareMint 36) == (← checkedAdd64 supply minted)) badAccounting
  let nextReserve := reserve + spend
  if nextReserve == target && (← loadU8 c CurveOff.reopened) == 0 then
    let now ← nowBits
    SolanaM.require ((now >>> 63) == 0) badState
    storeU8 c CurveOff.phase 1
    storeU64 c CurveOff.frozenAt now
  storeU64 c CurveOff.virtualQuote nextQuote
  storeU64 c CurveOff.virtualShares (vs - minted)
  storeU64 c CurveOff.reserve nextReserve

@[noinline] private def checkBurnSource (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← tokenKey (AccountView.ownerPtr a)) && (← AccountView.dataLen a) == tokenSize) badAccount
  let owner := AccountView.dataPtr a + 32
  SolanaM.require (!(← systemKey owner) &&
    !(← keyIs owner INCINERATOR_0 INCINERATOR_1 INCINERATOR_2 INCINERATOR_3)) badAccount

@[noinline] private def sellTransfers (arr : Ptr) (amount net fee : UInt64) : SolanaM Unit := do
  let tokProg ← loadU64 arr 64
  tokenBurn tokProg (← loadU64 arr 24) (← loadU64 arr 16) (← loadU64 arr 0) amount
  let escrow ← loadU64 arr 40
  let quote ← loadU64 arr 32
  let curve ← loadU64 arr 8
  if net > 0 then transferByCurve tokProg escrow quote (← loadU64 arr 48) curve net
  if fee > 0 then transferByCurve tokProg escrow quote (← loadU64 arr 56) curve fee

@[noinline] def sell (arr data program : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner (← loadU64 arr 0)) Err.missingRequiredSignature
  let c ← curveData (← loadU64 arr 8) program true
  tradeAccounts arr c
  checkBurnSource (← loadU64 arr 24)
  SolanaM.require ((← loadU8 c CurveOff.phase) == 0) badState
  let amount ← loadU64 data 1
  let shareMint ← loadU64 arr 16
  let supply ← AccountView.readDataU64 shareMint 36
  SolanaM.require (amount > 0 && amount <= supply) badAmount
  let reserve ← loadU64 c CurveOff.reserve
  let vq ← loadU64 c CurveOff.virtualQuote
  let vs ← loadU64 c CurveOff.virtualShares
  let output ← if amount == supply then pure reserve else mulDiv64 amount vq (← checkedAdd64 vs amount)
  SolanaM.require (output <= reserve && output <= vq) badAccounting
  let flags ← loadU8 data 17
  SolanaM.require (flags <= FLAG_ACCEPT_ZERO) badAmount
  let fee ← if output == 0 then pure 0 else
    pure (min (← mulDiv64Ceil output CURVE_FEE_BPS BPS) (output - 1))
  let net := output - fee
  SolanaM.require (net > 0 || flags == FLAG_ACCEPT_ZERO) dust
  SolanaM.require (net >= (← loadU64 data 9)) slippage
  let escrow ← loadU64 arr 40
  let escrowBefore ← AccountView.readDataU64 escrow 64
  SolanaM.require (escrowBefore >= reserve) badAccounting
  sellTransfers arr amount net fee
  SolanaM.require ((← AccountView.readDataU64 escrow 64) == escrowBefore - output &&
    (← AccountView.readDataU64 shareMint 36) == supply - amount) badAccounting
  let nextShares ← checkedAdd64 vs amount
  storeU64 c CurveOff.reserve (reserve - output)
  storeU64 c CurveOff.virtualQuote (vq - output)
  storeU64 c CurveOff.virtualShares nextShares

@[noinline] def reopen (arr _data program : Ptr) : SolanaM Unit := do
  let c ← curveData (← loadU64 arr 0) program true
  SolanaM.require ((← loadU8 c CurveOff.phase) == 1) badState
  let now ← nowBits
  let frozenAt ← loadU64 c CurveOff.frozenAt
  -- Freeze stores a nonnegative timestamp. A negative clock never reaches it.
  SolanaM.require ((now >>> 63) == 0 && now >= frozenAt &&
    now - frozenAt >= REOPEN_DELAY_SECONDS) tooEarly
  storeU8 c CurveOff.phase 0
  storeU8 c CurveOff.reopened 1
  storeU64 c CurveOff.frozenAt 0

@[noinline] def sweep (arr _data program : Ptr) : SolanaM Unit := do
  let curve ← loadU64 arr 0
  let c ← curveData curve program false
  let fees ← loadU64 arr 8
  let quote ← loadU64 arr 16
  let treasury ← loadU64 arr 24
  let tokProg ← loadU64 arr 32
  tokenProgram tokProg
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) badAccount
  sameKey fees (c + CurveOff.feeEscrow)
  treasuryAccount treasury
  let before ← AccountView.readDataU64 fees 64
  let keep ← if (← loadU8 c CurveOff.phase) == 2 then pure 0 else
    pure (min before (← mulDiv64 (← loadU64 c CurveOff.target) BUFFER_SEED_BPS BPS))
  let amount := before - keep
  if amount > 0 then
    transferByCurve tokProg fees quote treasury curve amount
    SolanaM.require ((← AccountView.readDataU64 fees 64) == before - amount) badAccounting

@[noinline] def resetEmptyCurve (arr data program : Ptr) : SolanaM Unit := do
  let curve ← loadU64 arr 0
  let c ← curveData curve program true
  let shares ← loadU64 arr 8
  let escrow ← loadU64 arr 16
  let quote ← loadU64 arr 24
  let treasury ← loadU64 arr 32
  let tokProg ← loadU64 arr 40
  let feeEscrow ← loadU64 arr 48
  tokenProgram tokProg
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) badAccount
  sameKey shares (c + CurveOff.shares)
  sameKey escrow (c + CurveOff.escrow)
  sameKey feeEscrow (c + CurveOff.feeEscrow)
  let phase ← loadU8 c CurveOff.phase
  SolanaM.require (phase == 0 || phase == 1) badState
  SolanaM.require ((← AccountView.readDataU64 shares 36) == 0) hasShares
  let tier ← loadU8 data 1
  let target ← targetOf tier
  treasuryAccount treasury
  let escrowAmount ← AccountView.readDataU64 escrow 64
  if escrowAmount > 0 then transferByCurve tokProg escrow quote treasury curve escrowAmount
  let feeAmount ← AccountView.readDataU64 feeEscrow 64
  if feeAmount > 0 then transferByCurve tokProg feeEscrow quote treasury curve feeAmount
  SolanaM.require ((← AccountView.readDataU64 escrow 64) == 0 &&
    (← AccountView.readDataU64 feeEscrow 64) == 0) badAccounting
  initReserves c tier target

end Pre

abbrev handleOpen := Pre.openCurve
abbrev handleRelaunch := Pre.relaunch
abbrev handleBuy := Pre.buy
abbrev handleSell := Pre.sell
abbrev handleReopen := Pre.reopen
abbrev handleSweep := Pre.sweep
abbrev handleResetEmptyCurve := Pre.resetEmptyCurve

end PerpUpGen1.Launch
