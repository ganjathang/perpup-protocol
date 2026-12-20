/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 2 curve operations before graduation, plus Sweep,
  ResetUnderfundedCurve (op 11, < 5% threshold) and RefundResetHolder (op 18).
  All @[noinline] helpers keep <= 5 explicit arguments for lean-svm@be6aa017.
-/
import LeanSVM
import PerpUpG0002.Launch.Terms
import PerpUpG0002.Launch.Common

open LeanSVM LeanSVM.Math LeanSVM.CPI
namespace PerpUpG0002.Launch
namespace Pre

@[noinline] private def targetOf (tier : UInt8) : SolanaM UInt64 := do
  let target := tierTarget tier
  SolanaM.require (target > 0) errBadTier
  return target

@[noinline] private def createCurvePda (payer curve sysProg : AccountView) (program metaPtr : Ptr) : SolanaM Unit := do
  let mint ← loadU64 metaPtr 0
  let epoch ← loadU16 metaPtr 8
  let bump ← loadU8 metaPtr 16
  let s ← stackAlloc 184
  seedStart s curveTag mint
  storeU16 s 168 epoch
  seedSlot s 2 (s + 168) 2
  storeU8 s 4 bump
  let seeds ← signer s 3
  fundNew payer curve sysProg curveSize
  allocatePda sysProg curve curveSize seeds
  assignPda sysProg curve program seeds

@[noinline] private def bootstrapInputs (arr : Ptr) : SolanaM Unit := do
  let payer ← acc arr 0
  let quote ← acc arr 6
  let tokProg ← acc arr 7
  let sysProg ← acc arr 8
  let dex ← acc arr 9
  let vault ← acc arr 10
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.missingRequiredSignature
  requireTokenProgram tokProg
  SolanaM.require (← systemKey (AccountView.keyPtr sysProg)) errBadAccount
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) errBadAccount
  SolanaM.require (← tokenKey (AccountView.ownerPtr quote)) errBadAccount
  SolanaM.require ((← AccountView.dataLen quote) == mintSize) errBadAccount
  SolanaM.require ((← AccountView.readDataU8 quote 45) == 1) errBadAccount
  SolanaM.require ((← AccountView.readDataU8 quote 44) == QUOTE_DECIMALS) errBadAccount
  checkDex dex vault

@[noinline] private def initReserves (c : Ptr) (tier : UInt8) (target : UInt64) : SolanaM Unit := do
  storeU8 c CurveOff.tier tier
  storeU64 c CurveOff.target target
  storeU64 c CurveOff.virtualQuote (VIRTUAL_QUOTE_MULT * target)
  storeU64 c CurveOff.virtualShares (VIRTUAL_SHARES_MULT * target)
  storeU64 c CurveOff.reserve 0
  storeU8 c CurveOff.phase 0
  storeU8 c CurveOff.reopened 0
  storeU64 c CurveOff.frozenAt 0

@[noinline] private def createEpoch (arr data program : Ptr) (target : UInt64) (epoch : UInt16) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let mBuf ← stackAlloc 48
  let payer ← acc arr 0
  let state ← acc arr 1
  let curve ← acc arr 2
  let shares ← acc arr 3
  let escrow ← acc arr 4
  let feeEscrow ← acc arr 5
  let quote ← acc arr 6
  let tokProg ← acc arr 7
  let sysProg ← acc arr 8
  let mint := data + 1
  readClock clock
  let now ← loadU64 clock 32
  SolanaM.require ((now >>> 63) == 0) errBadState
  let curveKey := AccountView.keyPtr curve
  let curveBump ← requireCurvePda curve program mint epoch
  let shareBump ← requireThreeSeedU16Pda shares program shareTag curveKey 0
  let escrowBump ← verifyPda escrow escrowTag curveKey program
  let feeBump ← verifyPda feeEscrow feeTag curveKey program
  if epoch == 0 then
    let stateBump ← verifyPda state mintStateTag mint program
    storeU64 mBuf 0 program
    storeU32 mBuf 8 mintStateTag
    storeU64 mBuf 16 mint
    storeU8 mBuf 24 stateBump
    createTwoSeed payer state sysProg mBuf mintStateSize
    let ms := AccountView.dataPtr state
    storeU64 ms 0 mintStateMagic
    storeU8 ms MintStateOff.bump stateBump
    pubkeyCopy (ms + MintStateOff.mint) mint
  storeU64 mBuf 0 mint
  storeU16 mBuf 8 epoch
  storeU8 mBuf 16 curveBump
  createCurvePda payer curve sysProg program mBuf
  let tokOwner := AccountView.keyPtr tokProg
  storeU64 mBuf 0 tokOwner
  storeU32 mBuf 8 shareTag
  storeU64 mBuf 16 curveKey
  storeU16 mBuf 24 0
  storeU8 mBuf 32 shareBump
  createThreeSeedU16 payer shares sysProg mBuf mintSize
  initMint tokProg shares curveKey
  storeU64 mBuf 0 tokOwner
  storeU32 mBuf 8 escrowTag
  storeU64 mBuf 16 curveKey
  storeU8 mBuf 24 escrowBump
  createTwoSeed payer escrow sysProg mBuf tokenSize
  tokenInitializeAccount3 tokProg escrow quote curveKey
  storeU64 mBuf 0 tokOwner
  storeU32 mBuf 8 feeTag
  storeU64 mBuf 16 curveKey
  storeU8 mBuf 24 feeBump
  createTwoSeed payer feeEscrow sysProg mBuf tokenSize
  tokenInitializeAccount3 tokProg feeEscrow quote curveKey
  let ms := AccountView.dataPtr state
  storeU16 ms MintStateOff.epoch epoch
  storeU8 ms MintStateOff.activeMarket 0
  let c := AccountView.dataPtr curve
  storeU64 c 0 curveMagic
  storeU8 c CurveOff.bump curveBump
  storeU16 c CurveOff.epoch epoch
  pubkeyCopy (c + CurveOff.mint) mint
  pubkeyCopy (c + CurveOff.shares) (AccountView.keyPtr shares)
  pubkeyCopy (c + CurveOff.escrow) (AccountView.keyPtr escrow)
  pubkeyCopy (c + CurveOff.feeEscrow) (AccountView.keyPtr feeEscrow)
  storeU32 c CurveOff.matcherVersion 0
  storeU16 c CurveOff.resetNonce 0
  storeU64 c CurveOff.lastRiskBase 0
  storeU64 c CurveOff.treasuryAccrued 0
  storeU64 c CurveOff.orphanEscrowed 0
  storeU64 c CurveOff.pendingDepositQuote 0
  storeU64 c CurveOff.pendingRedeemShares 0
  storeU64 c CurveOff.openedAt now
  initReserves c (← loadU8 data 33) target

@[noinline] def openCurve (arr data program : Ptr) : SolanaM Unit := do
  bootstrapInputs arr
  let mint := data + 1
  SolanaM.require (!(← systemKey mint)) errBadAccount
  SolanaM.require (!(← keyIs mint FEED_QUOTE_MINT_0 FEED_QUOTE_MINT_1 FEED_QUOTE_MINT_2 FEED_QUOTE_MINT_3)) errBadAccount
  let target ← targetOf (← loadU8 data 33)
  createEpoch arr data program target 0

@[noinline] def relaunch (arr data program : Ptr) : SolanaM Unit := do
  bootstrapInputs arr
  let target ← targetOf (← loadU8 data 33)
  let mint := data + 1
  let state ← acc arr 1
  let _ ← verifyPda state mintStateTag mint program
  SolanaM.require (← AccountView.isWritable state) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr state) program) errBadAccount
  SolanaM.require ((← AccountView.dataLen state) == mintStateSize) errBadAccount
  let ms := AccountView.dataPtr state
  SolanaM.require ((← loadU64 ms 0) == mintStateMagic) errBadAccount
  SolanaM.require (← pubkeyEq (ms + MintStateOff.mint) mint) errBadAccount
  let epoch ← loadU16 ms MintStateOff.epoch
  SolanaM.require (epoch < 65535) errBadState
  let prevCurve ← acc arr 11
  let _ ← requireCurvePda prevCurve program mint epoch
  let prev ← curveData prevCurve program false
  SolanaM.require ((← loadU8 prev CurveOff.phase) == 2) errPreviousActive
  let prevMarket ← acc arr 12
  sameKey prevMarket (prev + CurveOff.market)
  requirePriorMarket prevMarket
  createEpoch arr data program target (epoch + 1)

@[noinline] private def tradeAccounts (arr c : Ptr) : SolanaM Unit := do
  requireTokenProgram (← acc arr 8)
  sameKey (← acc arr 2) (c + CurveOff.shares)
  sameKey (← acc arr 5) (c + CurveOff.escrow)
  sameKey (← acc arr 7) (c + CurveOff.feeEscrow)
  SolanaM.require (← quoteKey (AccountView.keyPtr (← acc arr 4))) errBadAccount

@[noinline] private def buyTransfers (arr : Ptr) (spend fee minted : UInt64) : SolanaM Unit := do
  let buyer ← acc arr 0
  let tokProg ← acc arr 8
  let source ← acc arr 6
  let quote ← acc arr 4
  tokenTransferChecked tokProg source quote (← acc arr 5) buyer spend QUOTE_DECIMALS
  tokenTransferChecked tokProg source quote (← acc arr 7) buyer fee QUOTE_DECIMALS
  mintSharesByCurve tokProg (← acc arr 2) (← acc arr 3) (← acc arr 1) minted

@[noinline] def buy (arr data program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  SolanaM.require (← AccountView.isSigner (← acc arr 0)) Err.missingRequiredSignature
  let c ← curveData (← acc arr 1) program true
  -- Item 4 + H-1: bind Buy to expectedTier, expectedEpoch and expectedResetNonce.
  SolanaM.require ((← loadU8 c CurveOff.tier) == (← loadU8 data 17)) errTermMismatch
  SolanaM.require ((← loadU16 c CurveOff.epoch) == (← loadU16 data 18)) errTermMismatch
  SolanaM.require ((← loadU16 c CurveOff.resetNonce) == (← loadU16 data 20)) errTermMismatch
  tradeAccounts arr c
  plainUserShareAcc (← acc arr 3) (c + CurveOff.shares) (AccountView.keyPtr (← acc arr 1)) program
  SolanaM.require ((← loadU8 c CurveOff.phase) == 0) errBadState
  let reserve ← loadU64 c CurveOff.reserve
  let target ← loadU64 c CurveOff.target
  SolanaM.require (reserve < target) errBadState
  let shareMint ← acc arr 2
  let sup ← supply shareMint
  SolanaM.require (sup > 0 || reserve == 0) errNoHolders
  let amount ← loadU64 data 1
  let budget ← mulDiv64 amount BPS (BPS + CURVE_FEE_BPS)
  let spend := min budget (target - reserve)
  SolanaM.require (spend > 0) errBadAmount
  let vq ← loadU64 c CurveOff.virtualQuote
  let vs ← loadU64 c CurveOff.virtualShares
  let nextQuote ← checkedAdd64 vq spend
  let minted ← mulDiv64 spend vs nextQuote
  SolanaM.require (minted > 0 && minted < vs && minted >= (← loadU64 data 9)) errSlippage
  let fee ← mulDiv64Ceil spend CURVE_FEE_BPS BPS
  SolanaM.require ((← checkedAdd64 spend fee) <= amount) errBadAmount
  let escrow ← acc arr 5
  let feeEscrow ← acc arr 7
  let escrowBefore ← balance escrow
  SolanaM.require (escrowBefore >= reserve) errBadAccounting
  let feeBefore ← balance feeEscrow
  buyTransfers arr spend fee minted
  SolanaM.require ((← balance escrow) == (← checkedAdd64 escrowBefore spend)) errBadAccounting
  SolanaM.require ((← balance feeEscrow) == (← checkedAdd64 feeBefore fee)) errBadAccounting
  SolanaM.require ((← supply shareMint) == (← checkedAdd64 sup minted)) errBadAccounting
  let nextReserve := reserve + spend
  if nextReserve == target && (← loadU8 c CurveOff.reopened) == 0 then
    readClock clock
    let now ← loadU64 clock 32
    SolanaM.require ((now >>> 63) == 0) errBadState
    storeU8 c CurveOff.phase 1
    storeU64 c CurveOff.frozenAt now
  storeU64 c CurveOff.virtualQuote nextQuote
  storeU64 c CurveOff.virtualShares (vs - minted)
  storeU64 c CurveOff.reserve nextReserve

@[noinline] private def sellTransfers (arr : Ptr) (amount net fee : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 24
  let tokProg ← acc arr 8
  tokenBurn tokProg (← acc arr 3) (← acc arr 2) (← acc arr 0) amount
  let escrow ← acc arr 5
  let quote ← acc arr 4
  let curve ← acc arr 1
  storeU64 args 0 quote
  storeU64 args 16 QUOTE_DECIMALS.toUInt64
  if net > 0 then
    storeU64 args 8 net
    transferCheckedByCurve tokProg escrow (← acc arr 6) curve args
  if fee > 0 then
    storeU64 args 8 fee
    transferCheckedByCurve tokProg escrow (← acc arr 7) curve args

@[noinline] def sell (arr data program : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner (← acc arr 0)) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program true
  tradeAccounts arr c
  burnSource (← acc arr 3)
  plainUserQuote (← acc arr 6) (AccountView.keyPtr curve) program
  SolanaM.require ((← loadU8 c CurveOff.phase) == 0) errBadState
  let amount ← loadU64 data 1
  let shareMint ← acc arr 2
  let sup ← supply shareMint
  SolanaM.require (amount > 0 && amount <= sup) errBadAmount
  let reserve ← loadU64 c CurveOff.reserve
  let vq ← loadU64 c CurveOff.virtualQuote
  let vs ← loadU64 c CurveOff.virtualShares
  let output ← if amount == sup then pure reserve else mulDiv64 amount vq (← checkedAdd64 vs amount)
  SolanaM.require (output <= reserve && output <= vq) errBadAccounting
  let flags ← loadU8 data 17
  SolanaM.require (flags <= FLAG_ACCEPT_ZERO) errBadAmount
  let fee ← if output == 0 then pure 0 else
    pure (min (← mulDiv64Ceil output CURVE_FEE_BPS BPS) (output - 1))
  let net := output - fee
  SolanaM.require (net > 0 || flags == FLAG_ACCEPT_ZERO) errDust
  SolanaM.require (net >= (← loadU64 data 9)) errSlippage
  let escrow ← acc arr 5
  let escrowBefore ← balance escrow
  SolanaM.require (escrowBefore >= reserve) errBadAccounting
  sellTransfers arr amount net fee
  SolanaM.require ((← balance escrow) == escrowBefore - output) errBadAccounting
  SolanaM.require ((← supply shareMint) == sup - amount) errBadAccounting
  let nextShares ← checkedAdd64 vs amount
  storeU64 c CurveOff.reserve (reserve - output)
  storeU64 c CurveOff.virtualQuote (vq - output)
  storeU64 c CurveOff.virtualShares nextShares

@[noinline] def reopen (arr _data program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let c ← curveData (← acc arr 0) program true
  SolanaM.require ((← loadU8 c CurveOff.phase) == 1) errBadState
  readClock clock
  let now ← loadU64 clock 32
  let frozenAt ← loadU64 c CurveOff.frozenAt
  SolanaM.require ((now >>> 63) == 0 && now >= frozenAt &&
    now - frozenAt >= REOPEN_DELAY_SECONDS) errTooEarly
  storeU8 c CurveOff.phase 0
  storeU8 c CurveOff.reopened 1
  storeU64 c CurveOff.frozenAt 0

@[noinline] def sweep (arr _data program : Ptr) : SolanaM Unit := do
  let args ← stackAlloc 24
  let curve ← acc arr 0
  let c ← curveData curve program true
  let fees ← acc arr 1
  let quote ← acc arr 2
  let treasury ← acc arr 3
  let tokProg ← acc arr 4
  requireTokenProgram tokProg
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) errBadAccount
  sameKey fees (c + CurveOff.feeEscrow)
  treasuryAccount treasury
  let before ← balance fees
  let keep ← if (← loadU8 c CurveOff.phase) == 2 then pure 0 else
    pure (min before (← mulDiv64 (← loadU64 c CurveOff.target) BUFFER_SEED_BPS BPS))
  let amount := before - keep
  if amount > 0 then
    storeU64 args 0 quote
    storeU64 args 8 amount
    storeU64 args 16 QUOTE_DECIMALS.toUInt64
    transferCheckedByCurve tokProg fees treasury curve args
    SolanaM.require ((← balance fees) == before - amount) errBadAccounting
    let accrued ← loadU64 c CurveOff.treasuryAccrued
    let takeT := min accrued amount
    storeU64 c CurveOff.treasuryAccrued (accrued - takeT)
    let orphan ← loadU64 c CurveOff.orphanEscrowed
    let remAmt := amount - takeT
    let takeO := min orphan remAmt
    storeU64 c CurveOff.orphanEscrowed (orphan - takeO)

/-- Opcode 11: permissionless ResetUnderfundedCurve (< 5% of target).
    Accounts (11): [0:payer, 1:curve, 2:oldShares, 3:newShares, 4:escrow, 5:feeEscrow,
                    6:resetEscrow, 7:resetRecord, 8:quote, 9:tokProg, 10:sysProg]. -/
@[noinline] def resetUnderfundedCurve (arr data program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let mBuf ← stackAlloc 48
  let targs ← stackAlloc 24
  let payer ← acc arr 0
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program true
  let oldShares ← acc arr 2
  let newShares ← acc arr 3
  let escrow ← acc arr 4
  let feeEscrow ← acc arr 5
  let resetEscrow ← acc arr 6
  let resetRecord ← acc arr 7
  let quote ← acc arr 8
  let tokProg ← acc arr 9
  let sysProg ← acc arr 10
  requireTokenProgram tokProg
  SolanaM.require (← systemKey (AccountView.keyPtr sysProg)) errBadAccount
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) errBadAccount
  sameKey oldShares (c + CurveOff.shares)
  sameKey escrow (c + CurveOff.escrow)
  sameKey feeEscrow (c + CurveOff.feeEscrow)
  let phase ← loadU8 c CurveOff.phase
  SolanaM.require (phase == 0) errBadState
  readClock clock
  let now ← loadU64 clock 32
  let openedAt ← loadU64 c CurveOff.openedAt
  SolanaM.require ((now >>> 63) == 0 && now >= openedAt &&
    now - openedAt >= CURVE_RESET_GRACE_SECONDS) errTooEarly
  let oldResetNonce ← loadU16 c CurveOff.resetNonce
  SolanaM.require (oldResetNonce < 65535) errBadState
  let target ← loadU64 c CurveOff.target
  let reserve ← loadU64 c CurveOff.reserve
  let maxReset ← mulDiv64 target CURVE_RESET_MAX_BPS BPS
  SolanaM.require (reserve < maxReset) errResetThresholdNotMet
  let tier ← loadU8 data 1
  let newTarget ← targetOf tier
  let sup ← supply oldShares
  let escrowBal ← balance escrow
  SolanaM.require (escrowBal >= reserve) errBadAccounting
  let curveKey := AccountView.keyPtr curve
  let tokOwner := AccountView.keyPtr tokProg
  storeU64 targs 0 quote
  storeU64 targs 16 QUOTE_DECIMALS.toUInt64
  if sup > 0 then
    let rEscBump ← requireThreeSeedU16Pda resetEscrow program resetEscrowTag curveKey oldResetNonce
    let rRecBump ← requireThreeSeedU16Pda resetRecord program resetRecordTag curveKey oldResetNonce
    storeU64 mBuf 0 tokOwner
    storeU32 mBuf 8 resetEscrowTag
    storeU64 mBuf 16 curveKey
    storeU16 mBuf 24 oldResetNonce
    storeU8 mBuf 32 rEscBump
    createThreeSeedU16 payer resetEscrow sysProg mBuf tokenSize
    tokenInitializeAccount3 tokProg resetEscrow quote curveKey
    storeU64 mBuf 0 program
    storeU32 mBuf 8 resetRecordTag
    storeU64 mBuf 16 curveKey
    storeU16 mBuf 24 oldResetNonce
    storeU8 mBuf 32 rRecBump
    createThreeSeedU16 payer resetRecord sysProg mBuf resetSize
    let rr := AccountView.dataPtr resetRecord
    storeU64 rr 0 resetMagic
    storeU8 rr ResetOff.bump rRecBump
    storeU16 rr ResetOff.resetNonce oldResetNonce
    pubkeyCopy (rr + ResetOff.curve) curveKey
    pubkeyCopy (rr + ResetOff.oldShareMint) (AccountView.keyPtr oldShares)
    storeU64 rr ResetOff.remainingSupply sup
    storeU64 rr ResetOff.remainingReserve reserve
    if reserve > 0 then
      storeU64 targs 8 reserve
      transferCheckedByCurve tokProg escrow resetEscrow curve targs
    let dust := escrowBal - reserve
    if dust > 0 then
      storeU64 targs 8 dust
      transferCheckedByCurve tokProg escrow feeEscrow curve targs
  else
    if escrowBal > 0 then
      storeU64 targs 8 escrowBal
      transferCheckedByCurve tokProg escrow feeEscrow curve targs
  SolanaM.require ((← balance escrow) == 0) errBadAccounting
  let newResetNonce := oldResetNonce + 1
  let newShareBump ← requireThreeSeedU16Pda newShares program shareTag curveKey newResetNonce
  storeU64 mBuf 0 tokOwner
  storeU32 mBuf 8 shareTag
  storeU64 mBuf 16 curveKey
  storeU16 mBuf 24 newResetNonce
  storeU8 mBuf 32 newShareBump
  createThreeSeedU16 payer newShares sysProg mBuf mintSize
  initMint tokProg newShares curveKey
  storeU16 c CurveOff.resetNonce newResetNonce
  pubkeyCopy (c + CurveOff.shares) (AccountView.keyPtr newShares)
  storeU64 c CurveOff.openedAt now
  initReserves c tier newTarget

/-- Opcode 18: fee-free holder burn of old shares from a reset curve.
    Accounts (9): [0:holder, 1:curve, 2:resetRecord, 3:oldShares, 4:holderOldShares,
                   5:resetEscrow, 6:holderQuote, 7:quote, 8:tokProg]. -/
@[noinline] def refundResetHolder (arr data program : Ptr) : SolanaM Unit := do
  let targs ← stackAlloc 24
  let holder ← acc arr 0
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  let curve ← acc arr 1
  let _ ← curveData curve program false
  let resetRecord ← acc arr 2
  SolanaM.require (← AccountView.isWritable resetRecord) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr resetRecord) program) errBadAccount
  SolanaM.require ((← AccountView.dataLen resetRecord) == resetSize) errBadAccount
  let rr := AccountView.dataPtr resetRecord
  SolanaM.require ((← loadU64 rr 0) == resetMagic) errBadAccount
  SolanaM.require (← pubkeyEq (rr + ResetOff.curve) (AccountView.keyPtr curve)) errBadAccount
  let nonce ← loadU16 rr ResetOff.resetNonce
  let _ ← requireThreeSeedU16Pda resetRecord program resetRecordTag (AccountView.keyPtr curve) nonce
  let oldShares ← acc arr 3
  sameKey oldShares (rr + ResetOff.oldShareMint)
  let holderOldShares ← acc arr 4
  burnSource holderOldShares
  let resetEscrow ← acc arr 5
  let _ ← requireThreeSeedU16Pda resetEscrow program resetEscrowTag (AccountView.keyPtr curve) nonce
  let holderQuote ← acc arr 6
  plainUserQuote holderQuote (AccountView.keyPtr curve) program
  let quote ← acc arr 7
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) errBadAccount
  let tokProg ← acc arr 8
  requireTokenProgram tokProg
  let shares ← loadU64 data 1
  let remSup ← loadU64 rr ResetOff.remainingSupply
  let remRes ← loadU64 rr ResetOff.remainingReserve
  SolanaM.require (shares > 0 && shares <= remSup) errBadAmount
  let due ← if shares == remSup then pure remRes else mulDiv64 shares remRes remSup
  let escBefore ← balance resetEscrow
  let dstBefore ← balance holderQuote
  tokenBurn tokProg holderOldShares oldShares holder shares
  if due > 0 then
    storeU64 targs 0 quote
    storeU64 targs 8 due
    storeU64 targs 16 QUOTE_DECIMALS.toUInt64
    transferCheckedByCurve tokProg resetEscrow holderQuote curve targs
  SolanaM.require ((← balance resetEscrow) == (← checkedSub64 escBefore due)) errBadAccounting
  SolanaM.require ((← balance holderQuote) == (← checkedAdd64 dstBefore due)) errBadAccounting
  storeU64 rr ResetOff.remainingSupply (remSup - shares)
  storeU64 rr ResetOff.remainingReserve (remRes - due)

end Pre

abbrev handleOpen := Pre.openCurve
abbrev handleRelaunch := Pre.relaunch
abbrev handleBuy := Pre.buy
abbrev handleSell := Pre.sell
abbrev handleReopen := Pre.reopen
abbrev handleSweep := Pre.sweep
abbrev handleResetUnderfundedCurve := Pre.resetUnderfundedCurve
abbrev handleRefundResetHolder := Pre.refundResetHolder

end PerpUpG0002.Launch
