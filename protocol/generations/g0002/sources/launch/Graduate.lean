/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 2 Launch Graduate (op 6, 23 accounts), RefreshCapacity (op 19, 10 accounts),
  and ClearActiveMarket (op 20, 3 accounts).
  All @[noinline] helpers keep <= 5 explicit arguments for lean-svm@be6aa017.
-/
import LeanSVM
import PerpUpG0002.Launch.Terms
import PerpUpG0002.Launch.Common

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpG0002.Launch

/-- Output words: `inventory@0, coreMaxOi@8, fill@16, riskBase@24`. -/
@[noinline] def deriveGraduateCaps (target depth price : UInt64) (caps : Ptr) : SolanaM Unit := do
  let depthRisk ← mulDiv64 depth DEPTH_RISK_NUM DEPTH_RISK_DEN
  let coreOiNotional := min MAX_GRADUATION_OI_NOTIONAL (← mulDiv64 depthRisk OI_NUM OI_DEN)
  let coreMaxOi := min UPSTREAM_MAX_OI (← mulDiv64 coreOiNotional POS_SCALE price)
  SolanaM.require (coreMaxOi > 0) errCap
  SolanaM.require ((← mulDiv64Ceil coreMaxOi price POS_SCALE) <= MAX_GRADUATION_OI_NOTIONAL) errCap
  let riskBase := min target depthRisk
  let inventory ← mulDiv64 (riskBase / INVENTORY_DEN) POS_SCALE price
  let fill ← mulDiv64 (riskBase / FILL_DEN) POS_SCALE price
  SolanaM.require (fill > 0) errCap
  storeU64 caps 0 inventory
  storeU64 caps 8 coreMaxOi
  storeU64 caps 16 fill
  storeU64 caps 24 riskBase

@[noinline] def deriveCapacityCaps (riskBase price : UInt64) (out : Ptr) : SolanaM Unit := do
  let inventory ← mulDiv64 (riskBase / INVENTORY_DEN) POS_SCALE price
  let fill ← mulDiv64 (riskBase / FILL_DEN) POS_SCALE price
  SolanaM.require (fill > 0) errCap
  storeU64 out 0 inventory
  storeU64 out 8 fill

@[noinline] private def checkGradBindings (arr c program : Ptr) : SolanaM Unit := do
  let system ← acc arr 2
  SolanaM.require (← systemKey (AccountView.keyPtr system)) errBadAccount
  requireTokenProgram (← acc arr 3)
  requireCoreProgram (← acc arr 4)
  requireProgram (← acc arr 5) ADAPTER_PROGRAM_0 ADAPTER_PROGRAM_1 ADAPTER_PROGRAM_2 ADAPTER_PROGRAM_3
  requireProgram (← acc arr 6) MATCHER_PROGRAM_0 MATCHER_PROGRAM_1 MATCHER_PROGRAM_2 MATCHER_PROGRAM_3
  SolanaM.require (← quoteKey (AccountView.keyPtr (← acc arr 7))) errBadAccount
  sameKey (← acc arr 8) (c + CurveOff.escrow)
  sameKey (← acc arr 9) (c + CurveOff.shares)
  sameKey (← acc arr 19) (c + CurveOff.feeEscrow)
  let mintState ← acc arr 20
  let _ ← verifyPda mintState mintStateTag (c + CurveOff.mint) program
  SolanaM.require (← AccountView.isWritable mintState) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mintState) program) errBadAccount
  SolanaM.require ((← AccountView.dataLen mintState) == mintStateSize) errBadAccount
  let ms := AccountView.dataPtr mintState
  SolanaM.require ((← loadU64 ms 0) == mintStateMagic) errBadAccount
  SolanaM.require (← pubkeyEq (ms + MintStateOff.mint) (c + CurveOff.mint)) errBadAccount
  SolanaM.require ((← loadU16 ms MintStateOff.epoch) == (← loadU16 c CurveOff.epoch)) errBadAccount
  SolanaM.require ((← loadU8 ms MintStateOff.activeMarket) == 0) errPreviousActive

@[noinline] private def readGradCurve (arr program : Ptr) : SolanaM Ptr := do
  let payer ← acc arr 0
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.missingRequiredSignature
  let c ← curveData (← acc arr 1) program true
  SolanaM.require ((← loadU8 c CurveOff.phase) <= 1) errBadState
  SolanaM.require ((← loadU64 c CurveOff.reserve) == (← loadU64 c CurveOff.target)) errBadState
  checkGradBindings arr c program
  checkDex (← acc arr 10) (← acc arr 11)
  SolanaM.require ((← supply (← acc arr 9)) > 0) errNoHolders
  return c

@[noinline] private def checkGradEvidence (feed : AccountView) (c evidence : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let price ← checkFeedV2 feed c
  SolanaM.require (price >= GRADUATE_MIN_PRICE && price <= GRADUATE_MAX_PRICE) errBadPrice
  let d := AccountView.dataPtr feed
  readClock clock
  let now ← loadU64 clock 32
  let slot ← loadU64 clock 0
  let published ← loadU64 d 93
  SolanaM.require (freshTime now published ADAPTER_MAX_FEED_AGE_SECONDS) errStaleEvidence
  SolanaM.require ((← loadU64 d 125) <= slot) errStaleEvidence
  let signed ← loadU64 d 208
  SolanaM.require (signed <= slot && slot - signed <= EVIDENCE_MAX_AGE_SLOTS) errStaleEvidence
  let depth ← checkedAdd64 (← loadU64 d 216) (← loadU64 d 224)
  storeU64 evidence 0 price
  storeU64 evidence 8 depth
  storeU64 evidence 16 now
  let funds ← loadU64 c CurveOff.reserve
  deriveGraduateCaps funds depth price (evidence + 24)

@[noinline] private def checkGradAddresses (arr program addresses : Ptr) : SolanaM Unit := do
  let curve ← acc arr 1
  let key := AccountView.keyPtr curve
  let adapter ← acc arr 14
  let adapterProg ← acc arr 5
  storeU8 addresses 0 (← verifyPda (← acc arr 13) oracleTag (AccountView.keyPtr adapter) (AccountView.keyPtr adapterProg))
  storeU8 addresses 1 (← verifyPda (← acc arr 12) marketTag key program)
  storeU8 addresses 2 (← verifyPda adapter adapterTag key program)
  storeU8 addresses 3 (← verifyPda (← acc arr 15) portfolioTag key program)
  storeU8 addresses 4 (← requireThreeSeedU32Pda (← acc arr 16) program matcherTag key 0)
  storeU8 addresses 5 (← verifyPda (← acc arr 17) releaseTag key program)
  storeU8 addresses 6 (← derivePda rewardTag key program (addresses + 8))
  storeU8 addresses 7 (← verifyPda (← acc arr 21) depEscrowTag key program)
  storeU8 addresses 40 (← verifyPda (← acc arr 22) shareEscrowTag key program)

@[noinline] private def createGradAccounts (arr addresses : Ptr) : SolanaM Unit := do
  let mBuf ← stackAlloc 48
  let payer ← acc arr 0
  let curve ← acc arr 1
  let key := AccountView.keyPtr curve
  let sysProg ← acc arr 2
  let tokProg ← acc arr 3
  let core ← acc arr 4
  let adapterProg ← acc arr 5
  let matcherProg ← acc arr 6
  let quote ← acc arr 7
  let tokOwner := AccountView.keyPtr tokProg
  storeU64 mBuf 16 key
  -- market (464, core)
  storeU64 mBuf 0 (AccountView.keyPtr core)
  storeU32 mBuf 8 marketTag
  storeU8 mBuf 24 (← loadU8 addresses 1)
  createTwoSeed payer (← acc arr 12) sysProg mBuf 464
  -- adapter (312, adapterProg)
  storeU64 mBuf 0 (AccountView.keyPtr adapterProg)
  storeU32 mBuf 8 adapterTag
  storeU8 mBuf 24 (← loadU8 addresses 2)
  createTwoSeed payer (← acc arr 14) sysProg mBuf 312
  -- portfolio (976, core)
  storeU64 mBuf 0 (AccountView.keyPtr core)
  storeU32 mBuf 8 portfolioTag
  storeU8 mBuf 24 (← loadU8 addresses 3)
  createTwoSeed payer (← acc arr 15) sysProg mBuf 976
  -- matcherCtx v0 (1856, matcherProg)
  storeU64 mBuf 0 (AccountView.keyPtr matcherProg)
  storeU32 mBuf 8 matcherTag
  storeU32 mBuf 24 0
  storeU8 mBuf 32 (← loadU8 addresses 4)
  createThreeSeedU32 payer (← acc arr 16) sysProg mBuf 1856
  -- releaseEscrow (165, token, quote)
  let release ← acc arr 17
  storeU64 mBuf 0 tokOwner
  storeU32 mBuf 8 releaseTag
  storeU8 mBuf 24 (← loadU8 addresses 5)
  createTwoSeed payer release sysProg mBuf tokenSize
  tokenInitializeAccount3 tokProg release quote key
  -- depositEscrow (165, token, quote)
  let depEsc ← acc arr 21
  storeU32 mBuf 8 depEscrowTag
  storeU8 mBuf 24 (← loadU8 addresses 7)
  createTwoSeed payer depEsc sysProg mBuf tokenSize
  tokenInitializeAccount3 tokProg depEsc quote key
  -- shareEscrow (165, token, shares)
  let shEsc ← acc arr 22
  storeU32 mBuf 8 shareEscrowTag
  storeU8 mBuf 24 (← loadU8 addresses 40)
  createTwoSeed payer shEsc sysProg mBuf tokenSize
  tokenInitializeAccount3 tokProg shEsc (← acc arr 9) key

@[noinline] private def cpiCreateMarket (arr : Ptr) (price maxOi : UInt64) (reward : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 464
  let core ← acc arr 4
  let quote ← acc arr 7
  let dex ← acc arr 10
  let market ← acc arr 12
  let oracle ← acc arr 13
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  writeMeta metas dex 1 0
  writeMeta (metas + 16) market 1 0
  writeMeta (metas + 32) quote 0 0
  writeMeta (metas + 48) oracle 0 0
  writeAccountInfo infos dex
  writeAccountInfo (infos + 56) market
  writeAccountInfo (infos + 112) quote
  writeAccountInfo (infos + 168) oracle
  storeU8 data 0 2
  storeU64 data 1 price
  storeU64 data 9 MARKET_IM_BPS
  storeU64 data 17 MARKET_MM_BPS
  storeU64 data 25 MARKET_LIQ_FEE_BPS
  storeU64 data 33 MARKET_TRADE_FEE_BPS
  storeU64 data 41 MARKET_MAX_MOVE_BPS
  storeU64 data 49 maxOi
  storeU64 data 57 0
  storeU64 data 65 MARKET_MAX_STALENESS_SLOTS
  storeU64 data 73 MARKET_MIN_MM
  pubkeyCopy (data + 81) reward
  storeU64 data 113 MARKET_FUNDING_CFG
  writeInstruction buf (AccountView.keyPtr core) metas 4 data 121
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc

@[noinline] private def cpiInitAdapter (arr c : Ptr) (oracleBump adapterBump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 624
  let payer ← acc arr 0
  let curve ← acc arr 1
  let core ← acc arr 4
  let adapterProg ← acc arr 5
  let market ← acc arr 12
  let adapter ← acc arr 14
  let feed ← acc arr 18
  let metas := buf + 40
  let infos := buf + 120
  let data := buf + 400
  let s := buf + 464
  writeMeta metas adapter 1 1
  writeMeta (metas + 16) payer 0 0
  writeMeta (metas + 32) core 0 0
  writeMeta (metas + 48) market 0 0
  writeMeta (metas + 64) feed 0 0
  writeAccountInfo infos adapter
  writeAccountInfo (infos + 56) payer
  writeAccountInfo (infos + 112) core
  writeAccountInfo (infos + 168) market
  writeAccountInfo (infos + 224) feed
  storeU8 data 0 0
  storeU8 data 1 oracleBump
  storeU8 data 2 1
  storeU8 data 3 0
  storeU64 data 4 ADAPTER_MAX_FEED_AGE_SECONDS
  storeU64 data 12 ADAPTER_MAX_CONF_BPS
  storeU64 data 20 ADAPTER_FUNDING_BPS_PER_STEP
  pubkeyCopy (data + 28) (c + CurveOff.mint)
  seedStart s adapterTag (AccountView.keyPtr curve)
  storeU8 s 4 adapterBump
  let signers ← signer s 2
  writeInstruction buf (AccountView.keyPtr adapterProg) metas 5 data 60
  let rc ← sysInvokeSignedC buf infos 5 signers 1
  SolanaM.require (rc == 0) rc

/-- `ctxArgs` packs `[core, matcherProg, market, adapter, portfolio, ctx, feed, curve]` as 8 u64s,
    `params` packs `[marketId@0, maxInventory@8, maxFill@16, version@24, ctxBump@32]`. -/
@[noinline] def cpiInitMatcherV2 (accs c params : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 816
  let core ← acc accs 0
  let matcherProg ← acc accs 1
  let market ← acc accs 2
  let adapter ← acc accs 3
  let portfolio ← acc accs 4
  let ctx ← acc accs 5
  let feed ← acc accs 6
  let curve ← acc accs 7
  let marketId ← loadU64 params 0
  let maxInventory ← loadU64 params 8
  let maxFill ← loadU64 params 16
  let version ← loadU32 params 24
  let ctxBump ← loadU8 params 32
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  let s := buf + 632
  writeMeta metas ctx 1 1
  writeMeta (metas + 16) portfolio 0 0
  writeMeta (metas + 32) core 0 0
  writeMeta (metas + 48) feed 0 0
  writeMeta (metas + 64) market 0 0
  writeMeta (metas + 80) adapter 0 0
  writeAccountInfo infos ctx
  writeAccountInfo (infos + 56) portfolio
  writeAccountInfo (infos + 112) core
  writeAccountInfo (infos + 168) feed
  writeAccountInfo (infos + 224) market
  writeAccountInfo (infos + 280) adapter
  storeU8 data 0 0
  storeU8 data 1 MATCHER_PAUSED
  storeU8 data 2 1
  storeU8 data 3 0
  storeU64 data 4 MATCHER_BASE_SPREAD_BPS
  storeU64 data 12 MATCHER_REDUCE_SPREAD_BPS
  storeU64 data 20 MATCHER_MAX_SKEW_BPS
  storeU64 data 28 MATCHER_IMPACT_BPS
  storeU64 data 36 MATCHER_CONF_MULT_BPS
  storeU64 data 44 MATCHER_MAX_UTIL_BPS
  storeU16 data 52 MATCHER_CROSS_BETA_BPS
  storeU16 data 54 MATCHER_TOXIC_FLOW_MAX_BPS
  storeU16 data 56 MATCHER_BASIS_SURCHARGE_BPS
  storeU16 data 58 MATCHER_QUAD_IMPACT_BPS
  storeU16 data 60 MATCHER_VOL_MULT_BPS
  storeU16 data 62 MATCHER_EWMA_DECAY_SLOTS
  storeU8 data 64 1
  storeU8 data 65 1
  storeU8 data 66 MATCHER_CORR_GROUP
  storeU8 data 67 0
  storeU32 data 68 0
  storeU64 data 72 marketId
  storeU64 data 80 maxInventory
  storeU64 data 88 maxFill
  storeU64 data 96 MATCHER_MAX_FEED_AGE_SECONDS
  storeU64 data 104 MATCHER_MAX_CONF_BPS
  pubkeyCopy (data + 112) (c + CurveOff.mint)
  storeU64 data 144 MATCHER_COOLDOWN_SLOTS
  seedStart s matcherTag (AccountView.keyPtr curve)
  storeU32 s 168 version
  seedSlot s 2 (s + 168) 4
  storeU8 s 4 ctxBump
  let signers ← signer s 3
  writeInstruction buf (AccountView.keyPtr matcherProg) metas 6 data 152
  let rc ← sysInvokeSignedC buf infos 6 signers 1
  SolanaM.require (rc == 0) rc

/-- `accs` holds `[core@0, first@8, owner@16, last@24]`. -/
@[noinline] def cpiPortfolioBinding (accs c : Ptr) (opcode : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 400
  let core ← acc accs 0
  let first ← acc accs 1
  let owner ← acc accs 2
  let last ← acc accs 3
  let init := opcode == 5
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  writeMeta metas first (if init then 0 else 1) 0
  writeMeta (metas + 16) owner (if init then 1 else 0) (if init then 0 else 1)
  writeMeta (metas + 32) last 0 (if init then 1 else 0)
  writeAccountInfo infos first
  writeAccountInfo (infos + 56) owner
  writeAccountInfo (infos + 112) last
  storeU8 data 0 opcode
  writeInstruction buf (AccountView.keyPtr core) metas 3 data 1
  let seeds ← curveSigner (buf + 264) c
  let rc ← sysInvokeSignedC buf infos 3 seeds 1
  SolanaM.require (rc == 0) rc

/-- `accs` holds `[core@0, dex@8, target@16, curve@24, source@32, quote@40, vault@48, token@56]`. -/
@[noinline] private def cpiGradDeposit (accs c : Ptr) (opcode : UInt8) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 704
  let core ← acc accs 0
  let dex ← acc accs 1
  let target ← acc accs 2
  let curve ← acc accs 3
  let source ← acc accs 4
  let quote ← acc accs 5
  let vault ← acc accs 6
  let token ← acc accs 7
  let metas := buf + 40
  let infos := buf + 152
  let data := buf + 544
  writeMeta metas dex 1 0
  writeMeta (metas + 16) target 1 0
  writeMeta (metas + 32) curve 0 1
  writeMeta (metas + 48) source 1 0
  writeMeta (metas + 64) quote 0 0
  writeMeta (metas + 80) vault 1 0
  writeMeta (metas + 96) token 0 0
  writeAccountInfo infos dex
  writeAccountInfo (infos + 56) target
  writeAccountInfo (infos + 112) curve
  writeAccountInfo (infos + 168) source
  writeAccountInfo (infos + 224) quote
  writeAccountInfo (infos + 280) vault
  writeAccountInfo (infos + 336) token
  storeU8 data 0 opcode
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr core) metas 7 data 9
  let seeds ← curveSigner (buf + 560) c
  let rc ← sysInvokeSignedC buf infos 7 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def checkGradAccounting (arr addresses : Ptr) (funds bufferSeed : UInt64) : SolanaM Unit := do
  let escrow ← acc arr 8
  let portfolio := AccountView.dataPtr (← acc arr 15)
  let market := AccountView.dataPtr (← acc arr 12)
  let curve ← acc arr 1
  let matcher ← acc arr 16
  SolanaM.require ((← balance escrow) == 0) errBadAccounting
  SolanaM.require ((← loadU64 portfolio 88) == funds) errBadAccounting
  SolanaM.require (← pubkeyEq (portfolio + 56) (AccountView.keyPtr curve)) errBadAccounting
  SolanaM.require (← pubkeyEq (portfolio + 112) (AccountView.keyPtr matcher)) errBadAccounting
  SolanaM.require ((← loadU64 market 400) >= bufferSeed) errBadAccounting
  SolanaM.require (← pubkeyEq (market + 312) (addresses + 8)) errBadAccounting

@[noinline] private def commitGraduation (arr c evidence addresses : Ptr) (bufferSeed : UInt64) : SolanaM Unit := do
  let feed ← acc arr 18
  let ms := AccountView.dataPtr (← acc arr 20)
  storeU8 ms MintStateOff.activeMarket 1
  storeU8 c CurveOff.phase 2
  storeU8 c CurveOff.lotExp (← loadU8 (AccountView.dataPtr feed) 232)
  storeU8 c CurveOff.rewardBump (← loadU8 addresses 6)
  storeU64 c CurveOff.reserve 0
  storeU64 c CurveOff.frozenAt 0
  storeU64 c CurveOff.graduatedAt (← loadU64 evidence 16)
  pubkeyCopy (c + CurveOff.market) (AccountView.keyPtr (← acc arr 12))
  pubkeyCopy (c + CurveOff.portfolio) (AccountView.keyPtr (← acc arr 15))
  pubkeyCopy (c + CurveOff.matcherCtx) (AccountView.keyPtr (← acc arr 16))
  pubkeyCopy (c + CurveOff.releaseEscrow) (AccountView.keyPtr (← acc arr 17))
  pubkeyCopy (c + CurveOff.feed) (AccountView.keyPtr feed)
  storeU64 c CurveOff.marketId (← AccountView.readDataU64 (← acc arr 12) 8)
  storeU64 c CurveOff.migrationPrice (← loadU64 evidence 0)
  storeU64 c CurveOff.migrationDepth (← loadU64 evidence 8)
  storeU64 c CurveOff.bufferSeed bufferSeed
  storeU64 c CurveOff.lockedShares 0
  storeU64 c CurveOff.lockEpoch 0
  storeU32 c CurveOff.matcherVersion 0
  storeU64 c CurveOff.lastRiskBase (← loadU64 evidence 48)
  storeU64 c CurveOff.treasuryAccrued 0
  storeU64 c CurveOff.orphanEscrowed 0
  storeU64 c CurveOff.pendingDepositQuote 0
  storeU64 c CurveOff.pendingRedeemShares 0

/-- Opcode 6: Graduate (23 accounts, 1-byte data). -/
@[noinline] def handleGraduate (arr _data program : Ptr) : SolanaM Unit := do
  let scratch ← stackAlloc 128
  let cpiBuf ← stackAlloc 64
  let params ← stackAlloc 40
  let evidence := scratch
  let addresses := scratch + 56
  let c ← readGradCurve arr program
  checkGradEvidence (← acc arr 18) c evidence
  checkGradAddresses arr program addresses
  createGradAccounts arr addresses
  cpiCreateMarket arr (← loadU64 evidence 0) (← loadU64 evidence 32) (addresses + 8)
  let market ← acc arr 12
  let target ← loadU64 c CurveOff.target
  let bufferSeed ← mulDiv64 target BUFFER_SEED_BPS BPS
  let fee ← acc arr 19
  SolanaM.require ((← balance fee) >= bufferSeed) errBadAccounting
  -- DepositBuffer (op 24)
  storeU64 cpiBuf 0 (← acc arr 4)
  storeU64 cpiBuf 8 (← acc arr 10)
  storeU64 cpiBuf 16 market
  storeU64 cpiBuf 24 (← acc arr 1)
  storeU64 cpiBuf 32 fee
  storeU64 cpiBuf 40 (← acc arr 7)
  storeU64 cpiBuf 48 (← acc arr 11)
  storeU64 cpiBuf 56 (← acc arr 3)
  cpiGradDeposit cpiBuf c 24 bufferSeed
  cpiInitAdapter arr c (← loadU8 addresses 0) (← loadU8 addresses 2)
  let curve ← acc arr 1
  let portfolio ← acc arr 15
  -- InitPortfolio (op 5)
  storeU64 cpiBuf 0 (← acc arr 4)
  storeU64 cpiBuf 8 (← acc arr 10)
  storeU64 cpiBuf 16 portfolio
  storeU64 cpiBuf 24 curve
  cpiPortfolioBinding cpiBuf c 5
  -- DepositCollateral (op 6)
  let escrow ← acc arr 8
  let funds ← balance escrow
  SolanaM.require (funds >= target) errBadAccounting
  storeU64 cpiBuf 0 (← acc arr 4)
  storeU64 cpiBuf 8 (← acc arr 10)
  storeU64 cpiBuf 16 portfolio
  storeU64 cpiBuf 24 curve
  storeU64 cpiBuf 32 escrow
  storeU64 cpiBuf 40 (← acc arr 7)
  storeU64 cpiBuf 48 (← acc arr 11)
  storeU64 cpiBuf 56 (← acc arr 3)
  cpiGradDeposit cpiBuf c 6 funds
  -- InitOracleAmm (version 0)
  let marketId ← AccountView.readDataU64 market 8
  storeU64 cpiBuf 0 (← acc arr 4)
  storeU64 cpiBuf 8 (← acc arr 6)
  storeU64 cpiBuf 16 market
  storeU64 cpiBuf 24 (← acc arr 14)
  storeU64 cpiBuf 32 portfolio
  storeU64 cpiBuf 40 (← acc arr 16)
  storeU64 cpiBuf 48 (← acc arr 18)
  storeU64 cpiBuf 56 curve
  storeU64 params 0 marketId
  storeU64 params 8 (← loadU64 evidence 24)
  storeU64 params 16 (← loadU64 evidence 40)
  storeU32 params 24 0
  storeU8 params 32 (← loadU8 addresses 4)
  cpiInitMatcherV2 cpiBuf c params
  -- SetPortfolioMatcher (op 22)
  storeU64 cpiBuf 0 (← acc arr 4)
  storeU64 cpiBuf 8 portfolio
  storeU64 cpiBuf 16 curve
  storeU64 cpiBuf 24 (← acc arr 16)
  cpiPortfolioBinding cpiBuf c 22
  checkGradAccounting arr addresses funds bufferSeed
  commitGraduation arr c evidence addresses bufferSeed

@[inline] private def positionedBit (header : UInt64) : UInt64 :=
  (((header &&& 0xff) + 0xff) >>> 8) &&& (((header >>> 8) + 0xff) >>> 8)

@[noinline] def portfolioHasPosition (p : Ptr) : SolanaM UInt64 := do
  let a := p + 144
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

/-- Opcode 19: permissionless RefreshCapacity when pool is flat (10 accounts, 1-byte data).
    Accounts: [0:payer, 1:curve, 2:market, 3:portfolio, 4:adapter, 5:feed,
               6:newMatcherCtx, 7:coreProg, 8:matcherProg, 9:sysProg]. -/
@[noinline] def handleRefreshCapacity (arr _data program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let mBuf ← stackAlloc 48
  let caps ← stackAlloc 16
  let cpiBuf ← stackAlloc 64
  let params ← stackAlloc 40
  let payer ← acc arr 0
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program true
  SolanaM.require ((← loadU8 c CurveOff.phase) == 2) errBadState
  let market ← acc arr 2
  let portfolio ← acc arr 3
  let adapter ← acc arr 4
  let feed ← acc arr 5
  let newCtx ← acc arr 6
  let coreProg ← acc arr 7
  let matcherProg ← acc arr 8
  let sysProg ← acc arr 9
  sameKey market (c + CurveOff.market)
  sameKey portfolio (c + CurveOff.portfolio)
  sameKey feed (c + CurveOff.feed)
  let _ ← verifyPda adapter adapterTag (AccountView.keyPtr curve) program
  requireCoreProgram coreProg
  requireProgram matcherProg MATCHER_PROGRAM_0 MATCHER_PROGRAM_1 MATCHER_PROGRAM_2 MATCHER_PROGRAM_3
  SolanaM.require (← systemKey (AccountView.keyPtr sysProg)) errBadAccount
  SolanaM.require (← liveMarket market) errBadState
  SolanaM.require ((← loadU8 (AccountView.dataPtr market) 4) == 0) errBadState
  corePortfolio portfolio
  let p := AccountView.dataPtr portfolio
  SolanaM.require (← pubkeyEq (p + 56) (AccountView.keyPtr curve)) errBadAccount
  SolanaM.require ((← portfolioHasPosition p) == 0) errBadState
  let price ← checkFeedV2Grad feed c
  let d := AccountView.dataPtr feed
  readClock clock
  let now ← loadU64 clock 32
  let slot ← loadU64 clock 0
  SolanaM.require (freshTime now (← loadU64 d 93) ADAPTER_MAX_FEED_AGE_SECONDS) errStaleEvidence
  SolanaM.require ((← loadU64 d 125) <= slot) errStaleEvidence
  let signed ← loadU64 d 208
  SolanaM.require (signed <= slot && slot - signed <= EVIDENCE_MAX_AGE_SLOTS) errStaleEvidence
  let newDepth ← checkedAdd64 (← loadU64 d 216) (← loadU64 d 224)
  let poolEquity ← checkedAdd64 (← loadU64 p 88) (← loadU64 p 16)
  let depthRisk ← mulDiv64 newDepth DEPTH_RISK_NUM DEPTH_RISK_DEN
  let newRiskBase := min poolEquity depthRisk
  SolanaM.require (newRiskBase > 0) errCap
  let lastRiskBase ← loadU64 c CurveOff.lastRiskBase
  let diff := max newRiskBase lastRiskBase - min newRiskBase lastRiskBase
  let minDelta ← mulDiv64 lastRiskBase CAPACITY_REFRESH_MIN_DELTA_BPS BPS
  SolanaM.require (diff >= minDelta) errCapacityUnchanged
  deriveCapacityCaps newRiskBase price caps
  let ver ← loadU32 c CurveOff.matcherVersion
  SolanaM.require (ver < 0xffffffff) errBadState
  let nextVer := ver + 1
  let ctxBump ← requireThreeSeedU32Pda newCtx program matcherTag (AccountView.keyPtr curve) nextVer
  storeU64 mBuf 0 (AccountView.keyPtr matcherProg)
  storeU32 mBuf 8 matcherTag
  storeU64 mBuf 16 (AccountView.keyPtr curve)
  storeU32 mBuf 24 nextVer
  storeU8 mBuf 32 ctxBump
  createThreeSeedU32 payer newCtx sysProg mBuf 1856
  storeU64 cpiBuf 0 coreProg
  storeU64 cpiBuf 8 matcherProg
  storeU64 cpiBuf 16 market
  storeU64 cpiBuf 24 adapter
  storeU64 cpiBuf 32 portfolio
  storeU64 cpiBuf 40 newCtx
  storeU64 cpiBuf 48 feed
  storeU64 cpiBuf 56 curve
  storeU64 params 0 (← loadU64 c CurveOff.marketId)
  storeU64 params 8 (← loadU64 caps 0)
  storeU64 params 16 (← loadU64 caps 8)
  storeU32 params 24 nextVer
  storeU8 params 32 ctxBump
  cpiInitMatcherV2 cpiBuf c params
  storeU64 cpiBuf 0 coreProg
  storeU64 cpiBuf 8 portfolio
  storeU64 cpiBuf 16 curve
  storeU64 cpiBuf 24 newCtx
  cpiPortfolioBinding cpiBuf c 22
  SolanaM.require (← pubkeyEq (p + 112) (AccountView.keyPtr newCtx)) errBadAccounting
  storeU32 c CurveOff.matcherVersion nextVer
  storeU64 c CurveOff.lastRiskBase newRiskBase
  storeU64 c CurveOff.migrationDepth newDepth
  pubkeyCopy (c + CurveOff.matcherCtx) (AccountView.keyPtr newCtx)

/-- Opcode 20: permissionless ClearActiveMarket once graduated market is resolved/closed (3 accounts, 1B).
    Accounts: [0:mintState(W), 1:curve, 2:market]. -/
@[noinline] def handleClearActiveMarket (arr _data program : Ptr) : SolanaM Unit := do
  let mintState ← acc arr 0
  let curve ← acc arr 1
  let market ← acc arr 2
  let c ← curveData curve program false
  SolanaM.require ((← loadU8 c CurveOff.phase) == 2) errBadState
  sameKey market (c + CurveOff.market)
  requirePriorMarket market
  let _ ← verifyPda mintState mintStateTag (c + CurveOff.mint) program
  SolanaM.require (← AccountView.isWritable mintState) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mintState) program) errBadAccount
  SolanaM.require ((← AccountView.dataLen mintState) == mintStateSize) errBadAccount
  let ms := AccountView.dataPtr mintState
  SolanaM.require ((← loadU64 ms 0) == mintStateMagic) errBadAccount
  SolanaM.require (← pubkeyEq (ms + MintStateOff.mint) (c + CurveOff.mint)) errBadAccount
  SolanaM.require ((← loadU16 ms MintStateOff.epoch) == (← loadU16 c CurveOff.epoch)) errBadAccount
  storeU8 ms MintStateOff.activeMarket 0

end PerpUpG0002.Launch
