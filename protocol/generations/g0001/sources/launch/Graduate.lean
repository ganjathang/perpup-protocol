/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 1 Launch Graduate, opcode 6 (SPEC §16, CPI §17).
-/
import LeanSVM
import PerpUpGen1.Launch.Terms

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpGen1.Launch

private abbrev stateError : UInt64 := 900
private abbrev accountError : UInt64 := 901
private abbrev accountingError : UInt64 := 904
private abbrev evidenceError : UInt64 := 905
private abbrev freshnessError : UInt64 := 906
private abbrev capError : UInt64 := 915

private abbrev marketTag : UInt32 := 0x746b726d
private abbrev adapterTag : UInt32 := 0x74706461
private abbrev portfolioTag : UInt32 := 0x5f6c6670
private abbrev matcherTag : UInt32 := 0x7874636d
private abbrev releaseTag : UInt32 := 0x63736572
private abbrev oracleTag : UInt32 := 0x6361726f
private abbrev unsignedTimeLimit : UInt64 := 0x8000000000000000

@[inline] private def account (arr : Ptr) (index : UInt64) : SolanaM AccountView :=
  loadU64 arr (index * 8)

@[noinline] private def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

@[inline] private def tokenKey (p : Ptr) : SolanaM Bool :=
  keyIs p TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

@[inline] private def quoteKey (p : Ptr) : SolanaM Bool :=
  keyIs p QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3

@[inline] private def coreKey (p : Ptr) : SolanaM Bool :=
  keyIs p CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3

@[inline] private def systemKey (p : Ptr) : SolanaM Bool := keyIs p 0 0 0 0

@[inline] private def sameKey (a : AccountView) (key : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a) key) accountError

@[noinline] private def requireProgram (a : AccountView) (p0 p1 p2 p3 : UInt64) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr a) p0 p1 p2 p3) accountError
  SolanaM.require (← AccountView.isExecutable a) accountError

@[noinline] private def checkBindings (arr c : Ptr) : SolanaM Unit := do
  let system ← account arr 2
  SolanaM.require (← systemKey (AccountView.keyPtr system)) accountError
  requireProgram (← account arr 3) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3
  requireProgram (← account arr 4) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3
  requireProgram (← account arr 5) ADAPTER_PROGRAM_0 ADAPTER_PROGRAM_1 ADAPTER_PROGRAM_2 ADAPTER_PROGRAM_3
  requireProgram (← account arr 6) MATCHER_PROGRAM_0 MATCHER_PROGRAM_1 MATCHER_PROGRAM_2 MATCHER_PROGRAM_3
  let quote ← account arr 7
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) accountError
  sameKey (← account arr 8) (c + 80)
  sameKey (← account arr 9) (c + 48)
  sameKey (← account arr 19) (c + 112)

@[noinline] private def checkDex (dex vault : AccountView) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr dex) DEX_0 DEX_1 DEX_2 DEX_3) accountError
  SolanaM.require (← coreKey (AccountView.ownerPtr dex)) accountError
  SolanaM.require ((← AccountView.dataLen dex) == 136) accountError
  let d := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 d 0) == 0x58454450) accountError -- PDEX
  SolanaM.require (← quoteKey (d + 8)) accountError
  SolanaM.require ((← loadU8 d 6) == QUOTE_DECIMALS) accountError
  sameKey vault (d + 40)
  SolanaM.require (← tokenKey (AccountView.ownerPtr vault)) accountError
  SolanaM.require ((← AccountView.dataLen vault) == 165) accountError
  let v := AccountView.dataPtr vault
  SolanaM.require (← quoteKey v) accountError
  SolanaM.require ((← loadU8 v 108) == 1) accountError
  SolanaM.require ((← loadU32 v 72) == 0) accountError
  SolanaM.require ((← loadU32 v 129) == 0) accountError
  sameKey vault (v + 32)

@[noinline] private def readCurve (arr program : Ptr) : SolanaM Ptr := do
  let payer ← account arr 0
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.missingRequiredSignature
  let curve ← account arr 1
  SolanaM.require (← AccountView.isWritable curve) accountError
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) program) accountError
  SolanaM.require ((← AccountView.dataLen curve) == 408) accountError
  let c := AccountView.dataPtr curve
  SolanaM.require ((← loadU64 c 0) == 0x3345565255435550) accountError
  SolanaM.require ((← loadU8 c 8) <= 1) stateError
  SolanaM.require ((← loadU64 c 168) == (← loadU64 c 144)) stateError
  checkBindings arr c
  checkDex (← account arr 10) (← account arr 11)
  let mint ← account arr 9
  SolanaM.require ((← AccountView.readDataU64 mint 36) > 0) 913
  return c

/-- Freshness is inclusive at the three declared boundaries and rejects negative unix times. -/
def graduateFreshTime (now published : UInt64) : Bool :=
  now < unsignedTimeLimit && published < unsignedTimeLimit &&
    (if published > now then published - now <= MAX_CLOCK_SKEW_SECONDS
     else now - published <= ADAPTER_MAX_FEED_AGE_SECONDS)

/-- Output words are inventory, open interest and per-fill quantity, in that order. -/
@[noinline] def deriveGraduateCaps (target depth price : UInt64) (caps : Ptr) : SolanaM Unit := do
  let risk := min target (← mulDiv64 depth DEPTH_RISK_NUM DEPTH_RISK_DEN)
  let inventory ← mulDiv64 (risk / INVENTORY_DEN) POS_SCALE price
  let oiNotional ← mulDiv64 risk OI_NUM OI_DEN
  let oi ← mulDiv64 oiNotional POS_SCALE price
  let fill ← mulDiv64 (risk / FILL_DEN) POS_SCALE price
  SolanaM.require (fill > 0) capError
  SolanaM.require (oi <= UPSTREAM_MAX_OI) capError
  SolanaM.require ((← mulDiv64Ceil oi price POS_SCALE) <= MAX_GRADUATION_OI_NOTIONAL) capError
  storeU64 caps 0 inventory
  storeU64 caps 8 oi
  storeU64 caps 16 fill

@[noinline] private def checkEvidence (feed : AccountView) (c evidence : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr feed) FEED_PROGRAM_0 FEED_PROGRAM_1 FEED_PROGRAM_2 FEED_PROGRAM_3) evidenceError
  SolanaM.require ((← AccountView.dataLen feed) == 240) evidenceError
  let d := AccountView.dataPtr feed
  SolanaM.require ((← loadU64 d 0) == 0xcdf47e9d6323f122) evidenceError
  SolanaM.require ((← loadU8 d 40) == 1) evidenceError
  SolanaM.require ((← loadU32 d 89) == 0xfffffffa) evidenceError
  SolanaM.require (← pubkeyEq (d + 41) (c + 16)) evidenceError
  let price ← loadU64 d 73
  SolanaM.require (price > 0 && price <= MAX_PRICE) evidenceError
  SolanaM.require (price >= GRADUATE_MIN_PRICE && price <= GRADUATE_MAX_PRICE) 914
  let confidence ← loadU64 d 81
  SolanaM.require (confidence <= (← mulDiv64 price MAX_CONF_BPS BPS)) evidenceError
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  let now ← loadU64 clock 32
  let slot ← loadU64 clock 0
  let published ← loadU64 d 93
  SolanaM.require (graduateFreshTime now published) freshnessError
  SolanaM.require ((← loadU64 d 125) <= slot) freshnessError
  let signed ← loadU64 d 208
  SolanaM.require (signed <= slot && slot - signed <= EVIDENCE_MAX_AGE_SLOTS) freshnessError
  let depth ← checkedAdd64 (← loadU64 d 216) (← loadU64 d 224)
  storeU64 evidence 0 price
  storeU64 evidence 8 depth
  storeU64 evidence 16 now
  deriveGraduateCaps (← loadU64 c 144) depth price (evidence + 24)

@[noinline] private def derivePda (tag : UInt32) (key program output : Ptr) : SolanaM UInt8 := do
  let seeds ← stackAlloc 48
  storeU32 seeds 0 tag
  storeU64 seeds 8 seeds
  storeU64 seeds 16 4
  storeU64 seeds 24 key
  storeU64 seeds 32 32
  let rc ← sysTryFindProgramAddress (seeds + 8) 2 program output (seeds + 40)
  SolanaM.require (rc == 0) accountError
  loadU8 seeds 40

@[noinline] private def verifyPda (a : AccountView) (tag : UInt32) (key program : Ptr) : SolanaM UInt8 := do
  let p ← stackAlloc 32
  let bump ← derivePda tag key program p
  sameKey a p
  return bump

-- Check every address before the first account creation. The last 32 bytes hold the reward key.
@[noinline] private def checkAddresses (arr program addresses : Ptr) : SolanaM Unit := do
  let curve ← account arr 1
  let key := AccountView.keyPtr curve
  let adapter ← account arr 14
  let adapterProgram ← account arr 5
  let oracleBump ← verifyPda (← account arr 13) oracleTag (AccountView.keyPtr adapter) (AccountView.keyPtr adapterProgram)
  storeU8 addresses 0 oracleBump
  storeU8 addresses 1 (← verifyPda (← account arr 12) marketTag key program)
  storeU8 addresses 2 (← verifyPda adapter adapterTag key program)
  storeU8 addresses 3 (← verifyPda (← account arr 15) portfolioTag key program)
  storeU8 addresses 4 (← verifyPda (← account arr 16) matcherTag key program)
  storeU8 addresses 5 (← verifyPda (← account arr 17) releaseTag key program)
  storeU8 addresses 6 (← derivePda 0x64727772 key program (addresses + 8)) -- rwrd

@[noinline] private def rentMinimum (size : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← sysGetRent buf
  SolanaM.require (rc == 0) rc
  let factor ← loadU64 buf 8
  SolanaM.require (factor == 0x3ff0000000000000 || factor == 0x4000000000000000) accountError
  let bytes := size + 128
  mulDiv64 (← loadU64 buf 0) (if factor == 0x4000000000000000 then bytes * 2 else bytes) 1

@[noinline] private def createPda (payer target system : AccountView) (owner : Ptr) (size : UInt64)
    (tag : UInt32) (key : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen target) == 0) stateError
  SolanaM.require (← systemKey (AccountView.ownerPtr target)) stateError
  SolanaM.require (← AccountView.isWritable target) accountError
  let need ← rentMinimum size
  let held ← AccountView.lamports target
  if held < need then
    systemTransfer system payer target (need - held)
    systemAllocateSigned system target size tag key bump
  else
    systemAllocateSigned system target size tag key bump
  systemAssignSigned system target owner tag key bump

@[noinline] private def createAccounts (arr addresses : Ptr) : SolanaM Unit := do
  let payer ← account arr 0
  let curve ← account arr 1
  let key := AccountView.keyPtr curve
  let system ← account arr 2
  let token ← account arr 3
  let core ← account arr 4
  let adapterProgram ← account arr 5
  let matcherProgram ← account arr 6
  let release ← account arr 17
  createPda payer (← account arr 12) system (AccountView.keyPtr core) 464 marketTag key (← loadU8 addresses 1)
  createPda payer (← account arr 14) system (AccountView.keyPtr adapterProgram) 312 adapterTag key (← loadU8 addresses 2)
  createPda payer (← account arr 15) system (AccountView.keyPtr core) 976 portfolioTag key (← loadU8 addresses 3)
  createPda payer (← account arr 16) system (AccountView.keyPtr matcherProgram) 1856 matcherTag key (← loadU8 addresses 4)
  createPda payer release system (AccountView.keyPtr token) 165 releaseTag key (← loadU8 addresses 5)
  tokenInitializeAccount3 token release (← account arr 7) key

/-- Signer seeds [curv, mint, epoch LE, bump] from the typed curve fields. -/
@[inline] private def curveSigner (s c : Ptr) : SolanaM Ptr := do
  storeU32 s 0 0x76727563
  storeU8 s 4 (← loadU8 c 9)
  storeU64 s 8 s
  storeU64 s 16 4
  storeU64 s 24 (c + 16)
  storeU64 s 32 32
  storeU64 s 40 (c + 12)
  storeU64 s 48 2
  storeU64 s 56 (s + 4)
  storeU64 s 64 1
  storeU64 s 72 (s + 8)
  storeU64 s 80 4
  return s + 72

/-- Core op 2 CreateMarket (Core/SimpleOps.lean:67): dex, market, quote mint, oracle authority; 121 bytes. -/
@[noinline] private def cpiCreateMarket (arr : Ptr) (price maxOi : UInt64) (reward : Ptr) : SolanaM Unit := do
  let core ← account arr 4
  let quote ← account arr 7
  let dex ← account arr 10
  let market ← account arr 12
  let oracle ← account arr 13
  let buf ← stackAlloc 464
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

/-- Adapter op 0 InitAdapter (OracleAdapter.lean:545): adapter state (W,S), admin (unused, the payer), Core,
    market, feed; PythV2 feed pinned to `feed_id` = mint. 60 bytes. -/
@[noinline] private def cpiInitAdapter (arr c : Ptr) (oracleBump adapterBump : UInt8) : SolanaM Unit := do
  let payer ← account arr 0
  let curve ← account arr 1
  let core ← account arr 4
  let adapterProg ← account arr 5
  let market ← account arr 12
  let adapter ← account arr 14
  let feed ← account arr 18
  let buf ← stackAlloc 544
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
  pubkeyCopy (data + 28) (c + 16)
  let signer ← writePdaSigner3 s adapterTag (AccountView.keyPtr curve) adapterBump
  writeInstruction buf (AccountView.keyPtr adapterProg) metas 5 data 60
  let rc ← sysInvokeSignedC buf infos 5 signer 1
  SolanaM.require (rc == 0) rc

@[noinline] private def cpiInitMatcher (arr c : Ptr) (marketId maxInventory maxFill : UInt64) (ctxBump : UInt8) :
    SolanaM Unit := do
  let curve ← account arr 1
  let core ← account arr 4
  let matcherProg ← account arr 6
  let market ← account arr 12
  let adapter ← account arr 14
  let portfolio ← account arr 15
  let ctx ← account arr 16
  let feed ← account arr 18
  let buf ← stackAlloc 704
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  let s := buf + 624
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
  storeU8 data 3 0
  storeU8 data 67 0
  storeU32 data 68 0
  storeU8 data 2 1
  storeU64 data 4 MATCHER_BASE_SPREAD_BPS
  storeU64 data 12 MATCHER_REDUCE_SPREAD_BPS
  storeU64 data 20 MATCHER_MAX_SKEW_BPS
  storeU64 data 28 MATCHER_IMPACT_BPS
  storeU64 data 36 MATCHER_CONF_MULT_BPS
  storeU64 data 44 MATCHER_MAX_UTIL_BPS
  storeU8 data 1 MATCHER_PAUSED
  storeU16 data 52 MATCHER_CROSS_BETA_BPS
  storeU16 data 54 MATCHER_TOXIC_FLOW_MAX_BPS
  storeU16 data 56 MATCHER_BASIS_SURCHARGE_BPS
  storeU16 data 58 MATCHER_QUAD_IMPACT_BPS
  storeU16 data 60 MATCHER_VOL_MULT_BPS
  storeU16 data 62 MATCHER_EWMA_DECAY_SLOTS
  storeU8 data 66 MATCHER_CORR_GROUP
  storeU8 data 64 1
  storeU8 data 65 1
  storeU64 data 72 marketId
  storeU64 data 80 maxInventory
  storeU64 data 88 maxFill
  storeU64 data 96 MATCHER_MAX_FEED_AGE_SECONDS
  storeU64 data 104 MATCHER_MAX_CONF_BPS
  pubkeyCopy (data + 112) (c + 16)
  let signer ← writePdaSigner3 s matcherTag (AccountView.keyPtr curve) ctxBump
  storeU64 data 144 MATCHER_COOLDOWN_SLOTS
  writeInstruction buf (AccountView.keyPtr matcherProg) metas 6 data 152
  let rc ← sysInvokeSignedC buf infos 6 signer 1
  SolanaM.require (rc == 0) rc

/-- Core InitPortfolio and SetPortfolioMatcher have three accounts and the same curve signer. -/
@[noinline] private def cpiPortfolioBinding (arr c : Ptr) (opcode : UInt8) (first owner last : AccountView)
    (firstWritable lastWritable : UInt8) : SolanaM Unit := do
  let core ← account arr 4
  let buf ← stackAlloc 352
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  -- InitPortfolio signs with its last account. SetPortfolioMatcher signs with its second account.
  let init := opcode == 5
  writeMeta metas first firstWritable 0
  writeMeta (metas + 16) owner (if init then 1 else 0) (if init then 0 else 1)
  writeMeta (metas + 32) last lastWritable (if init then 1 else 0)
  writeAccountInfo infos first
  writeAccountInfo (infos + 56) owner
  writeAccountInfo (infos + 112) last
  storeU8 data 0 opcode
  writeInstruction buf (AccountView.keyPtr core) metas 3 data 1
  let seeds ← curveSigner (buf + 264) c
  let rc ← sysInvokeSignedC buf infos 3 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core DepositBuffer and DepositCollateral differ in target, source and opcode only. -/
@[noinline] private def cpiDeposit (arr c : Ptr) (target source : AccountView) (opcode : UInt8)
    (amount : UInt64) : SolanaM Unit := do
  let core ← account arr 4
  let dex ← account arr 10
  let curve ← account arr 1
  let quote ← account arr 7
  let vault ← account arr 11
  let token ← account arr 3
  let buf ← stackAlloc 656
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

@[noinline] private def checkAccounting (arr addresses : Ptr) (funds bufferSeed : UInt64) : SolanaM Unit := do
  let escrow ← account arr 8
  let portfolio := AccountView.dataPtr (← account arr 15)
  let market := AccountView.dataPtr (← account arr 12)
  let curve ← account arr 1
  let matcher ← account arr 16
  SolanaM.require ((← AccountView.readDataU64 escrow 64) == 0) accountingError
  SolanaM.require ((← loadU64 portfolio 88) == funds) accountingError
  SolanaM.require (← pubkeyEq (portfolio + 56) (AccountView.keyPtr curve)) accountingError
  SolanaM.require (← pubkeyEq (portfolio + 112) (AccountView.keyPtr matcher)) accountingError
  SolanaM.require ((← loadU64 market 400) >= bufferSeed) accountingError
  SolanaM.require (← pubkeyEq (market + 312) (addresses + 8)) accountingError

@[noinline] private def commitGraduation (arr c evidence addresses : Ptr) (bufferSeed : UInt64) : SolanaM Unit := do
  let feed ← account arr 18
  storeU8 c 8 2
  storeU8 c 14 (← loadU8 (AccountView.dataPtr feed) 232)
  storeU8 c 15 (← loadU8 addresses 6)
  storeU64 c 168 0
  storeU64 c 176 0
  storeU64 c 184 (← loadU64 evidence 16)
  pubkeyCopy (c + 192) (AccountView.keyPtr (← account arr 12))
  pubkeyCopy (c + 224) (AccountView.keyPtr (← account arr 15))
  pubkeyCopy (c + 256) (AccountView.keyPtr (← account arr 16))
  pubkeyCopy (c + 288) (AccountView.keyPtr (← account arr 17))
  pubkeyCopy (c + 320) (AccountView.keyPtr feed)
  storeU64 c 352 (← AccountView.readDataU64 (← account arr 12) 8)
  storeU64 c 360 (← loadU64 evidence 0)
  storeU64 c 368 (← loadU64 evidence 8)
  storeU64 c 376 bufferSeed
  storeU64 c 392 0
  storeU64 c 400 0

/-- The dispatcher checks 20 accounts, the one-byte instruction and duplicate markers. -/
@[noinline] def handleGraduate (arr _data program : Ptr) : SolanaM Unit := do
  let c ← readCurve arr program
  let scratch ← stackAlloc 88
  let evidence := scratch
  let addresses := scratch + 48
  checkEvidence (← account arr 18) c evidence
  checkAddresses arr program addresses
  createAccounts arr addresses
  cpiCreateMarket arr (← loadU64 evidence 0) (← loadU64 evidence 32) (addresses + 8)
  let market ← account arr 12
  let target ← loadU64 c 144
  let bufferSeed ← mulDiv64 target BUFFER_SEED_BPS BPS
  let fee ← account arr 19
  SolanaM.require ((← AccountView.readDataU64 fee 64) >= bufferSeed) accountingError
  cpiDeposit arr c market fee 24 bufferSeed
  cpiInitAdapter arr c (← loadU8 addresses 0) (← loadU8 addresses 2)
  let curve ← account arr 1
  let portfolio ← account arr 15
  cpiPortfolioBinding arr c 5 (← account arr 10) portfolio curve 0 0
  let escrow ← account arr 8
  let funds ← AccountView.readDataU64 escrow 64
  SolanaM.require (funds >= target) accountingError
  cpiDeposit arr c portfolio escrow 6 funds
  let marketId ← AccountView.readDataU64 market 8
  cpiInitMatcher arr c marketId (← loadU64 evidence 24) (← loadU64 evidence 40) (← loadU8 addresses 4)
  cpiPortfolioBinding arr c 22 portfolio curve (← account arr 16) 1 0
  checkAccounting arr addresses funds bufferSeed
  commitGraduation arr c evidence addresses bufferSeed

end PerpUpGen1.Launch
