/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Generation 2 Launch: forward-priced LP requests, positioned SettleLocked,
  rent-refunding CollectLocked, order-independent fee split, frozen-treasury
  resilience, underfunded curve resets, dynamic capacity refresh and single
  active-market lock.
  All @[noinline] helpers keep <= 5 explicit arguments for lean-svm@be6aa017.
-/
import LeanSVM
import PerpUpG0002.Launch.Accounts
import PerpUpG0002.Launch.AssertPosition
import PerpUpG0002.Launch.Common
import PerpUpG0002.Launch.Graduate
import PerpUpG0002.Launch.PoolMath
import PerpUpG0002.Launch.Pre
import PerpUpG0002.Launch.Terms

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpG0002.Launch

/-! ### Core CPI helpers (all <= 5 args, curve-signed) -/

/-- `pool` layout: [0:curve, 1:shares, 2:market, 3:portfolio, 4:feed, 5:reward,
                    6:feeEscrow, 7:dex, 8:vault, 9:quote, 10:tokProg, 11:coreProg]. -/
@[noinline] private def depositCurve (pool : Ptr) (source : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 704
  let core ← acc pool 11
  let dex ← acc pool 7
  let portfolio ← acc pool 3
  let authority ← acc pool 0
  let quote ← acc pool 9
  let vault ← acc pool 8
  let token ← acc pool 10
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

@[noinline] private def withdrawFlat (pool : Ptr) (dest : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 688
  let core ← acc pool 11
  let dex ← acc pool 7
  let portfolio ← acc pool 3
  let authority ← acc pool 0
  let quote ← acc pool 9
  let vault ← acc pool 8
  let token ← acc pool 10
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

@[noinline] private def withdrawPosition (pool : Ptr) (dest : AccountView) (c : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 760
  let core ← acc pool 11
  let dex ← acc pool 7
  let portfolio ← acc pool 3
  let authority ← acc pool 0
  let quote ← acc pool 9
  let vault ← acc pool 8
  let token ← acc pool 10
  let market ← acc pool 2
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

@[noinline] private def withdrawPool (pool : Ptr) (dest : AccountView) (c : Ptr) (amount : UInt64)
    (positioned : Bool) : SolanaM Unit := do
  if positioned then withdrawPosition pool dest c amount
  else withdrawFlat pool dest c amount

/-- `feeArr` layout: [0:reward, 1:feeEscrow, 2:dex, 3:vault, 4:quote, 5:tokProg, 6:coreProg]. -/
@[noinline] private def claimRewardPool (feeArr : Ptr) (curve market : AccountView)
    (bump : UInt8) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 704
  let reward ← acc feeArr 0
  let dest ← acc feeArr 1
  let dex ← acc feeArr 2
  let vault ← acc feeArr 3
  let quote ← acc feeArr 4
  let token ← acc feeArr 5
  let core ← acc feeArr 6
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

/-! ### Pool validation, fees and NAV -/

@[noinline] private def checkReward (reward curve : AccountView) (c program : Ptr) : SolanaM Unit := do
  let s ← stackAlloc 96
  storeU32 s 0 rewardTag
  storeU64 s 8 s
  storeU64 s 16 4
  storeU64 s 24 (AccountView.keyPtr curve)
  storeU64 s 32 32
  let rc ← sysTryFindProgramAddress (s + 8) 2 program (s + 40) (s + 72)
  SolanaM.require (rc == 0) errBadAccount
  SolanaM.require ((← loadU8 s 72) == (← loadU8 c CurveOff.rewardBump)) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.keyPtr reward) (s + 40)) errBadAccount

@[noinline] private def checkFeeAccounts (feeArr : Ptr) (curve market portfolio : AccountView)
    (c program : Ptr) : SolanaM Unit := do
  let reward ← acc feeArr 0
  let fee ← acc feeArr 1
  let dex ← acc feeArr 2
  let quote ← acc feeArr 4
  let token ← acc feeArr 5
  let core ← acc feeArr 6
  sameKey market (c + CurveOff.market)
  sameKey portfolio (c + CurveOff.portfolio)
  sameKey fee (c + CurveOff.feeEscrow)
  checkReward reward curve c program
  SolanaM.require (← dexKey (AccountView.keyPtr dex)) errBadAccount
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) errBadAccount
  requireCoreProgram core
  requireTokenProgram token
  corePortfolio portfolio
  SolanaM.require (← pubkeyEq (AccountView.dataPtr portfolio + 56) (AccountView.keyPtr curve)) errBadAccount

@[noinline] private def poolBindings (pool program : Ptr) : SolanaM Ptr := do
  let curve ← acc pool 0
  let c ← curveData curve program true
  SolanaM.require ((← loadU8 c CurveOff.phase) == 2) errBadState
  sameKey (← acc pool 1) (c + CurveOff.shares)
  let market ← acc pool 2
  let portfolio ← acc pool 3
  sameKey market (c + CurveOff.market)
  sameKey portfolio (c + CurveOff.portfolio)
  sameKey (← acc pool 4) (c + CurveOff.feed)
  checkFeeAccounts (pool + 40) curve market portfolio c program
  return c

/-- Settle trading fees from Core into `feeEscrow` (20% kept in `feeEscrow` + tracked in
    `treasuryAccrued`) and `portfolio` (80% LP share). On a resolved market, only excess
    above `bufferSeed` is treated as guaranteed fees (Item 6). -/
@[noinline] private def settleFees (feeArr : Ptr) (curve market portfolio : AccountView) (c : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 96
  let fee ← acc feeArr 1
  let dex ← acc feeArr 2
  let vault ← acc feeArr 3
  let quote ← acc feeArr 4
  let token ← acc feeArr 5
  let core ← acc feeArr 6
  let m := AccountView.dataPtr market
  let carry ← loadU64 c CurveOff.feeCarry
  let before ← balance fee
  let f ← capital portfolio
  let live ← liveMarket market
  let accrued ← if live then loadU64 m 304 else pure 0
  let bufferSeed ← loadU64 c CurveOff.bufferSeed
  let mut lpPart : UInt64 := 0
  let mut nextCarry := carry
  if accrued > 0 then
    claimRewardPool feeArr curve market (← loadU8 c CurveOff.rewardBump) accrued
    let feeCandidate ← if (← loadU8 m 4) == 2 then do
      let usedSeed := min accrued bufferSeed
      storeU64 c CurveOff.bufferSeed (bufferSeed - usedSeed)
      pure (accrued - usedSeed)
    else pure accrued
    if feeCandidate > 0 then
      let parts := feeSplit feeCandidate carry
      lpPart := parts.1
      nextCarry := parts.2
  if lpPart > 0 then
    storeU64 buf 0 curve
    storeU64 buf 8 0
    storeU64 buf 16 market
    storeU64 buf 24 portfolio
    storeU64 buf 32 0
    storeU64 buf 40 0
    storeU64 buf 48 fee
    storeU64 buf 56 dex
    storeU64 buf 64 vault
    storeU64 buf 72 quote
    storeU64 buf 80 token
    storeU64 buf 88 core
    depositCurve buf fee c lpPart
  let expectFee ← checkedSub64 (← checkedAdd64 before accrued) lpPart
  SolanaM.require ((← balance fee) == expectFee) errBadAccounting
  let expectCapital ← checkedAdd64 f lpPart
  SolanaM.require ((← capital portfolio) == expectCapital) errBadAccounting
  if accrued > 0 then
    SolanaM.require ((← loadU64 m 304) == 0) errBadAccounting
    let tAdd ← checkedSub64 accrued lpPart
    let tCur ← loadU64 c CurveOff.treasuryAccrued
    storeU64 c CurveOff.treasuryAccrued (← checkedAdd64 tCur tAdd)
  return nextCarry

@[inline] private def settlePoolFees (pool c : Ptr) : SolanaM UInt64 := do
  settleFees (pool + 40) (← acc pool 0) (← acc pool 2) (← acc pool 3) c

@[inline] private def legBase (portfolio : Ptr) : Ptr := portfolio + 144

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

@[inline] private def isPosition (p : Ptr) : SolanaM Bool := do
  let header ← loadU16 p 0
  let h := header.toUInt64
  return ((((h &&& 0xff) + 0xff) >>> 8) &&& (((h >>> 8) + 0xff) >>> 8)) != 0

@[noinline] private def margin (effective dust rawBasis m bps : UInt64) : SolanaM UInt64 := do
  let k ← if effective == 0 then pure 0
    else do
      let notion ← mulDiv64Ceil effective (← loadU64 m 80) POS_SCALE
      checkedAdd64 (← mulDiv64Ceil notion bps BPS) dust
  if rawBasis == 0 then return k
  return max (← loadU64 m 296) k

@[noinline] private def priceLeg (leg c m slot : Ptr) : SolanaM Unit := do
  unless ← isPosition leg do return
  SolanaM.require ((← pubkeyEq (leg + 16) (c + CurveOff.market)) && (← loadU64 leg 88) == slot &&
    (← loadU8 leg 2) == 0) errStaleLeg
  let side ← loadU8 leg 1
  SolanaM.require (side == 1 || side == 2) errStaleLeg
  let sideK ← if side == 1 then loadU64 m 256 else loadU64 m 264
  SolanaM.require ((← loadU64 leg 56) == sideK &&
    ((← loadU64 m 88) != slot || (← loadU8 leg 3) == 1)) errStaleLeg
  let mm ← loadU64 leg 72
  SolanaM.require ((← loadU64 leg 96) >= mm) errStaleLeg
  let rawBasis ← loadU64 leg 48
  let oi ← if side == 1 then loadU64 m 208 else loadU64 m 216
  let raw ← if side == 1 then loadU64 m 224 else loadU64 m 232
  let eff ← if raw == 0 then pure 0 else if oi >= raw then pure rawBasis
    else mulDiv64Ceil rawBasis oi raw
  let dust := if raw == 0 || oi >= raw || eff == 0 then 0 else (eff - 1) / 2000000 + 1
  SolanaM.require (mm == (← margin eff dust rawBasis m (← loadU64 m 136))) errStaleLeg
  SolanaM.require ((← loadU64 leg 80) == (← margin eff dust rawBasis m (← loadU64 m 128))) errStaleLeg

@[noinline] private def positionedNav (pool c p m : Ptr) (deposit : Bool) : SolanaM Unit := do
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
    let feed ← acc pool 4
    let d := AccountView.dataPtr feed
    let price ← checkFeedV2Grad feed c
    let now ← loadU64 clock 32
    SolanaM.require (freshTime now (← loadU64 d 93) ADAPTER_MAX_FEED_AGE_SECONDS &&
      (← loadU64 d 125) <= slot) errStaleEvidence
    SolanaM.require ((← loadU64 m 80) == price) errSpotMismatch
  if deposit then
    SolanaM.require ((← loadU64 m 88) == slot) errSpotMismatch

@[noinline] private def resolvePool (pool c : Ptr) (market portfolio : AccountView) : SolanaM Unit := do
  let live ← liveMarket market
  if !live then return ()
  let status ← loadU8 (AccountView.dataPtr market) 4
  if status != 2 then return ()
  let id ← loadU64 c CurveOff.marketId
  let matched ← hasMarketLeg (AccountView.dataPtr portfolio) id
  if matched != 0 then
    claimResolved (← acc pool 11) (← acc pool 7) market portfolio

@[noinline] private def poolNav (pool c : Ptr) (deposit : Bool) : SolanaM Unit := do
  let market ← acc pool 2
  let portfolio ← acc pool 3
  let m := AccountView.dataPtr market
  let p := AccountView.dataPtr portfolio
  resolvePool pool c market portfolio
  let positioned ← portfolioHasPosition p
  if positioned == 0 then return ()
  SolanaM.require (← liveMarket market) errBadAccount
  SolanaM.require ((← dexKey (m + 16)) && (← loadU8 m 4) <= 2) errBadAccount
  positionedNav pool c p m deposit

@[noinline] private def readPool (pool c v : Ptr) : SolanaM Unit := do
  let a ← supply (← acc pool 1)
  let l ← loadU64 c CurveOff.lockedShares
  let total ← checkedAdd64 a l
  let p := AccountView.dataPtr (← acc pool 3)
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

/-! ### Lot & EpochEnd PDA helpers (all <= 5 args) -/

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

@[inline] private def lpReqSeeds (s : Ptr) (curve user : AccountView) (nonce : UInt32) : SolanaM Unit := do
  seedStart s lpReqTag (AccountView.keyPtr curve)
  storeU32 s 168 nonce
  seedSlot s 2 (AccountView.keyPtr user) 32
  seedSlot s 3 (s + 168) 4

/-- `ctx` holds `[payer@0, curve@8, holder@16, lockLot@24, sysProg@32]`. -/
@[noinline] private def prepareLot (ctx c program : Ptr) (lot : UInt32) (lock : UInt64) : SolanaM UInt8 := do
  let s ← stackAlloc 184
  let payer ← acc ctx 0
  let curve ← acc ctx 1
  let holder ← acc ctx 2
  let lockLot ← acc ctx 3
  let sysProg ← acc ctx 4
  let epoch ← loadU64 c CurveOff.lockEpoch
  SolanaM.require (epoch != 0xffffffffffffffff) errBadState
  lotSeeds s curve holder epoch lot
  let bump ← findAddress s 5 lockLot program
  SolanaM.require ((← AccountView.dataLen lockLot) == 0) errLotUsed
  let _ ← checkedAdd64 (← loadU64 c CurveOff.lockedShares) lock
  storeU8 s 4 bump
  let seeds ← signer s 5
  createPdaDirect payer lockLot sysProg program seeds lotSize
  return bump

/-- `ctx` holds `[lpReq@0, curve@8, holder@16, lockLot@24, sysProg@32]`.
    Allocates/assigns `lockLot` without touching lamports yet; caller calls `fundFromOwned`
    after all CPIs return so Solana's CPI lamport balance check stays exact. -/
@[noinline] private def prepareLotFromReq (ctx c program : Ptr) (lot : UInt32) (lock : UInt64) : SolanaM UInt8 := do
  let s ← stackAlloc 184
  let curve ← acc ctx 1
  let holder ← acc ctx 2
  let lockLot ← acc ctx 3
  let sysProg ← acc ctx 4
  let epoch ← loadU64 c CurveOff.lockEpoch
  SolanaM.require (epoch != 0xffffffffffffffff) errBadState
  lotSeeds s curve holder epoch lot
  let bump ← findAddress s 5 lockLot program
  SolanaM.require ((← AccountView.dataLen lockLot) == 0 &&
    (← systemKey (AccountView.ownerPtr lockLot))) errLotUsed
  SolanaM.require (← AccountView.isWritable lockLot) errBadAccount
  let _ ← checkedAdd64 (← loadU64 c CurveOff.lockedShares) lock
  storeU8 s 4 bump
  let seeds ← signer s 5
  allocatePda sysProg lockLot lotSize seeds
  assignPda sysProg lockLot program seeds
  return bump

/-- `ctx` holds `[holder@0, curve@8, lockLot@16]`. -/
@[noinline] private def recordLot (ctx c : Ptr) (lot : UInt32) (lock : UInt64) (bump : UInt8) : SolanaM Unit := do
  let d := AccountView.dataPtr (← acc ctx 2)
  let start ← loadU64 c CurveOff.lockedShares
  storeU64 d 0 lotMagic
  storeU64 d 8 0
  storeU8 d 8 bump
  storeU32 d 12 lot
  storeU64 d 16 (← loadU64 c CurveOff.lockEpoch)
  pubkeyCopy (d + 24) (AccountView.keyPtr (← acc ctx 1))
  pubkeyCopy (d + 56) (AccountView.keyPtr (← acc ctx 0))
  storeU64 d 88 start
  storeU64 d 96 lock
  storeU64 c CurveOff.lockedShares (start + lock)

@[noinline] private def checkEpochEnd (curve epochEnd : AccountView) (program : Ptr) (epoch : UInt64) : SolanaM UInt8 := do
  let s ← stackAlloc 184
  endSeeds s curve epoch
  let bump ← findAddress s 3 epochEnd program
  SolanaM.require ((← AccountView.dataLen epochEnd) == 0) errBadAccount
  return bump

@[noinline] private def createEpochEnd (arr program : Ptr) (epoch locked pay : UInt64) : SolanaM Unit := do
  let s ← stackAlloc 184
  let payer ← acc arr 0
  let curve ← acc arr 1
  let epochEnd ← acc arr 14
  let system ← acc arr 15
  endSeeds s curve epoch
  let bump ← findAddress s 3 epochEnd program
  storeU8 s 4 bump
  let seeds ← signer s 3
  createPdaDirect payer epochEnd system program seeds epochEndSize
  let d := AccountView.dataPtr epochEnd
  storeU64 d 0 epochEndMagic
  storeU64 d 8 epoch
  storeU64 d 16 locked
  storeU64 d 24 pay

/-! ### Handlers -/

/-- Opcode 7: direct instant Redeem retained ONLY when market is resolved. -/
@[noinline] private def handleRedeemResolved (arr data program : Ptr) : SolanaM Unit := do
  let values ← stackAlloc 64
  let lotCtx ← stackAlloc 40
  let holder ← acc arr 0
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable holder) Err.missingRequiredSignature
  let pool := arr + 8
  let c ← poolBindings pool program
  let market ← acc pool 2
  let live ← liveMarket market
  if live then
    SolanaM.require ((← loadU8 (AccountView.dataPtr market) 4) == 2) errBadState
  let holderQuote ← acc arr 15
  plainUserQuote holderQuote (AccountView.keyPtr (← acc pool 0)) program
  SolanaM.require (← systemKey (AccountView.keyPtr (← acc arr 16))) errBadAccount
  let holderShares ← acc arr 13
  burnSource holderShares
  let flags ← loadU8 data 17
  SolanaM.require (flags <= 3) errBadAmount
  let carry ← settlePoolFees pool c
  poolNav pool c false
  let positioned ← portfolioHasPosition (AccountView.dataPtr (← acc pool 3))
  readPool pool c values
  let ordinary ← loadU64 values 0
  let total ← loadU64 values 16
  let f ← loadU64 values 24
  let equity ← loadU64 values 32
  let q ← loadU64 values 56
  let shares ← loadU64 data 1
  SolanaM.require (shares > 0 && shares <= ordinary) errBadAmount
  let paidShares ← redeemShares shares ordinary total equity q
  let lock := shares - paidShares
  let pay ← mulDiv64 paidShares equity total
  SolanaM.require (pay > 0 || flags &&& FLAG_ACCEPT_ZERO != 0) errDust
  let forfeit ← mulDiv64 paidShares (← loadU64 values 48) total
  SolanaM.require (forfeit == 0 || flags &&& FLAG_FORFEIT_RESIDUAL != 0) errResidualPending
  SolanaM.require (pay >= (← loadU64 data 9)) errSlippage
  let lot ← loadU32 data 18
  storeU64 lotCtx 0 holder
  storeU64 lotCtx 8 (← acc pool 0)
  storeU64 lotCtx 16 holder
  storeU64 lotCtx 24 (← acc arr 14)
  storeU64 lotCtx 32 (← acc arr 16)
  let bump ← if lock > 0 then prepareLot lotCtx c program lot lock else pure 0
  let before ← balance holderQuote
  let mint ← acc pool 1
  tokenBurn (← acc pool 10) holderShares mint holder shares
  if pay > 0 then withdrawPool pool holderQuote c pay (positioned != 0)
  SolanaM.require ((← supply mint) == ordinary - shares) errBadAccounting
  let nextCapital ← checkedSub64 f pay
  SolanaM.require ((← capital (← acc pool 3)) == nextCapital) errBadAccounting
  let nextBalance ← checkedAdd64 before pay
  SolanaM.require ((← balance holderQuote) == nextBalance) errBadAccounting
  storeU64 c CurveOff.feeCarry carry
  if lock > 0 then
    storeU64 lotCtx 0 holder
    storeU64 lotCtx 8 (← acc pool 0)
    storeU64 lotCtx 16 (← acc arr 14)
    recordLot lotCtx c lot lock bump

/-- Opcode 12: RequestDeposit (11 accounts, 21B data `[12, amount(8), minOut(8), nonce(4)]`).
    Accounts: [0:user(S,W), 1:curve(W), 2:market, 3:depositEscrow(W), 4:lpRequest(W),
               5:userQuote(W), 6:userShares, 7:shareMint, 8:quote, 9:tokProg, 10:sysProg]. -/
@[noinline] private def handleRequestDeposit (arr data program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let s ← stackAlloc 184
  let user ← acc arr 0
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable user) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program true
  SolanaM.require ((← loadU8 c CurveOff.phase) == 2) errBadState
  let market ← acc arr 2
  sameKey market (c + CurveOff.market)
  SolanaM.require (← liveMarket market) errBadState
  SolanaM.require ((← loadU8 (AccountView.dataPtr market) 4) == 0) errBadState
  let depEsc ← acc arr 3
  let _ ← verifyPda depEsc depEscrowTag (AccountView.keyPtr curve) program
  let lpReq ← acc arr 4
  let userQuote ← acc arr 5
  let userShares ← acc arr 6
  let shareMint ← acc arr 7
  let quote ← acc arr 8
  let tokProg ← acc arr 9
  let sysProg ← acc arr 10
  requireTokenProgram tokProg
  SolanaM.require (← systemKey (AccountView.keyPtr sysProg)) errBadAccount
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) errBadAccount
  sameKey shareMint (c + CurveOff.shares)
  plainUserQuote userQuote (AccountView.keyPtr curve) program
  plainUserShareAcc userShares (AccountView.keyPtr shareMint) (AccountView.keyPtr curve) program
  let amount ← loadU64 data 1
  let minOut ← loadU64 data 9
  let nonce ← loadU32 data 17
  SolanaM.require (amount > 0) errBadAmount
  lpReqSeeds s curve user nonce
  let bump ← findAddress s 4 lpReq program
  SolanaM.require ((← AccountView.dataLen lpReq) == 0) errBadState
  readClock clock
  let slot ← loadU64 clock 0
  let now ← loadU64 clock 32
  SolanaM.require ((now >>> 63) == 0) errBadState
  let escBefore ← balance depEsc
  tokenTransferChecked tokProg userQuote quote depEsc user amount QUOTE_DECIMALS
  let escAfter ← balance depEsc
  let expectedEsc ← checkedAdd64 escBefore amount
  SolanaM.require (escAfter == expectedEsc) errBadAccounting
  let nextPending ← checkedAdd64 (← loadU64 c CurveOff.pendingDepositQuote) amount
  SolanaM.require (escAfter >= nextPending) errBadAccounting
  storeU64 c CurveOff.pendingDepositQuote nextPending
  storeU8 s 4 bump
  let seeds ← signer s 4
  createPdaDirect user lpReq sysProg program seeds lpReqSize
  let r := AccountView.dataPtr lpReq
  storeU64 r 0 lpReqMagic
  storeU8 r LpReqOff.bump bump
  storeU8 r LpReqOff.kind 0
  storeU8 r LpReqOff.flags 0
  storeU8 r LpReqOff.state 0
  storeU32 r LpReqOff.nonce nonce
  pubkeyCopy (r + LpReqOff.curve) (AccountView.keyPtr curve)
  pubkeyCopy (r + LpReqOff.user) (AccountView.keyPtr user)
  pubkeyCopy (r + LpReqOff.quoteAcc) (AccountView.keyPtr userQuote)
  pubkeyCopy (r + LpReqOff.shareAcc) (AccountView.keyPtr userShares)
  storeU64 r LpReqOff.amount amount
  storeU64 r LpReqOff.minOut minOut
  storeU64 r LpReqOff.requestSlot slot
  storeU64 r LpReqOff.requestTime now
  storeU32 r LpReqOff.lockLot 0

/-- Opcode 16: RequestRedeem (10 accounts, 26B data `[16, shares(8), minOut(8), flags(1), lockLot(4), nonce(4)]`).
    Accounts: [0:user(S,W), 1:curve(W), 2:market, 3:shareEscrow(W), 4:lpRequest(W),
               5:userShares(W), 6:userQuote, 7:shareMint, 8:tokProg, 9:sysProg]. -/
@[noinline] private def handleRequestRedeem (arr data program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let s ← stackAlloc 184
  let user ← acc arr 0
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable user) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program true
  SolanaM.require ((← loadU8 c CurveOff.phase) == 2) errBadState
  let market ← acc arr 2
  sameKey market (c + CurveOff.market)
  SolanaM.require (← liveMarket market) errBadState
  SolanaM.require ((← loadU8 (AccountView.dataPtr market) 4) <= 1) errBadState
  let shEsc ← acc arr 3
  let _ ← verifyPda shEsc shareEscrowTag (AccountView.keyPtr curve) program
  let lpReq ← acc arr 4
  let userShares ← acc arr 5
  let userQuote ← acc arr 6
  let shareMint ← acc arr 7
  let tokProg ← acc arr 8
  let sysProg ← acc arr 9
  requireTokenProgram tokProg
  SolanaM.require (← systemKey (AccountView.keyPtr sysProg)) errBadAccount
  sameKey shareMint (c + CurveOff.shares)
  plainShareAcc userShares (AccountView.keyPtr shareMint)
  plainUserQuote userQuote (AccountView.keyPtr curve) program
  let shares ← loadU64 data 1
  let minOut ← loadU64 data 9
  let flags ← loadU8 data 17
  let lockLot ← loadU32 data 18
  let nonce ← loadU32 data 22
  SolanaM.require (shares > 0 && flags <= 3) errBadAmount
  lpReqSeeds s curve user nonce
  let bump ← findAddress s 4 lpReq program
  SolanaM.require ((← AccountView.dataLen lpReq) == 0) errBadState
  readClock clock
  let slot ← loadU64 clock 0
  let now ← loadU64 clock 32
  SolanaM.require ((now >>> 63) == 0) errBadState
  let escBefore ← balance shEsc
  tokenTransferChecked tokProg userShares shareMint shEsc user shares SHARE_DECIMALS
  let escAfter ← balance shEsc
  let expectedEsc ← checkedAdd64 escBefore shares
  SolanaM.require (escAfter == expectedEsc) errBadAccounting
  let nextPending ← checkedAdd64 (← loadU64 c CurveOff.pendingRedeemShares) shares
  SolanaM.require (escAfter >= nextPending) errBadAccounting
  storeU64 c CurveOff.pendingRedeemShares nextPending
  storeU8 s 4 bump
  let seeds ← signer s 4
  createPdaDirect user lpReq sysProg program seeds lpReqSize
  let r := AccountView.dataPtr lpReq
  storeU64 r 0 lpReqMagic
  storeU8 r LpReqOff.bump bump
  storeU8 r LpReqOff.kind 1
  storeU8 r LpReqOff.flags flags
  storeU8 r LpReqOff.state 0
  storeU32 r LpReqOff.nonce nonce
  pubkeyCopy (r + LpReqOff.curve) (AccountView.keyPtr curve)
  pubkeyCopy (r + LpReqOff.user) (AccountView.keyPtr user)
  pubkeyCopy (r + LpReqOff.quoteAcc) (AccountView.keyPtr userQuote)
  pubkeyCopy (r + LpReqOff.shareAcc) (AccountView.keyPtr userShares)
  storeU64 r LpReqOff.amount shares
  storeU64 r LpReqOff.minOut minOut
  storeU64 r LpReqOff.requestSlot slot
  storeU64 r LpReqOff.requestTime now
  storeU32 r LpReqOff.lockLot lockLot

/-- Validate an active 184-byte `lpRequest` PDA owned by `program` and bound to `curve`. -/
@[noinline] private def checkLpRequest (lpReq curve user : AccountView) (program : Ptr) : SolanaM Ptr := do
  let s ← stackAlloc 184
  SolanaM.require (← AccountView.isWritable lpReq) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpReq) program) errBadAccount
  SolanaM.require ((← AccountView.dataLen lpReq) == lpReqSize) errBadAccount
  let r := AccountView.dataPtr lpReq
  SolanaM.require ((← loadU64 r 0) == lpReqMagic) errBadAccount
  SolanaM.require ((← loadU8 r LpReqOff.state) == 0) errBadState
  SolanaM.require (← pubkeyEq (r + LpReqOff.curve) (AccountView.keyPtr curve)) errBadAccount
  SolanaM.require (← pubkeyEq (r + LpReqOff.user) (AccountView.keyPtr user)) errBadAccount
  let nonce ← loadU32 r LpReqOff.nonce
  lpReqSeeds s curve user nonce
  let _ ← findAddress s 4 lpReq program
  return r

@[noinline] private def transferPoolToken (pool : Ptr) (source dest : AccountView) (amount : UInt64) (isShare : Bool) : SolanaM Unit := do
  let buf ← stackAlloc 472
  let tokProg ← acc pool 10
  let mint ← if isShare then acc pool 1 else acc pool 9
  let curve ← acc pool 0
  let decimals : UInt8 := if isShare then SHARE_DECIMALS else QUOTE_DECIMALS
  writeMeta (buf + 40) source 1 0
  writeAccountInfo (buf + 104) source
  writeMeta (buf + 56) mint 0 0
  writeAccountInfo (buf + 160) mint
  writeMeta (buf + 72) dest 1 0
  writeAccountInfo (buf + 216) dest
  writeMeta (buf + 88) curve 0 1
  writeAccountInfo (buf + 272) curve
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  writeInstruction buf (AccountView.keyPtr tokProg) (buf + 40) 4 data 10
  let seeds ← curveSigner (buf + 344) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 104) 4 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] private def execDeposit (arr c r values program : Ptr) : SolanaM Unit := do
  let pool := arr + 8
  let curve ← acc pool 0
  let shareMint ← acc pool 1
  let market ← acc pool 2
  let portfolio ← acc pool 3
  let tokProg ← acc pool 10
  let reqQuote ← acc arr 15
  let reqShares ← acc arr 16
  let depEsc ← acc arr 17
  let amount ← loadU64 r LpReqOff.amount
  let minOut ← loadU64 r LpReqOff.minOut
  let pending ← loadU64 c CurveOff.pendingDepositQuote
  SolanaM.require (pending >= amount) errBadAccounting
  let live ← liveMarket market
  let status ← if live then loadU8 (AccountView.dataPtr market) 4 else pure 2
  let ordinary ← loadU64 values 0
  let total ← loadU64 values 16
  let f ← loadU64 values 24
  let eBase ← loadU64 values 32
  let residual ← loadU64 values 48
  let eDep ← checkedAdd64 eBase residual
  if status != 0 || eDep == 0 || total == 0 then
    plainUserQuote reqQuote (AccountView.keyPtr curve) program
    transferPoolToken pool depEsc reqQuote amount false
  else
    let maxRes ← mulDiv64 eDep DEPOSIT_MAX_PENDING_PROFIT_BPS BPS
    SolanaM.require (residual <= maxRes) errPendingProfitTooHigh
    let minted ← mulDiv64 amount total eDep
    if minted == 0 || minted < minOut then
      plainUserQuote reqQuote (AccountView.keyPtr curve) program
      transferPoolToken pool depEsc reqQuote amount false
    else
      let _ ← checkedAdd64 total minted
      let cost ← mulDiv64Ceil minted eDep total
      SolanaM.require (cost <= amount) errBadAccounting
      depositCurve pool depEsc c cost
      let refund := amount - cost
      if refund > 0 then
        plainUserQuote reqQuote (AccountView.keyPtr curve) program
        transferPoolToken pool depEsc reqQuote refund false
      mintSharesByCurve tokProg shareMint reqShares curve minted
      SolanaM.require ((← capital portfolio) == (← checkedAdd64 f cost)) errBadAccounting
      SolanaM.require ((← supply shareMint) == (← checkedAdd64 ordinary minted)) errBadAccounting
  storeU64 c CurveOff.pendingDepositQuote (pending - amount)

@[noinline] private def execRedeem (arr c r values : Ptr) (program : Ptr) : SolanaM Unit := do
  let lotCtx ← stackAlloc 40
  let pool := arr + 8
  let _payer ← acc arr 0
  let curve ← acc pool 0
  let shareMint ← acc pool 1
  let portfolio ← acc pool 3
  let tokProg ← acc pool 10
  let reqUser ← acc arr 14
  let reqQuote ← acc arr 15
  let reqShares ← acc arr 16
  let shEsc ← acc arr 17
  let shares ← loadU64 r LpReqOff.amount
  let minOut ← loadU64 r LpReqOff.minOut
  let flags ← loadU8 r LpReqOff.flags
  let lot ← loadU32 r LpReqOff.lockLot
  let pending ← loadU64 c CurveOff.pendingRedeemShares
  SolanaM.require (pending >= shares) errBadAccounting
  let ordinary ← loadU64 values 0
  let total ← loadU64 values 16
  let f ← loadU64 values 24
  let equity ← loadU64 values 32
  let q ← loadU64 values 56
  let paidShares ← redeemShares shares ordinary total equity q
  let lock := shares - paidShares
  let pay ← mulDiv64 paidShares equity total
  let forfeit ← mulDiv64 paidShares (← loadU64 values 48) total
  let okDust := pay > 0 || (flags &&& FLAG_ACCEPT_ZERO != 0)
  let okRes := forfeit == 0 || (flags &&& FLAG_FORFEIT_RESIDUAL != 0)
  if !okDust || !okRes || pay < minOut then
    plainShareAcc reqShares (c + CurveOff.shares)
    transferPoolToken pool shEsc reqShares shares true
  else
    storeU64 lotCtx 0 (← acc arr 13)
    storeU64 lotCtx 8 curve
    storeU64 lotCtx 16 reqUser
    storeU64 lotCtx 24 (← acc arr 18)
    storeU64 lotCtx 32 (← acc arr 19)
    let bump ← if lock > 0 then prepareLotFromReq lotCtx c program lot lock else pure 0
    let before ← balance reqQuote
    burnSharesByCurve tokProg shEsc shareMint curve shares
    let positioned ← portfolioHasPosition (AccountView.dataPtr portfolio)
    if pay > 0 then withdrawPool pool reqQuote c pay (positioned != 0)
    SolanaM.require ((← supply shareMint) == ordinary - shares) errBadAccounting
    SolanaM.require ((← capital portfolio) == (← checkedSub64 f pay)) errBadAccounting
    SolanaM.require ((← balance reqQuote) == (← checkedAdd64 before pay)) errBadAccounting
    if lock > 0 then
      storeU64 lotCtx 0 reqUser
      storeU64 lotCtx 8 curve
      storeU64 lotCtx 16 (← acc arr 18)
      recordLot lotCtx c lot lock bump
      fundFromOwned (← acc arr 13) (← acc arr 18) lotSize
  storeU64 c CurveOff.pendingRedeemShares (pending - shares)

/-- Opcode 21: permissionless ExecuteLpRequest after a strictly newer FEED round (20 accounts, 1B).
    Accounts: [0:payer(S,W), 1..12:pool, 13:lpRequest(W), 14:reqUser(W), 15:reqQuote(W),
               16:reqShares(W), 17:escrow(W), 18:lockLot(W), 19:sysProg]. -/
@[noinline] private def handleExecuteLpRequest (arr _data program : Ptr) : SolanaM Unit := do
  let values ← stackAlloc 64
  let payer ← acc arr 0
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.missingRequiredSignature
  let pool := arr + 8
  let c ← poolBindings pool program
  let curve ← acc pool 0
  let feed ← acc pool 4
  let lpReq ← acc arr 13
  let reqUser ← acc arr 14
  let reqQuote ← acc arr 15
  let reqShares ← acc arr 16
  let escrow ← acc arr 17
  let sysProg ← acc arr 19
  SolanaM.require (← systemKey (AccountView.keyPtr sysProg)) errBadAccount
  let r ← checkLpRequest lpReq curve reqUser program
  sameKey reqQuote (r + LpReqOff.quoteAcc)
  sameKey reqShares (r + LpReqOff.shareAcc)
  let _ ← checkFeedV2Grad feed c
  let fd := AccountView.dataPtr feed
  let postedSlot ← loadU64 fd 125
  let publishTime ← loadU64 fd 93
  let reqSlot ← loadU64 r LpReqOff.requestSlot
  let reqTime ← loadU64 r LpReqOff.requestTime
  SolanaM.require (postedSlot > reqSlot && publishTime > reqTime) errRequestNotReady
  let kind ← loadU8 r LpReqOff.kind
  let carry ← settlePoolFees pool c
  poolNav pool c (kind == 0)
  readPool pool c values
  if kind == 0 then
    let _ ← verifyPda escrow depEscrowTag (AccountView.keyPtr curve) program
    execDeposit arr c r values program
  else
    SolanaM.require (kind == 1) errBadState
    let _ ← verifyPda escrow shareEscrowTag (AccountView.keyPtr curve) program
    plainUserQuote reqQuote (AccountView.keyPtr curve) program
    execRedeem arr c r values program
  storeU64 c CurveOff.feeCarry carry
  storeU8 r LpReqOff.state 1
  closePda184 lpReq reqUser

/-- Opcode 22: CancelLpRequest with anti-free-option floor (10 accounts, 1B).
    Accounts: [0:caller(S), 1:curve(W), 2:market, 3:feed, 4:lpRequest(W), 5:reqUser(W),
               6:escrow(W), 7:dest(W), 8:mint, 9:tokProg]. -/
@[noinline] private def handleCancelLpRequest (arr _data program : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let targs ← stackAlloc 24
  let caller ← acc arr 0
  SolanaM.require (← AccountView.isSigner caller) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program true
  let market ← acc arr 2
  let feed ← acc arr 3
  let lpReq ← acc arr 4
  let reqUser ← acc arr 5
  let escrow ← acc arr 6
  let dest ← acc arr 7
  let mint ← acc arr 8
  let tokProg ← acc arr 9
  sameKey market (c + CurveOff.market)
  sameKey feed (c + CurveOff.feed)
  requireTokenProgram tokProg
  let r ← checkLpRequest lpReq curve reqUser program
  let live ← liveMarket market
  let active ← if live then pure ((← loadU8 (AccountView.dataPtr market) 4) == 0) else pure false
  readClock clock
  let slot ← loadU64 clock 0
  let reqSlot ← loadU64 r LpReqOff.requestSlot
  let reqTime ← loadU64 r LpReqOff.requestTime
  if active then
    let minSlot ← checkedAdd64 reqSlot REQUEST_MIN_CANCEL_SLOTS
    let expSlot ← checkedAdd64 reqSlot REQUEST_EXPIRY_SLOTS
    SolanaM.require (slot >= minSlot) errRequestNotReady
    let fd := AccountView.dataPtr feed
    let feedReady := (← loadU64 fd 125) > reqSlot && (← loadU64 fd 93) > reqTime
    let breakerArmed := (← loadU8 fd 239) != 0
    if feedReady || breakerArmed then
      SolanaM.require (slot >= expSlot) errRequestNotReady
    if slot < expSlot then
      SolanaM.require (← pubkeyEq (AccountView.keyPtr caller) (AccountView.keyPtr reqUser))
        Err.missingRequiredSignature
  let kind ← loadU8 r LpReqOff.kind
  let amount ← loadU64 r LpReqOff.amount
  storeU64 targs 0 mint
  storeU64 targs 8 amount
  if kind == 0 then
    let _ ← verifyPda escrow depEscrowTag (AccountView.keyPtr curve) program
    sameKey dest (r + LpReqOff.quoteAcc)
    SolanaM.require (← quoteKey (AccountView.keyPtr mint)) errBadAccount
    storeU64 targs 16 QUOTE_DECIMALS.toUInt64
    let pending ← loadU64 c CurveOff.pendingDepositQuote
    SolanaM.require (pending >= amount) errBadAccounting
    transferCheckedByCurve tokProg escrow dest curve targs
    storeU64 c CurveOff.pendingDepositQuote (pending - amount)
  else
    SolanaM.require (kind == 1) errBadState
    let _ ← verifyPda escrow shareEscrowTag (AccountView.keyPtr curve) program
    sameKey dest (r + LpReqOff.shareAcc)
    sameKey mint (c + CurveOff.shares)
    storeU64 targs 16 SHARE_DECIMALS.toUInt64
    let pending ← loadU64 c CurveOff.pendingRedeemShares
    SolanaM.require (pending >= amount) errBadAccounting
    transferCheckedByCurve tokProg escrow dest curve targs
    storeU64 c CurveOff.pendingRedeemShares (pending - amount)
  storeU8 r LpReqOff.state 2
  closePda184 lpReq reqUser

/-- Opcode 13: positioned SettleLocked (Items 5 & 7, 16 accounts, 1B). -/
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
  sameKey release (c + CurveOff.releaseEscrow)
  SolanaM.require (← systemKey (AccountView.keyPtr system)) errBadAccount
  let epoch ← loadU64 c CurveOff.lockEpoch
  let _ ← checkEpochEnd (← acc pool 0) epochEnd program epoch
  let carry ← settlePoolFees pool c
  poolNav pool c false
  let positioned ← portfolioHasPosition (AccountView.dataPtr (← acc pool 3))
  readPool pool c values
  let l ← loadU64 values 8
  let total ← loadU64 values 16
  let f ← loadU64 values 24
  let e ← loadU64 values 32
  let residual ← loadU64 values 48
  let q ← loadU64 values 56
  SolanaM.require (l > 0) errNotSettleable
  -- Item 5: allow settlement when cohort share of pending profit rounds to 0 atoms.
  let lockedResidual ← mulDiv64 l residual total
  SolanaM.require (lockedResidual == 0) errResidualPending
  -- Item 7: allow settlement even while positioned as long as pay <= availableQuote (5x I reserve kept).
  let pay ← mulDiv64 l e total
  SolanaM.require (pay <= q) errNotSettleable
  let before ← balance release
  if pay > 0 then withdrawPool pool release c pay (positioned != 0)
  SolanaM.require ((← capital (← acc pool 3)) == (← checkedSub64 f pay)) errBadAccounting
  SolanaM.require ((← balance release) == (← checkedAdd64 before pay)) errBadAccounting
  createEpochEnd arr program epoch l pay
  storeU64 c CurveOff.feeCarry carry
  storeU64 c CurveOff.lockedShares 0
  storeU64 c CurveOff.lockEpoch (← checkedAdd64 epoch 1)

/-- Opcode 14: CollectLocked — closes `lockLot` PDA and refunds 100% rent to `holder` (Item 8). -/
@[noinline] private def handleCollectLocked (arr program : Ptr) : SolanaM Unit := do
  let s ← stackAlloc 184
  let targs ← stackAlloc 24
  let holder ← acc arr 0
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable holder) Err.missingRequiredSignature
  let curve ← acc arr 1
  let c ← curveData curve program false
  let lot ← acc arr 2
  let d := AccountView.dataPtr lot
  SolanaM.require (← AccountView.isWritable lot) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lot) program) errBadAccount
  SolanaM.require ((← AccountView.dataLen lot) == lotSize) errBadAccount
  SolanaM.require ((← loadU64 d 0) == lotMagic) errBadAccount
  SolanaM.require (← pubkeyEq (d + 24) (AccountView.keyPtr curve)) errBadAccount
  SolanaM.require (← pubkeyEq (d + 56) (AccountView.keyPtr holder)) errBadAccount
  let epoch ← loadU64 d 16
  lotSeeds s curve holder epoch (← loadU32 d 12)
  let _ ← findAddress s 5 lot program
  let release ← acc arr 4
  sameKey release (c + CurveOff.releaseEscrow)
  let holderQuote ← acc arr 5
  plainUserQuote holderQuote (AccountView.keyPtr curve) program
  let quote ← acc arr 6
  SolanaM.require (← quoteKey (AccountView.keyPtr quote)) errBadAccount
  let token ← acc arr 7
  requireTokenProgram token
  SolanaM.require ((← loadU8 d 9) == 0) errLotUsed
  let epochEnd ← acc arr 3
  endSeeds s curve epoch
  let _ ← findAddress s 3 epochEnd program
  let e := AccountView.dataPtr epochEnd
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr epochEnd) program) errNotSettleable
  SolanaM.require ((← AccountView.dataLen epochEnd) == epochEndSize) errNotSettleable
  SolanaM.require ((← loadU64 e 0) == epochEndMagic && (← loadU64 e 8) == epoch) errNotSettleable
  let due ← lotPayment (← loadU64 d 88) (← loadU64 d 96) (← loadU64 e 16) (← loadU64 e 24)
  let before ← balance release
  if due > 0 then
    storeU64 targs 0 quote
    storeU64 targs 8 due
    storeU64 targs 16 QUOTE_DECIMALS.toUInt64
    transferCheckedByCurve token release holderQuote curve targs
  SolanaM.require ((← balance release) == (← checkedSub64 before due)) errBadAccounting
  storeU8 d 9 1
  closePda104 lot holder

/-- Opcode 9: SettleFees (10 accounts, 1B). -/
@[noinline] private def handleSettleFees (arr program : Ptr) : SolanaM Unit := do
  let curve ← acc arr 0
  let c ← curveData curve program true
  SolanaM.require ((← loadU8 c CurveOff.phase) == 2) errBadState
  let market ← acc arr 1
  let portfolio ← acc arr 2
  checkFeeAccounts (arr + 24) curve market portfolio c program
  let carry ← settleFees (arr + 24) curve market portfolio c
  storeU64 c CurveOff.feeCarry carry

@[noinline] private def orphanWithdraw (arr c : Ptr) (dest : AccountView) (values : Ptr) (pos : Bool) : SolanaM Unit := do
  let pay ← loadU64 values 56
  let before ← balance dest
  withdrawPool arr dest c pay pos
  SolanaM.require ((← capital (← acc arr 3)) == (← checkedSub64 (← loadU64 values 24) pay)) errBadAccounting
  SolanaM.require ((← balance dest) == (← checkedAdd64 before pay)) errBadAccounting

/-- Opcode 15: RecoverOrphan — frozen-treasury resilient (Item 16). -/
@[noinline] private def handleRecoverOrphan (arr program : Ptr) : SolanaM Unit := do
  let values ← stackAlloc 64
  let c ← poolBindings arr program
  let treasury ← acc arr 12
  checkTreasuryAllowFrozen treasury
  let carry ← settlePoolFees arr c
  poolNav arr c false
  let positioned ← portfolioHasPosition (AccountView.dataPtr (← acc arr 3))
  readPool arr c values
  SolanaM.require ((← loadU64 values 16) == 0) errHasShares
  SolanaM.require ((← loadU64 c CurveOff.pendingDepositQuote) == 0) errHasShares
  SolanaM.require ((← loadU64 c CurveOff.pendingRedeemShares) == 0) errHasShares
  let pay ← loadU64 values 56
  SolanaM.require (pay > 0) errDust
  storeU64 c CurveOff.feeCarry carry
  let st ← loadU8 (AccountView.dataPtr treasury) 108
  if st == 2 then
    orphanWithdraw arr c (← acc arr 6) values (positioned != 0)
    let orph ← loadU64 c CurveOff.orphanEscrowed
    let nextOrph ← checkedAdd64 orph pay
    storeU64 c CurveOff.orphanEscrowed nextOrph
  else
    orphanWithdraw arr c treasury values (positioned != 0)

/-! ### Dispatcher runners (all <= 5 args) -/

/-- Collect `count` accounts starting at `a0`, requiring `nonDupMarker` on every slot
    except `dupIdx`, which may alias account `0` (`a0`). Pass `99` to forbid all dup aliasing.
    Keeps `<= 5` explicit args and replaces all unrolled `collectN` variants to stay well within
    `lean-svm`'s closure extraction budget. -/
@[noinline] private def collectAllowDupLoop (cur arr : Ptr) (i count dupIdx : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let d ← rawLoadU8 next
    if i == dupIdx then
      if d == ABI.nonDupMarker then
        storeU64 arr (8 * i) next
      else
        SolanaM.require (d == 0) errBadAccount
        storeU64 arr (8 * i) (← loadU64 arr 0)
    else
      SolanaM.require (d == ABI.nonDupMarker) errBadAccount
      storeU64 arr (8 * i) next
    collectAllowDupLoop next arr (i + 1) count dupIdx
  else return ()
termination_by (count - i).toNat
decreasing_by
  have hlt : i.toNat < count.toNat := h
  have hcb : count.toNat < 2 ^ 64 := count.toBitVec.isLt
  have hmax : i.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt hcb
  have hi1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hmax]
  have hle1 : i ≤ count := UInt64.le_of_lt h
  have hle2 : i + 1 ≤ count := by
    change (i + 1).toNat ≤ count.toNat
    omega
  rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hi1]
  omega

@[noinline] private def collectAllowDup0 (a0 arr : Ptr) (count dupIdx : UInt64) : SolanaM Unit := do
  SolanaM.require ((← rawLoadU8 a0) == ABI.nonDupMarker) errBadAccount
  storeU64 arr 0 a0
  collectAllowDupLoop a0 arr 1 count dupIdx

@[noinline] private def runOpen (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 88
  SolanaM.require (n == 11 && len == 34) Err.invalidInstructionData
  collectAllowDup0 a0 arr 11 99
  handleOpen arr data program

@[noinline] private def runBuy (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 72
  SolanaM.require (n == 9 && len == 22) Err.invalidInstructionData
  collectAllowDup0 a0 arr 9 99
  handleBuy arr data program

@[noinline] private def runSell (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 72
  SolanaM.require (n == 9 && len == 18) Err.invalidInstructionData
  collectAllowDup0 a0 arr 9 99
  handleSell arr data program

@[noinline] private def runReopen (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 8
  SolanaM.require (n == 1 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 1 99
  handleReopen arr data program

@[noinline] private def runGraduate (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 184
  SolanaM.require (n == 23 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 23 99
  handleGraduate arr data program

@[noinline] private def runRedeemResolved (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 136
  SolanaM.require (n == 17 && len == 22) Err.invalidInstructionData
  collectAllowDup0 a0 arr 17 99
  handleRedeemResolved arr data program

@[noinline] private def runRelaunch (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 104
  SolanaM.require (n == 13 && len == 34) Err.invalidInstructionData
  collectAllowDup0 a0 arr 13 99
  handleRelaunch arr data program

@[noinline] private def runSettleFees (n a0 _data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 80
  SolanaM.require (n == 10 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 10 99
  handleSettleFees arr program

@[noinline] private def runSweep (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 40
  SolanaM.require (n == 5 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 5 99
  handleSweep arr data program

@[noinline] private def runResetUnderfundedCurve (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 88
  SolanaM.require (n == 11 && len == 2) Err.invalidInstructionData
  collectAllowDup0 a0 arr 11 99
  handleResetUnderfundedCurve arr data program

@[noinline] private def runRequestDeposit (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 88
  SolanaM.require (n == 11 && len == 21) Err.invalidInstructionData
  collectAllowDup0 a0 arr 11 99
  handleRequestDeposit arr data program

@[noinline] private def runSettleLocked (n a0 _data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 128
  SolanaM.require (n == 16 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 16 99
  handleSettleLocked arr program

@[noinline] private def runCollectLocked (n a0 _data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 64
  SolanaM.require (n == 8 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 8 99
  handleCollectLocked arr program

@[noinline] private def runRecoverOrphan (n a0 _data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 104
  SolanaM.require (n == 13 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 13 99
  handleRecoverOrphan arr program

@[noinline] private def runRequestRedeem (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 80
  SolanaM.require (n == 10 && len == 26) Err.invalidInstructionData
  collectAllowDup0 a0 arr 10 99
  handleRequestRedeem arr data program

@[noinline] private def runAssertPosition (n a0 data len : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 16
  SolanaM.require (n == 2 && len == 10) Err.invalidInstructionData
  collect2 a0 arr
  handleAssertPosition arr data

@[noinline] private def runRefundResetHolder (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 72
  SolanaM.require (n == 9 && len == 9) Err.invalidInstructionData
  collectAllowDup0 a0 arr 9 99
  handleRefundResetHolder arr data program

@[noinline] private def runRefreshCapacity (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 80
  SolanaM.require (n == 10 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 10 99
  handleRefreshCapacity arr data program

@[noinline] private def runClearActiveMarket (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 24
  SolanaM.require (n == 3 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 3 99
  handleClearActiveMarket arr data program

@[noinline] private def runExecuteLpRequest (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 160
  SolanaM.require (n == 20 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 20 14
  handleExecuteLpRequest arr data program

@[noinline] private def runCancelLpRequest (n a0 data len program : UInt64) : SolanaM Unit := do
  let arr ← stackAlloc 80
  SolanaM.require (n == 10 && len == 1) Err.invalidInstructionData
  collectAllowDup0 a0 arr 10 5
  handleCancelLpRequest arr data program

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then runOpen n a0 ix.ptr ix.len program
  else if op == 1 then runBuy n a0 ix.ptr ix.len program
  else if op == 3 then runSell n a0 ix.ptr ix.len program
  else if op == 5 then runReopen n a0 ix.ptr ix.len program
  else if op == 6 then runGraduate n a0 ix.ptr ix.len program
  else if op == 7 then runRedeemResolved n a0 ix.ptr ix.len program
  else if op == 8 then runRelaunch n a0 ix.ptr ix.len program
  else if op == 9 then runSettleFees n a0 ix.ptr ix.len program
  else if op == 10 then runSweep n a0 ix.ptr ix.len program
  else if op == 11 then runResetUnderfundedCurve n a0 ix.ptr ix.len program
  else if op == 12 then runRequestDeposit n a0 ix.ptr ix.len program
  else if op == 13 then runSettleLocked n a0 ix.ptr ix.len program
  else if op == 14 then runCollectLocked n a0 ix.ptr ix.len program
  else if op == 15 then runRecoverOrphan n a0 ix.ptr ix.len program
  else if op == 16 then runRequestRedeem n a0 ix.ptr ix.len program
  else if op == 17 then runAssertPosition n a0 ix.ptr ix.len
  else if op == 18 then runRefundResetHolder n a0 ix.ptr ix.len program
  else if op == 19 then runRefreshCapacity n a0 ix.ptr ix.len program
  else if op == 20 then runClearActiveMarket n a0 ix.ptr ix.len program
  else if op == 21 then runExecuteLpRequest n a0 ix.ptr ix.len program
  else if op == 22 then runCancelLpRequest n a0 ix.ptr ix.len program
  else SolanaM.fail Err.invalidInstructionData

end PerpUpG0002.Launch
