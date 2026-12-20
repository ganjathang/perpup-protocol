/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Shared constants, layouts, PDA/CPI helpers, exact integer ceiling rent,
  destination guards and account closures for Generation 2 Launch.
  All @[noinline] helpers keep <= 5 explicit arguments for lean-svm@be6aa017.
-/
import LeanSVM
import PerpUpG0002.Launch.Terms

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace PerpUpG0002.Launch

/-! ### Error codes -/
abbrev errBadState : UInt64 := 900
abbrev errBadAccount : UInt64 := 901
abbrev errBadAmount : UInt64 := 902
abbrev errSlippage : UInt64 := 903
abbrev errBadAccounting : UInt64 := 904
abbrev errBadEvidence : UInt64 := 905
abbrev errStaleEvidence : UInt64 := 906
abbrev errTooEarly : UInt64 := 909
abbrev errDust : UInt64 := 911
abbrev errResidualPending : UInt64 := 912
abbrev errNoHolders : UInt64 := 913
abbrev errBadPrice : UInt64 := 914
abbrev errCap : UInt64 := 915
abbrev errHasShares : UInt64 := 919
abbrev errBadTier : UInt64 := 920
abbrev errPreviousActive : UInt64 := 921
abbrev errStaleLeg : UInt64 := 922
abbrev errSpotMismatch : UInt64 := 927
abbrev errZeroEquity : UInt64 := 928
abbrev errNotSettleable : UInt64 := 929
abbrev errLotUsed : UInt64 := 930
abbrev errTermMismatch : UInt64 := 931
abbrev errRequestNotReady : UInt64 := 932
abbrev errRequestExpired : UInt64 := 933
abbrev errResetThresholdNotMet : UInt64 := 934
abbrev errDestinationForbidden : UInt64 := 935
abbrev errCapacityUnchanged : UInt64 := 936
abbrev errPendingProfitTooHigh : UInt64 := 937

/-! ### Magics, sizes and PDA tags -/
abbrev curveMagic : UInt64 := 0x3445565255435550     -- "PUCURVE4"
abbrev mintStateMagic : UInt64 := 0x3130544e494d5550 -- "PUMINT01"
abbrev lotMagic : UInt64 := 0x313030544f4c5550       -- "PULOT001"
abbrev epochEndMagic : UInt64 := 0x3130444e454c5550  -- "PULEND01"
abbrev lpReqMagic : UInt64 := 0x31305152504c5550     -- "PULPRQ01"
abbrev resetMagic : UInt64 := 0x3130305453525550     -- "PURST001"

abbrev curveSize : UInt64 := 464
abbrev mintStateSize : UInt64 := 72
abbrev lpReqSize : UInt64 := 184
abbrev resetSize : UInt64 := 96
abbrev lotSize : UInt64 := 104
abbrev epochEndSize : UInt64 := 32
abbrev feedSize : UInt64 := 288
abbrev mintSize : UInt64 := 82
abbrev tokenSize : UInt64 := 165

abbrev curveTag : UInt32 := 0x76727563     -- "curv"
abbrev mintStateTag : UInt32 := 0x73746e6d -- "mnts"
abbrev shareTag : UInt32 := 0x72616873     -- "shar"
abbrev escrowTag : UInt32 := 0x72637365    -- "escr"
abbrev feeTag : UInt32 := 0x63736566       -- "fesc"
abbrev releaseTag : UInt32 := 0x63736572   -- "resc"
abbrev depEscrowTag : UInt32 := 0x63736564 -- "desc"
abbrev shareEscrowTag : UInt32 := 0x63736573 -- "sesc"
abbrev resetEscrowTag : UInt32 := 0x65747372 -- "rste"
abbrev resetRecordTag : UInt32 := 0x72747372 -- "rstr"
abbrev lpReqTag : UInt32 := 0x7172706c     -- "lprq"
abbrev marketTag : UInt32 := 0x746b726d    -- "mrkt"
abbrev adapterTag : UInt32 := 0x74706461   -- "adpt"
abbrev portfolioTag : UInt32 := 0x5f6c6670 -- "pfl_"
abbrev matcherTag : UInt32 := 0x7874636d   -- "mctx"
abbrev rewardTag : UInt32 := 0x64727772    -- "rwrd"
abbrev lotTag : UInt32 := 0x5f746f6c       -- "lot_"
abbrev epochEndTag : UInt32 := 0x646e656c  -- "lend"
abbrev oracleTag : UInt32 := 0x6361726f    -- "orac" (adapter program namespace)

abbrev unsignedTimeLimit : UInt64 := 0x8000000000000000
abbrev pythV2Disc : UInt64 := 0xcdf47e9d6323f122
abbrev expoE6 : UInt32 := 0xfffffffa

/-! ### Account offset namespaces -/
namespace CurveOff
  abbrev phase               : UInt64 := 8
  abbrev bump                : UInt64 := 9
  abbrev reopened            : UInt64 := 10
  abbrev tier                : UInt64 := 11
  abbrev epoch               : UInt64 := 12
  abbrev lotExp              : UInt64 := 14
  abbrev rewardBump          : UInt64 := 15
  abbrev mint                : UInt64 := 16
  abbrev shares              : UInt64 := 48
  abbrev escrow              : UInt64 := 80
  abbrev feeEscrow           : UInt64 := 112
  abbrev target              : UInt64 := 144
  abbrev virtualQuote        : UInt64 := 152
  abbrev virtualShares       : UInt64 := 160
  abbrev reserve             : UInt64 := 168
  abbrev frozenAt            : UInt64 := 176
  abbrev graduatedAt         : UInt64 := 184
  abbrev market              : UInt64 := 192
  abbrev portfolio           : UInt64 := 224
  abbrev matcherCtx          : UInt64 := 256
  abbrev releaseEscrow       : UInt64 := 288
  abbrev feed                : UInt64 := 320
  abbrev marketId            : UInt64 := 352
  abbrev migrationPrice      : UInt64 := 360
  abbrev migrationDepth      : UInt64 := 368
  abbrev bufferSeed          : UInt64 := 376
  abbrev feeCarry            : UInt64 := 384
  abbrev lockedShares        : UInt64 := 392
  abbrev lockEpoch           : UInt64 := 400
  abbrev matcherVersion      : UInt64 := 408
  abbrev resetNonce          : UInt64 := 412
  abbrev lastRiskBase        : UInt64 := 416
  abbrev treasuryAccrued     : UInt64 := 424
  abbrev orphanEscrowed      : UInt64 := 432
  abbrev pendingDepositQuote : UInt64 := 440
  abbrev pendingRedeemShares : UInt64 := 448
  abbrev openedAt            : UInt64 := 456
end CurveOff

namespace MintStateOff
  abbrev bump         : UInt64 := 8
  abbrev epoch        : UInt64 := 10
  abbrev mint         : UInt64 := 16
  abbrev activeMarket : UInt64 := 48
end MintStateOff

namespace LpReqOff
  abbrev bump        : UInt64 := 8
  abbrev kind        : UInt64 := 9
  abbrev flags       : UInt64 := 10
  abbrev state       : UInt64 := 11
  abbrev nonce       : UInt64 := 12
  abbrev curve       : UInt64 := 16
  abbrev user        : UInt64 := 48
  abbrev quoteAcc    : UInt64 := 80
  abbrev shareAcc    : UInt64 := 112
  abbrev amount      : UInt64 := 144
  abbrev minOut      : UInt64 := 152
  abbrev requestSlot : UInt64 := 160
  abbrev requestTime : UInt64 := 168
  abbrev lockLot     : UInt64 := 176
end LpReqOff

namespace ResetOff
  abbrev bump             : UInt64 := 8
  abbrev resetNonce       : UInt64 := 10
  abbrev curve            : UInt64 := 16
  abbrev oldShareMint     : UInt64 := 48
  abbrev remainingSupply  : UInt64 := 80
  abbrev remainingReserve : UInt64 := 88
end ResetOff

/-! ### Basic accessors & key checks (all <= 5 args, flat bools) -/

@[inline] def acc (arr : Ptr) (i : UInt64) : SolanaM AccountView :=
  loadU64 arr (8 * i)

@[inline] def balance (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) 64

@[inline] def supply (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) 36

@[inline] def capital (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) 88

@[inline] def readClock (clock : Ptr) : SolanaM Unit := do
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

@[inline] def quoteKey (p : Ptr) : SolanaM Bool :=
  keyIs p QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3

@[inline] def tokenKey (p : Ptr) : SolanaM Bool :=
  keyIs p TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

@[inline] def coreKey (p : Ptr) : SolanaM Bool :=
  keyIs p CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3

@[inline] def dexKey (p : Ptr) : SolanaM Bool :=
  keyIs p DEX_0 DEX_1 DEX_2 DEX_3

@[inline] def systemKey (p : Ptr) : SolanaM Bool :=
  keyIs p 0 0 0 0

@[inline] def sameKey (a : AccountView) (key : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a) key) errBadAccount

@[noinline] def requireProgram (a : AccountView) (p0 p1 p2 p3 : UInt64) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr a) p0 p1 p2 p3) errBadAccount
  SolanaM.require (← AccountView.isExecutable a) errBadAccount

@[inline] def requireTokenProgram (a : AccountView) : SolanaM Unit :=
  requireProgram a TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

@[inline] def requireCoreProgram (a : AccountView) : SolanaM Unit :=
  requireProgram a CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3

/-! ### Exact integer ceiling rent exemption (IEEE-754 binary64, no FP) -/

@[inline] def rentCeilPure (rate bytes bits : UInt64) : Option UInt64 :=
  let sign := bits >>> 63
  let expBits := (bits >>> 52) &&& 0x7ff
  let frac := bits &&& 0xfffffffffffff
  if sign != 0 || expBits < 1012 || expBits > 1086 then none
  else
    let base := rate * bytes
    if rate != 0 && base / rate != bytes then none
    else if base == 0 then some 0
    else
      let mant := ((1 : UInt64) <<< 52) ||| frac
      if expBits < 1075 then
        let rshift := 1075 - expBits
        let denom := (1 : UInt64) <<< rshift
        let prod := base.toNat * mant.toNat
        let q := (prod + denom.toNat - 1) / denom.toNat
        if q < 2^64 then some q.toUInt64 else none
      else
        let lshift := expBits - 1075
        let factor := mant <<< lshift
        let prod := base.toNat * factor.toNat
        if prod < 2^64 then some prod.toUInt64 else none

@[noinline] def rentExemptCeil (space : UInt64) : SolanaM UInt64 := do
  let rent ← stackAlloc 24
  let rc ← sysGetRent rent
  SolanaM.require (rc == 0) rc
  let rate ← loadU64 rent 0
  let bits ← loadU64 rent 8
  let sign := bits >>> 63
  let expBits := (bits >>> 52) &&& 0x7ff
  let frac := bits &&& 0xfffffffffffff
  SolanaM.require (sign == 0 && expBits >= 1012 && expBits <= 1086) errBadAccount
  let bytes ← checkedAdd64 space 128
  let base ← checkedMul64 rate bytes
  if base == 0 then return 0
  let mant := ((1 : UInt64) <<< 52) ||| frac
  if expBits < 1075 then
    let rshift := 1075 - expBits
    let denom := (1 : UInt64) <<< rshift
    mulDiv64Ceil base mant denom
  else
    let lshift := expBits - 1075
    let factor := mant <<< lshift
    checkedMul64 base factor

/-! ### Token, destination, curve and market checks -/

@[noinline] def plainQuote (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.ownerPtr a)) errBadAccount
  SolanaM.require ((← AccountView.dataLen a) == tokenSize) errBadAccount
  let d := AccountView.dataPtr a
  SolanaM.require (← quoteKey d) errBadAccount
  SolanaM.require ((← loadU8 d 108) == 1) errBadAccount
  SolanaM.require ((← loadU32 d 72) == 0) errBadAccount
  SolanaM.require ((← loadU32 d 129) == 0) errBadAccount

/-- Reject curve-, program-, system-, incinerator- or self-owned token destination authority. -/
@[noinline] def rejectBadDestAuth (dest : AccountView) (curve program : Ptr) : SolanaM Unit := do
  let auth := AccountView.dataPtr dest + 32
  SolanaM.require (!(← pubkeyEq auth curve)) errDestinationForbidden
  SolanaM.require (!(← pubkeyEq auth program)) errDestinationForbidden
  SolanaM.require (!(← systemKey auth)) errDestinationForbidden
  SolanaM.require (!(← keyIs auth INCINERATOR_0 INCINERATOR_1 INCINERATOR_2 INCINERATOR_3)) errDestinationForbidden
  SolanaM.require (!(← pubkeyEq auth (AccountView.keyPtr dest))) errDestinationForbidden

/-- User payout quote account: refuses curve-, system-, incinerator-, program- or self-owned authority. -/
@[noinline] def plainUserQuote (dest : AccountView) (curve program : Ptr) : SolanaM Unit := do
  plainQuote dest
  rejectBadDestAuth dest curve program

@[noinline] def plainShareAcc (a : AccountView) (shareMint : Ptr) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.ownerPtr a)) errBadAccount
  SolanaM.require ((← AccountView.dataLen a) == tokenSize) errBadAccount
  let d := AccountView.dataPtr a
  SolanaM.require (← pubkeyEq d shareMint) errBadAccount
  SolanaM.require ((← loadU8 d 108) == 1) errBadAccount
  SolanaM.require ((← loadU32 d 72) == 0) errBadAccount
  SolanaM.require ((← loadU32 d 129) == 0) errBadAccount

/-- User LP share destination: refuses curve-, program-, system-, incinerator- or self-owned authority. -/
@[noinline] def plainUserShareAcc (dest : AccountView) (shareMint curve program : Ptr) : SolanaM Unit := do
  plainShareAcc dest shareMint
  rejectBadDestAuth dest curve program

@[noinline] def burnSource (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.ownerPtr a)) errBadAccount
  SolanaM.require ((← AccountView.dataLen a) == tokenSize) errBadAccount
  let owner := AccountView.dataPtr a + 32
  SolanaM.require (!(← systemKey owner)) errBadAccount
  SolanaM.require (!(← keyIs owner INCINERATOR_0 INCINERATOR_1 INCINERATOR_2 INCINERATOR_3)) errBadAccount

@[noinline] def treasuryAccount (a : AccountView) : SolanaM Unit := do
  plainQuote a
  SolanaM.require (← keyIs (AccountView.dataPtr a + 32)
    TREASURY_OWNER_0 TREASURY_OWNER_1 TREASURY_OWNER_2 TREASURY_OWNER_3) errBadAccount

/-- Accepts initialized (`state == 1`) or frozen (`state == 2`) treasury quote account. -/
@[noinline] def checkTreasuryAllowFrozen (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.ownerPtr a)) errBadAccount
  SolanaM.require ((← AccountView.dataLen a) == tokenSize) errBadAccount
  let d := AccountView.dataPtr a
  SolanaM.require (← quoteKey d) errBadAccount
  let st ← loadU8 d 108
  SolanaM.require (st == 1 || st == 2) errBadAccount
  SolanaM.require ((← loadU32 d 72) == 0) errBadAccount
  SolanaM.require ((← loadU32 d 129) == 0) errBadAccount
  SolanaM.require (← keyIs (d + 32)
    TREASURY_OWNER_0 TREASURY_OWNER_1 TREASURY_OWNER_2 TREASURY_OWNER_3) errBadAccount

@[noinline] def curveData (a : AccountView) (program : Ptr) (writable : Bool) : SolanaM Ptr := do
  if writable then
    SolanaM.require (← AccountView.isWritable a) errBadAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a) program) errBadAccount
  SolanaM.require ((← AccountView.dataLen a) == curveSize) errBadAccount
  let d := AccountView.dataPtr a
  SolanaM.require ((← loadU64 d 0) == curveMagic) errBadAccount
  return d

@[noinline] def corePortfolio (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← coreKey (AccountView.ownerPtr a)) errBadAccount
  SolanaM.require ((← AccountView.dataLen a) == 976) errBadAccount
  SolanaM.require ((← loadU32 (AccountView.dataPtr a) 0) == 0x4f4c4650) errBadAccount

@[noinline] def liveMarket (a : AccountView) : SolanaM Bool := do
  if !(← coreKey (AccountView.ownerPtr a)) then return false
  let lam ← AccountView.lamports a
  if lam == 0 then return false
  let len ← AccountView.dataLen a
  if len != 464 then return false
  let magic ← loadU32 (AccountView.dataPtr a) 0
  return magic == 0x50544b4d

@[noinline] def requirePriorMarket (market : AccountView) : SolanaM Unit := do
  let live ← liveMarket market
  if live then
    SolanaM.require ((← loadU8 (AccountView.dataPtr market) 4) == 2) errPreviousActive

@[noinline] def checkDex (dex vault : AccountView) : SolanaM Unit := do
  SolanaM.require (← dexKey (AccountView.keyPtr dex)) errBadAccount
  SolanaM.require (← coreKey (AccountView.ownerPtr dex)) errBadAccount
  SolanaM.require ((← AccountView.dataLen dex) == 136) errBadAccount
  let d := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 d 0) == 0x58454450) errBadAccount
  SolanaM.require (← quoteKey (d + 8)) errBadAccount
  SolanaM.require ((← loadU8 d 6) == QUOTE_DECIMALS) errBadAccount
  sameKey vault (d + 40)
  plainQuote vault
  sameKey vault (AccountView.dataPtr vault + 32)

@[inline] def freshTime (now published age : UInt64) : Bool :=
  now < unsignedTimeLimit && published < unsignedTimeLimit &&
    (if published > now then published - now <= MAX_CLOCK_SKEW_SECONDS
     else now - published <= age)

/-- Validate a 288-byte Generation 2 FEED account; returns price E6. -/
@[noinline] def checkFeedV2 (feed : AccountView) (c : Ptr) : SolanaM UInt64 := do
  SolanaM.require (← keyIs (AccountView.ownerPtr feed)
    FEED_PROGRAM_0 FEED_PROGRAM_1 FEED_PROGRAM_2 FEED_PROGRAM_3) errBadEvidence
  SolanaM.require ((← AccountView.dataLen feed) == feedSize) errBadEvidence
  let d := AccountView.dataPtr feed
  SolanaM.require ((← loadU64 d 0) == pythV2Disc) errBadEvidence
  SolanaM.require ((← loadU8 d 40) == 1) errBadEvidence
  SolanaM.require ((← loadU32 d 89) == expoE6) errBadEvidence
  SolanaM.require (← pubkeyEq (d + 41) (c + CurveOff.mint)) errBadEvidence
  let price ← loadU64 d 73
  SolanaM.require (price > 0 && price <= MAX_PRICE) errBadEvidence
  let conf ← loadU64 d 81
  SolanaM.require (conf <= (← mulDiv64 price MAX_CONF_BPS BPS)) errBadEvidence
  return price

/-- Post-graduation FEED v2 check: additionally pins `feed.lotExp == curve.lotExp`. -/
@[noinline] def checkFeedV2Grad (feed : AccountView) (c : Ptr) : SolanaM UInt64 := do
  let price ← checkFeedV2 feed c
  SolanaM.require ((← loadU8 (AccountView.dataPtr feed) 232) == (← loadU8 c CurveOff.lotExp)) errBadEvidence
  return price

/-! ### PDA seed helpers & creation (all <= 5 args) -/

@[inline] def seedStart (s : Ptr) (tag : UInt32) (key : Ptr) : SolanaM Unit := do
  storeU32 s 0 tag
  storeU64 s 16 s
  storeU64 s 24 4
  storeU64 s 32 key
  storeU64 s 40 32

@[inline] def seedSlot (s : Ptr) (i : UInt64) (key : Ptr) (size : UInt64) : SolanaM Unit := do
  storeU64 s (16 + 16 * i) key
  storeU64 s (24 + 16 * i) size

@[inline] def signer (s : Ptr) (n : UInt64) : SolanaM Ptr := do
  seedSlot s n (s + 4) 1
  storeU64 s 112 (s + 16)
  storeU64 s 120 (n + 1)
  return s + 112

@[inline] def curveSigner (s c : Ptr) : SolanaM Ptr := do
  seedStart s curveTag (c + CurveOff.mint)
  storeU8 s 4 (← loadU8 c CurveOff.bump)
  seedSlot s 2 (c + CurveOff.epoch) 2
  signer s 3

@[inline] def findAddress (s : Ptr) (n : UInt64) (a : AccountView) (program : Ptr) : SolanaM UInt8 := do
  let rc ← sysTryFindProgramAddress (s + 16) n program (s + 128) (s + 160)
  SolanaM.require (rc == 0) errBadAccount
  sameKey a (s + 128)
  loadU8 s 160

@[noinline] def derivePda (tag : UInt32) (key program output : Ptr) : SolanaM UInt8 := do
  let seeds ← stackAlloc 48
  storeU32 seeds 0 tag
  storeU64 seeds 8 seeds
  storeU64 seeds 16 4
  storeU64 seeds 24 key
  storeU64 seeds 32 32
  let rc ← sysTryFindProgramAddress (seeds + 8) 2 program output (seeds + 40)
  SolanaM.require (rc == 0) errBadAccount
  loadU8 seeds 40

@[noinline] def verifyPda (a : AccountView) (tag : UInt32) (key program : Ptr) : SolanaM UInt8 := do
  let p ← stackAlloc 32
  let bump ← derivePda tag key program p
  sameKey a p
  return bump

@[noinline] def requireThreeSeedU16Pda (target : AccountView) (program : Ptr) (tag : UInt32)
    (key : Ptr) (idx : UInt16) : SolanaM UInt8 := do
  let s ← stackAlloc 184
  seedStart s tag key
  storeU16 s 168 idx
  seedSlot s 2 (s + 168) 2
  findAddress s 3 target program

@[noinline] def requireThreeSeedU32Pda (target : AccountView) (program : Ptr) (tag : UInt32)
    (key : Ptr) (idx : UInt32) : SolanaM UInt8 := do
  let s ← stackAlloc 184
  seedStart s tag key
  storeU32 s 168 idx
  seedSlot s 2 (s + 168) 4
  findAddress s 3 target program

@[noinline] def requireCurvePda (target : AccountView) (program mint : Ptr) (epoch : UInt16) : SolanaM UInt8 :=
  requireThreeSeedU16Pda target program curveTag mint epoch

@[noinline] def allocatePda (system target : AccountView) (size : UInt64) (seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 128
  writeMeta (buf + 40) target 1 1
  writeAccountInfo (buf + 56) target
  storeU32 buf 112 8
  storeU64 buf 116 size
  writeInstruction buf (AccountView.keyPtr system) (buf + 40) 1 (buf + 112) 12
  let rc ← sysInvokeSignedC buf (buf + 56) 1 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def assignPda (system target : AccountView) (owner seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 152
  writeMeta (buf + 40) target 1 1
  writeAccountInfo (buf + 56) target
  storeU32 buf 112 1
  pubkeyCopy (buf + 116) owner
  writeInstruction buf (AccountView.keyPtr system) (buf + 40) 1 (buf + 112) 36
  let rc ← sysInvokeSignedC buf (buf + 56) 1 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def fundNew (payer target system : AccountView) (size : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen target) == 0 &&
    (← systemKey (AccountView.ownerPtr target))) errBadState
  SolanaM.require (← AccountView.isWritable target) errBadAccount
  let need ← rentExemptCeil size
  let held ← AccountView.lamports target
  if held < need then systemTransfer system payer target (need - held)

/-- Fund a program-owned PDA `dst` directly out of another program-owned PDA `src` (e.g. `lpRequest`).
    Must be called AFTER all CPIs involving `src` or `dst` so Solana's CPI balance check stays exact. -/
@[noinline] def fundFromOwned (src dst : AccountView) (size : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dst) (AccountView.ownerPtr src)) errBadAccount
  SolanaM.require (← AccountView.isWritable src) errBadAccount
  SolanaM.require (← AccountView.isWritable dst) errBadAccount
  let need ← rentExemptCeil size
  let held ← AccountView.lamports dst
  if held < need then
    let delta := need - held
    let srcLam ← AccountView.lamports src
    SolanaM.require (srcLam >= delta) errBadAccounting
    AccountView.setLamports src (srcLam - delta)
    AccountView.setLamports dst need

@[inline] def createPdaDirect (payer target system : AccountView) (owner seeds : Ptr) (size : UInt64) : SolanaM Unit := do
  fundNew payer target system size
  allocatePda system target size seeds
  assignPda system target owner seeds

@[noinline] def createTwoSeed (payer target system : AccountView) (metaPtr : Ptr) (size : UInt64) : SolanaM Unit := do
  let s ← stackAlloc 184
  let owner ← loadU64 metaPtr 0
  let tag ← loadU32 metaPtr 8
  let key ← loadU64 metaPtr 16
  let bump ← loadU8 metaPtr 24
  seedStart s tag key
  storeU8 s 4 bump
  let seeds ← signer s 2
  fundNew payer target system size
  allocatePda system target size seeds
  assignPda system target owner seeds

@[noinline] def createThreeSeedU16 (payer target system : AccountView) (metaPtr : Ptr) (size : UInt64) : SolanaM Unit := do
  let s ← stackAlloc 184
  let owner ← loadU64 metaPtr 0
  let tag ← loadU32 metaPtr 8
  let key ← loadU64 metaPtr 16
  let idx ← loadU16 metaPtr 24
  let bump ← loadU8 metaPtr 32
  seedStart s tag key
  storeU16 s 168 idx
  seedSlot s 2 (s + 168) 2
  storeU8 s 4 bump
  let seeds ← signer s 3
  fundNew payer target system size
  allocatePda system target size seeds
  assignPda system target owner seeds

@[noinline] def createThreeSeedU32 (payer target system : AccountView) (metaPtr : Ptr) (size : UInt64) : SolanaM Unit := do
  let s ← stackAlloc 184
  let owner ← loadU64 metaPtr 0
  let tag ← loadU32 metaPtr 8
  let key ← loadU64 metaPtr 16
  let idx ← loadU32 metaPtr 24
  let bump ← loadU8 metaPtr 32
  seedStart s tag key
  storeU32 s 168 idx
  seedSlot s 2 (s + 168) 4
  storeU8 s 4 bump
  let seeds ← signer s 3
  fundNew payer target system size
  allocatePda system target size seeds
  assignPda system target owner seeds

/-! ### PDA closure helpers (zero data + full lamport refund) -/

@[noinline] def closePda104 (pda dest : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable pda) errBadAccount
  SolanaM.require (← AccountView.isWritable dest) errBadAccount
  let d := AccountView.dataPtr pda
  storeU64 d 0 0; storeU64 d 8 0; storeU64 d 16 0; storeU64 d 24 0
  storeU64 d 32 0; storeU64 d 40 0; storeU64 d 48 0; storeU64 d 56 0
  storeU64 d 64 0; storeU64 d 72 0; storeU64 d 80 0; storeU64 d 88 0
  storeU64 d 96 0
  let lam ← AccountView.lamports pda
  let dstLam ← AccountView.lamports dest
  AccountView.setLamports dest (← checkedAdd64 dstLam lam)
  AccountView.setLamports pda 0

@[noinline] def closePda184 (pda dest : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable pda) errBadAccount
  SolanaM.require (← AccountView.isWritable dest) errBadAccount
  let d := AccountView.dataPtr pda
  storeU64 d 0 0; storeU64 d 8 0; storeU64 d 16 0; storeU64 d 24 0
  storeU64 d 32 0; storeU64 d 40 0; storeU64 d 48 0; storeU64 d 56 0
  storeU64 d 64 0; storeU64 d 72 0; storeU64 d 80 0; storeU64 d 88 0
  storeU64 d 96 0; storeU64 d 104 0; storeU64 d 112 0; storeU64 d 120 0
  storeU64 d 128 0; storeU64 d 136 0; storeU64 d 144 0; storeU64 d 152 0
  storeU64 d 160 0; storeU64 d 168 0; storeU64 d 176 0
  let lam ← AccountView.lamports pda
  let dstLam ← AccountView.lamports dest
  AccountView.setLamports dest (← checkedAdd64 dstLam lam)
  AccountView.setLamports pda 0

/-! ### SPL Token CPI helpers (all <= 5 args) -/

@[noinline] def initMint (tokProg mint : AccountView) (authority : Ptr) : SolanaM Unit := do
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

/-- `args` holds `[mint:AccountView@0, amount:UInt64@8, decimals:UInt64@16]`. -/
@[noinline] def transferCheckedByCurve (tokProg source dest curve : AccountView) (args : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 472
  let mint : AccountView ← loadU64 args 0
  let amount ← loadU64 args 8
  let decimals := (← loadU64 args 16).toUInt8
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

@[noinline] def mintSharesByCurve (tokProg mint dest curve : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 400
  writeMeta (buf + 40) mint 1 0
  writeAccountInfo (buf + 88) mint
  writeMeta (buf + 56) dest 1 0
  writeAccountInfo (buf + 144) dest
  writeMeta (buf + 72) curve 0 1
  writeAccountInfo (buf + 200) curve
  let data := buf + 256
  storeU8 data 0 7
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr tokProg) (buf + 40) 3 data 9
  let seeds ← curveSigner (buf + 272) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def burnSharesByCurve (tokProg source mint curve : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 400
  writeMeta (buf + 40) source 1 0
  writeAccountInfo (buf + 88) source
  writeMeta (buf + 56) mint 1 0
  writeAccountInfo (buf + 144) mint
  writeMeta (buf + 72) curve 0 1
  writeAccountInfo (buf + 200) curve
  let data := buf + 256
  storeU8 data 0 8
  storeU64 data 1 amount
  writeInstruction buf (AccountView.keyPtr tokProg) (buf + 40) 3 data 9
  let seeds ← curveSigner (buf + 272) (AccountView.dataPtr curve)
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

end PerpUpG0002.Launch
