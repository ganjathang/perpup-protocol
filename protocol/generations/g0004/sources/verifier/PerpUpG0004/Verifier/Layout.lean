/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Error codes, account layouts and address tags of the Verifier. Constants only. The offsets of
  Core's and the Adapter's records are compared with upstream's own definitions in the proofs.
-/
import LeanSVM

open LeanSVM

namespace PerpUpG0004.Verifier

/-! ### Error codes: instruction and release -/
abbrev errMalformed : UInt64 := 1300
abbrev errRelease : UInt64 := 1301
abbrev errOtherVerifier : UInt64 := 1372
abbrev errInterface : UInt64 := 1327
abbrev errSchema : UInt64 := 1328
abbrev errPrivilege : UInt64 := 1329
abbrev errComponentCount : UInt64 := 1370
abbrev errPolicy : UInt64 := 1326

/-! ### Error codes: addresses -/
abbrev errPoolAddress : UInt64 := 1349
abbrev errMarketAddress : UInt64 := 1302
abbrev errAdapterAddress : UInt64 := 1324
abbrev errPortfolioAddress : UInt64 := 1314
abbrev errMatcherAddress : UInt64 := 1321
abbrev errStoredOracle : UInt64 := 1306
abbrev errStoredReward : UInt64 := 1313
abbrev errDepositEscrow : UInt64 := 1351
abbrev errShareEscrow : UInt64 := 1352
abbrev errReleaseEscrow : UInt64 := 1353
abbrev errFeeEscrow : UInt64 := 1367
abbrev errReserveReceiver : UInt64 := 1371
abbrev errBufferReceiver : UInt64 := 1398
abbrev errTailBump : UInt64 := 1354
abbrev errPoolBump : UInt64 := 1373
abbrev errRewardBump : UInt64 := 1374
abbrev errOracleBump : UInt64 := 1375

/-! ### Error codes: price evidence -/
abbrev errEvidenceOwner : UInt64 := 1355
abbrev errEvidenceLayout : UInt64 := 1376
abbrev errEvidenceAddress : UInt64 := 1377
abbrev errEvidenceNames : UInt64 := 1529
abbrev errReferenceForm : UInt64 := 1378
abbrev errReferenceAddress : UInt64 := 1379
abbrev errNoHistory : UInt64 := 1525
abbrev errNoSelection : UInt64 := 1366
abbrev errOtherUnit : UInt64 := 1380
abbrev errRound : UInt64 := 1368
abbrev errRoundTime : UInt64 := 1381
abbrev errPrice : UInt64 := 1356
abbrev errConfidence : UInt64 := 1358
abbrev errArmed : UInt64 := 1361
abbrev errDepth : UInt64 := 1359
abbrev errDepthOverflow : UInt64 := 1382
abbrev errSignedSlotOld : UInt64 := 1365
abbrev errSignedSlotAhead : UInt64 := 1383
abbrev errObservedAhead : UInt64 := 1363
abbrev errObservedOld : UInt64 := 1384
abbrev errUnitId : UInt64 := 1357

/-! ### Error codes: market -/
abbrev errMarketForm : UInt64 := 1303
abbrev errMarketStatus : UInt64 := 1304
abbrev errMarketDex : UInt64 := 1305
abbrev errMarketSlot : UInt64 := 1330
abbrev errMarketPrice : UInt64 := 1307
abbrev errMarketParameters : UInt64 := 1386
abbrev errNoCapacity : UInt64 := 1308
abbrev errCeiling : UInt64 := 1360
abbrev errExposure : UInt64 := 1309
abbrev errAccumulators : UInt64 := 1331
abbrev errHistory : UInt64 := 1332
abbrev errMarketLifecycle : UInt64 := 1385
abbrev errMarketReserved : UInt64 := 1333
abbrev errMarketBuffer : UInt64 := 1310
abbrev errBufferAuthority : UInt64 := 1311
abbrev errInsuranceAuthority : UInt64 := 1312

/-! ### Error codes: portfolio, Matcher, Adapter -/
abbrev errPortfolioForm : UInt64 := 1315
abbrev errPortfolioDex : UInt64 := 1387
abbrev errPortfolioOwner : UInt64 := 1316
abbrev errPortfolioCapital : UInt64 := 1317
abbrev errPortfolioLocked : UInt64 := 1318
abbrev errPortfolioLegs : UInt64 := 1319
abbrev errPortfolioMatcher : UInt64 := 1320
abbrev errPortfolioHeader : UInt64 := 1334
abbrev errMatcherForm : UInt64 := 1388
abbrev errMatcherBinding : UInt64 := 1322
abbrev errMatcherParameters : UInt64 := 1389
abbrev errMatcherCapacity : UInt64 := 1323
abbrev errMatcherState : UInt64 := 1335
abbrev errMatcherFeedId : UInt64 := 1336
abbrev errAdapterForm : UInt64 := 1391
abbrev errAdapterBinding : UInt64 := 1325
abbrev errAdapterParameters : UInt64 := 1392
abbrev errAdapterState : UInt64 := 1337

/-! ### Error codes: DEX and vault -/
abbrev errDexNotRelease : UInt64 := 1393
abbrev errVaultNotRelease : UInt64 := 1394
abbrev errDexForm : UInt64 := 1339
abbrev errDexCollateral : UInt64 := 1340
abbrev errDexMarketId : UInt64 := 1341
abbrev errDexArithmetic : UInt64 := 1342
abbrev errDexPreState : UInt64 := 1347
abbrev errVaultForm : UInt64 := 1346
abbrev errVaultMint : UInt64 := 1526
abbrev errVaultAuthority : UInt64 := 1570
abbrev errVaultDelegate : UInt64 := 1527
abbrev errVaultClose : UInt64 := 1528
abbrev errVaultShort : UInt64 := 1571

/-! ### Error codes: pool -/
abbrev errPoolOwner : UInt64 := 1348
abbrev errPoolForm : UInt64 := 1397
abbrev errPoolMint : UInt64 := 1500
abbrev errPoolCurve : UInt64 := 1501
abbrev errPoolShareMint : UInt64 := 1502
abbrev errPoolMarket : UInt64 := 1503
abbrev errPoolPortfolio : UInt64 := 1504
abbrev errPoolMatcher : UInt64 := 1505
abbrev errPoolAdapter : UInt64 := 1506
abbrev errPoolFeed : UInt64 := 1507
abbrev errPoolReference : UInt64 := 1508
abbrev errPoolFeeEscrow : UInt64 := 1509
abbrev errPoolReleaseEscrow : UInt64 := 1510
abbrev errPoolDepositEscrow : UInt64 := 1511
abbrev errPoolShareEscrow : UInt64 := 1512
abbrev errPoolRelease : UInt64 := 1513
abbrev errPoolEpoch : UInt64 := 1514
abbrev errPoolMarketId : UInt64 := 1515
abbrev errPoolUnit : UInt64 := 1516
abbrev errPoolPrice : UInt64 := 1517
abbrev errPoolDepth : UInt64 := 1518
abbrev errPoolSlot : UInt64 := 1519
abbrev errPoolRiskBase : UInt64 := 1520
abbrev errPoolBufferSeed : UInt64 := 1521
abbrev errPoolMatcherVersion : UInt64 := 1522
abbrev errPoolCounters : UInt64 := 1350
abbrev errPoolReserved : UInt64 := 1523

/-! ### Error codes: the matcher's three quantities and what the pool record holds of them -/
abbrev errMatcherDepth : UInt64 := 1580
abbrev errMatcherBase : UInt64 := 1581
abbrev errMatcherMaxOi : UInt64 := 1582
abbrev errPoolDepthRisk : UInt64 := 1583
abbrev errPoolBaseCapacity : UInt64 := 1584

/-! ### Error codes: escrows. Each range holds the conditions of `Escrow` in that order. -/
abbrev depositEscrowErrors : UInt64 := 1530
abbrev shareEscrowErrors : UInt64 := 1540
abbrev releaseEscrowErrors : UInt64 := 1550
abbrev feeEscrowErrors : UInt64 := 1560
namespace Escrow
  abbrev form : UInt64 := 0
  abbrev mint : UInt64 := 1
  abbrev authority : UInt64 := 2
  abbrev balance : UInt64 := 3
  abbrev delegate : UInt64 := 4
  abbrev native : UInt64 := 5
  abbrev close : UInt64 := 6
end Escrow

/-! ### Error codes: supply -/
abbrev errSupply : UInt64 := 1362
abbrev errReserveZero : UInt64 := 1524

/-! ### What this Verifier implements -/
abbrev VERIFIER_INTERFACE : UInt16 := 1
abbrev SCHEMA : UInt64 := 2
abbrev COMPONENTS : UInt8 := 3

/-! ### Address tags (4) -/
abbrev poolTag : UInt32 := 0x76727563          -- "curv"
abbrev marketTag : UInt32 := 0x746b726d        -- "mrkt"
abbrev adapterTag : UInt32 := 0x74706461       -- "adpt"
abbrev oracleTag : UInt32 := 0x6361726f        -- "orac"
abbrev rewardTag : UInt32 := 0x64727772        -- "rwrd"
abbrev portfolioTag : UInt32 := 0x5f6c6670     -- "pfl_"
abbrev matcherTag : UInt32 := 0x7874636d       -- "mctx"
abbrev reserveTag : UInt32 := 0x72637365       -- "escr"
abbrev feeEscrowTag : UInt32 := 0x63736566     -- "fesc"
abbrev releaseEscrowTag : UInt32 := 0x63736572 -- "resc"
abbrev depositEscrowTag : UInt32 := 0x63736564 -- "desc"
abbrev shareEscrowTag : UInt32 := 0x63736573   -- "sesc"
abbrev priceTag : UInt32 := 0x6465666d         -- "mfed"
abbrev referenceTag : UInt32 := 0x7869666d     -- "mfix"

/-! ### Data of AssertGraduationV1 (9.1) -/
/-! `capital` is what the pool deposited as capital, `tradingFeeBps` the trading fee of the curve's terms. Until the
    market takes its fee from there, the fee is not compared: `Policy` sets the market's. -/
namespace Dat
  abbrev capital         : UInt64 := 1
  abbrev buffer          : UInt64 := 9
  abbrev supply          : UInt64 := 17
  abbrev mint            : UInt64 := 25
  abbrev curve           : UInt64 := 57
  abbrev shareMint       : UInt64 := 89
  abbrev epoch           : UInt64 := 121
  abbrev tradingFeeBps   : UInt64 := 123
  abbrev reserveReceiver : UInt64 := 125
  abbrev bufferReceiver  : UInt64 := 157
  abbrev preState        : UInt64 := 189
  abbrev unitId          : UInt64 := 221
  abbrev tailLen         : UInt64 := 229
  abbrev bumps           : UInt64 := 230
  abbrev size            : UInt64 := 240
end Dat

/-! ### ReleaseV1 (5.1) -/
abbrev releaseMagic : UInt64 := 0x3430304c45525550 -- "PUREL004"
abbrev releaseSize : UInt64 := 544
namespace Rel
  abbrev verifierIface  : UInt64 := 18
  abbrev componentCount : UInt64 := 26
  abbrev wrapper        : UInt64 := 64
  abbrev verifier       : UInt64 := 96
  abbrev feedProgram    : UInt64 := 128
  abbrev quoteMint      : UInt64 := 160
  abbrev vault          : UInt64 := 224
  abbrev preState       : UInt64 := 256
  abbrev core           : UInt64 := 288
  abbrev adapter        : UInt64 := 320
  abbrev matcher        : UInt64 := 352
  abbrev policy         : UInt64 := 416
  abbrev schemaId       : UInt64 := 512
end Rel

/-! ### PriceV3 and MintRefV1 (5.3) -/
abbrev priceMagic : UInt64 := 0xcdf47e9d6323f122
abbrev priceSize : UInt64 := 304
abbrev priceLayout : UInt16 := 3
namespace Price
  abbrev verification : UInt64 := 40
  abbrev feedId       : UInt64 := 41
  abbrev price        : UInt64 := 73
  abbrev conf         : UInt64 := 81
  abbrev exponent     : UInt64 := 89
  abbrev publishTime  : UInt64 := 93
  abbrev mintRef      : UInt64 := 136
  abbrev signedSlot   : UInt64 := 208
  abbrev depthA       : UInt64 := 216
  abbrev depthB       : UInt64 := 224
  abbrev unit         : UInt64 := 232
  abbrev bump         : UInt64 := 233
  abbrev digest       : UInt64 := 264
  abbrev layout       : UInt64 := 288
end Price
abbrev referenceMagic : UInt64 := 0x32304645524d5550 -- "PUMREF02"
abbrev referenceSize : UInt64 := 224
namespace Ref
  abbrev bump       : UInt64 := 8
  abbrev hasHistory : UInt64 := 9
  abbrev selValid   : UInt64 := 11
  abbrev selUnit    : UInt64 := 12
  abbrev armed      : UInt64 := 13
  abbrev time       : UInt64 := 64
  abbrev digest     : UInt64 := 112
  abbrev armedAt    : UInt64 := 136
end Ref

/-! ### PoolV1 -/
abbrev poolMagic : UInt64 := 0x33304c4f4f505550 -- "PUPOOL03"
abbrev poolSize : UInt64 := 640
namespace Pool
  abbrev bump           : UInt64 := 8
  abbrev rewardBump     : UInt64 := 9
  abbrev unit           : UInt64 := 10
  abbrev gapA           : UInt64 := 11
  abbrev epoch          : UInt64 := 12
  abbrev gapB           : UInt64 := 14
  abbrev mint           : UInt64 := 16
  abbrev curve          : UInt64 := 48
  abbrev shareMint      : UInt64 := 80
  abbrev market         : UInt64 := 112
  abbrev portfolio      : UInt64 := 144
  abbrev matcherCtx     : UInt64 := 176
  abbrev adapter        : UInt64 := 208
  abbrev feed           : UInt64 := 240
  abbrev mintRef        : UInt64 := 272
  abbrev feeEscrow      : UInt64 := 304
  abbrev releaseEscrow  : UInt64 := 336
  abbrev depositEscrow  : UInt64 := 368
  abbrev shareEscrow    : UInt64 := 400
  abbrev release        : UInt64 := 432
  abbrev marketId       : UInt64 := 464
  abbrev migrationPrice : UInt64 := 472
  abbrev migrationDepth : UInt64 := 480
  abbrev reservation    : UInt64 := 488
  abbrev shareAccounts  : UInt64 := 496 -- four words, zero until the share accounting exists
  abbrev depthRisk      : UInt64 := 528
  abbrev incomeAccounts : UInt64 := 536 -- eight words, zero until then
  abbrev graduatedSlot  : UInt64 := 600
  abbrev lateAccounts   : UInt64 := 608 -- three words, zero until then
  abbrev baseCapacity   : UInt64 := 632
  -- Words of the share accounting, which the Verifier reads only for an emptied pool.
  abbrev lockedShares   : UInt64 := 504
  abbrev pendingRedeem  : UInt64 := 568
  abbrev owedShares     : UInt64 := 584
end Pool

/-! ### SPL mint -/
abbrev mintSize : UInt64 := 82
namespace Mnt
  abbrev supply      : UInt64 := 36
  abbrev initialized : UInt64 := 45
end Mnt

/-! ### SPL token account -/
abbrev tokenSize : UInt64 := 165
namespace Tok
  abbrev owner           : UInt64 := 32
  abbrev amount          : UInt64 := 64
  abbrev delegate        : UInt64 := 72
  abbrev state           : UInt64 := 108
  abbrev native          : UInt64 := 109
  abbrev delegatedAmount : UInt64 := 121
  abbrev close           : UInt64 := 129
end Tok

/-! ### Core -/
abbrev dexMagic : UInt64 := 0x58454450 -- "PDEX"
abbrev dexSize : UInt64 := 80
namespace Dex
  abbrev decimals  : UInt64 := 5
  abbrev freeze    : UInt64 := 6
  abbrev quoteMint : UInt64 := 8
  abbrev vault     : UInt64 := 40
end Dex
abbrev marketMagic : UInt32 := 0x50544b4d -- "MKTP"
abbrev marketSize : UInt64 := 456
namespace Mkt
  abbrev status          : UInt64 := 4
  abbrev reserved        : UInt64 := 5
  abbrev maxFrontBps     : UInt64 := 6
  abbrev marketId        : UInt64 := 8
  abbrev dex             : UInt64 := 16
  abbrev oracleAuth      : UInt64 := 48
  abbrev rewardRecipient : UInt64 := 80
  abbrev insuranceAuth   : UInt64 := 112
  abbrev bufferAuth      : UInt64 := 144
  abbrev imBps           : UInt64 := 208
  abbrev mmBps           : UInt64 := 216
  abbrev liqFeeBps       : UInt64 := 224
  abbrev tradeFeeBps     : UInt64 := 232
  abbrev maxMoveBps      : UInt64 := 240
  abbrev maxOi           : UInt64 := 248
  abbrev minMm           : UInt64 := 256
  abbrev maxStaleness    : UInt64 := 264
  abbrev fundingCfg      : UInt64 := 272
  abbrev markPrice       : UInt64 := 280
  abbrev lastOracleSlot  : UInt64 := 288
  abbrev premiumEwma     : UInt64 := 296
  abbrev kLong           : UInt64 := 304
  abbrev kShort          : UInt64 := 312
  abbrev exposure        : UInt64 := 320 -- six words: open interest, raw basis, legs, realised pool
  abbrev insurance       : UInt64 := 368
  abbrev claims          : UInt64 := 376 -- two words: total positive pnl, fronted by insurance
  abbrev buffer          : UInt64 := 392
  abbrev history         : UInt64 := 400 -- six words: reward accrued, resolution, remainders, premium slot
  abbrev fundingOwed     : UInt64 := 448
end Mkt
/-- A biased zero of the price index, the premium average and the funding owed. -/
abbrev BIASED_ZERO : UInt64 := 0x4000000000000000
/-- Index units per price unit at the first price. -/
abbrev INDEX_PER_PRICE : UInt64 := 10000
abbrev portfolioMagic : UInt32 := 0x4f4c4650 -- "PFLO"
abbrev portfolioSize : UInt64 := 904
namespace Pfl
  abbrev reserved : UInt64 := 4
  abbrev dex      : UInt64 := 8
  abbrev owner    : UInt64 := 40
  abbrev matcher  : UInt64 := 72
  abbrev capital  : UInt64 := 104
  abbrev totals   : UInt64 := 112 -- three words
  abbrev legs     : UInt64 := 136 -- 96 words
end Pfl

/-! ### The Register's assertion about a market that ended. The code is the released one. -/
abbrev errNotResolved : UInt64 := 1364
/-! 1343, 1345 and 1395 belonged to the retired opcode 2 and are not used again. -/

/-! ### A pool that has no shares left -/
abbrev errShareMint : UInt64 := 1530
abbrev errShareSupply : UInt64 := 1531
abbrev errLockedShares : UInt64 := 1532
abbrev errPendingShares : UInt64 := 1533
abbrev errOwedShares : UInt64 := 1534
/-- First bytes of an account that Core closed. -/
abbrev closedMagic : UInt32 := 0x44454144 -- "DAED"

/-! ### Matcher context -/
abbrev matcherMagic : UInt32 := 0x5445524d -- "MRET"
abbrev matcherSize : UInt64 := 232
namespace Mtx
  abbrev status       : UInt64 := 4
  abbrev answer       : UInt64 := 8 -- seventeen words up to the settings
  abbrev portfolio    : UInt64 := 144
  abbrev marketId     : UInt64 := 176
  abbrev depth        : UInt64 := 184
  abbrev halfSpread   : UInt64 := 192
  abbrev skew         : UInt64 := 200
  abbrev slope        : UInt64 := 208
  abbrev maxOi        : UInt64 := 216
  abbrev baseCapacity : UInt64 := 224
end Mtx

/-! ### Adapter state -/
abbrev adapterMagic : UInt32 := 0x5044414f -- "OADP"
abbrev adapterSize : UInt64 := 464
namespace Adp
  abbrev oracleBump : UInt64 := 4
  abbrev feedType   : UInt64 := 5
  abbrev quoteType  : UInt64 := 6
  abbrev flags      : UInt64 := 7
  abbrev core       : UInt64 := 8
  abbrev market     : UInt64 := 40
  abbrev feed       : UInt64 := 72
  abbrev maxFeedAge : UInt64 := 104
  abbrev maxConf    : UInt64 := 112
  abbrev feedOwner  : UInt64 := 120
  abbrev feedId     : UInt64 := 152
  abbrev quoteFeed  : UInt64 := 184 -- twelve words
  abbrev ewmaAlpha  : UInt64 := 280
  abbrev average    : UInt64 := 288
  abbrev ewmaMaxDev : UInt64 := 296
  abbrev movedAt    : UInt64 := 304
  abbrev baseSeen   : UInt64 := 312
  abbrev baseLive   : UInt64 := 320
  abbrev baseId     : UInt64 := 328
  abbrev basePrice  : UInt64 := 336
  abbrev baseConf   : UInt64 := 344
  abbrev baseTime   : UInt64 := 352
  abbrev baseLooked : UInt64 := 360
  abbrev quote      : UInt64 := 368 -- seven words
  abbrev dex        : UInt64 := 424
  abbrev marketId   : UInt64 := 456
end Adp
abbrev FEED_TYPE_PYTH : UInt8 := 1
abbrev FLAG_PINNED_FEED : UInt8 := 2

end PerpUpG0004.Verifier
