/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Layouts of a pool's share accounting: the pool words that graduation leaves at zero, the request,
  the lot, the epoch end, their address tags, the fields read from other programs' accounts and the
  error codes. Constants only. The other pool fields are in Layout.lean, and every value of the policy
  in Policy.lean. Numbers shared with the released Wrapper mean the same.
-/
import PerpUpG0004.Wrapper.Layout

namespace PerpUpG0004.Wrapper

/-! ### The pool record, continued. The offsets are the released ones. -/
namespace Pool
  abbrev feeCarry            : UInt64 := 496
  abbrev lockedShares        : UInt64 := 504
  abbrev lockEpoch           : UInt64 := 512
  abbrev treasuryAccrued     : UInt64 := 536
  abbrev treasuryPaid        : UInt64 := 544
  abbrev ownerlessAccrued    : UInt64 := 552
  abbrev pendingDepositQuote : UInt64 := 560
  abbrev pendingRedeemShares : UInt64 := 568
  abbrev owedQuote           : UInt64 := 576
  abbrev owedShares          : UInt64 := 584
  abbrev settledUnpaid       : UInt64 := 608
  abbrev treasuryHeld        : UInt64 := 624
end Pool

/-! ### Request. Seeds: tag, pool, user, nonce u32 -/
abbrev requestTag : UInt32 := 0x7172706c         -- "lprq"
abbrev requestMagic : UInt64 := 0x32305152504c5550 -- "PULPRQ02"
abbrev requestSize : UInt64 := 208
namespace Req
  abbrev bump        : UInt64 := 8
  abbrev kind        : UInt64 := 9
  abbrev flags       : UInt64 := 10
  abbrev state       : UInt64 := 11
  abbrev nonce       : UInt64 := 12  -- u32
  abbrev pool        : UInt64 := 16
  abbrev user        : UInt64 := 48
  abbrev quoteAcc    : UInt64 := 80
  abbrev shareAcc    : UInt64 := 112
  abbrev amount      : UInt64 := 144
  abbrev minOut      : UInt64 := 152
  abbrev requestSlot : UInt64 := 160
  abbrev requestTime : UInt64 := 168
  abbrev lockLot     : UInt64 := 176 -- u32
  abbrev reserved    : UInt64 := 180 -- 4 bytes
  abbrev owedQuote   : UInt64 := 184
  abbrev owedShares  : UInt64 := 192
  abbrev maxForfeit  : UInt64 := 200
end Req
abbrev kindDeposit : UInt64 := 0
abbrev kindRedemption : UInt64 := 1
abbrev statePending : UInt64 := 0
abbrev stateCollectible : UInt64 := 3
abbrev flagAcceptZero : UInt64 := 1
abbrev flagNoLock : UInt64 := 4

/-! ### Lot. Seeds: tag, pool, holder, lot number u32.
    `lock == 0` marks a reserved lot; `start` then holds the nonce of its request. -/
abbrev lotTag : UInt32 := 0x5f746f6c             -- "lot_"
abbrev lotMagic : UInt64 := 0x313030544f4c5550   -- "PULOT001"
abbrev lotSize : UInt64 := 104
namespace Lot
  abbrev bump   : UInt64 := 8
  abbrev used   : UInt64 := 9
  abbrev number : UInt64 := 12 -- u32
  abbrev epoch  : UInt64 := 16
  abbrev pool   : UInt64 := 24
  abbrev holder : UInt64 := 56
  abbrev start  : UInt64 := 88
  abbrev lock   : UInt64 := 96
end Lot

/-! ### Epoch end. Seeds: tag, pool, epoch u64 -/
abbrev epochEndTag : UInt32 := 0x646e656c        -- "lend"
abbrev epochEndMagic : UInt64 := 0x3130444e454c5550 -- "PULEND01"
abbrev epochEndSize : UInt64 := 32
namespace End
  abbrev epoch   : UInt64 := 8
  abbrev shares  : UInt64 := 16
  abbrev payment : UInt64 := 24
end End

/-! ### Fields of other programs' accounts that Layout.lean does not name -/
abbrev mintSupply : UInt64 := 36
namespace Tok
  abbrev owner          : UInt64 := 32
  abbrev delegate       : UInt64 := 72  -- u32, 0 for none
  abbrev state          : UInt64 := 108 -- 1 initialised, 2 frozen
  abbrev closeAuthority : UInt64 := 129 -- u32, 0 for none
end Tok

/-! ### The price account and the mint reference of the FEED. `priceMagic` and `Price` of Layout.lean
    hold the fields the graduation reads. -/
namespace Price
  abbrev publishTime : UInt64 := 93
  abbrev postedSlot  : UInt64 := 125
  abbrev digest      : UInt64 := 264 -- 24 bytes
end Price

abbrev referenceMagic : UInt64 := 0x32304645524d5550 -- "PUMREF02"
abbrev referenceSize : UInt64 := 224
namespace Ref
  abbrev hasHistory : UInt64 := 9
  abbrev unit       : UInt64 := 10
  abbrev armed      : UInt64 := 13
  abbrev mint       : UInt64 := 16
  abbrev price      : UInt64 := 48
  abbrev time       : UInt64 := 64
  abbrev postedSlot : UInt64 := 72
  abbrev digest     : UInt64 := 112 -- 24 bytes
  abbrev armedAt    : UInt64 := 136
  abbrev candPostedSlot : UInt64 := 204
end Ref

/-! ### Fields of Core's records that the graduation does not read -/
namespace Mkt
  abbrev maxStaleness  : UInt64 := 264
  abbrev oiLong        : UInt64 := 320
  abbrev oiShort       : UInt64 := 328
  abbrev rawLong       : UInt64 := 336
  abbrev rawShort      : UInt64 := 344
  abbrev totalPosPnl   : UInt64 := 376
  abbrev rewardAccrued : UInt64 := 400
end Mkt
/-- First bytes of an account that Core closed; lamports sent in the same transaction keep its size. -/
abbrev closedMagic : UInt32 := 0x44454144 -- "DAED"
/-- `marketStatus` of a market whose account no longer is one. -/
abbrev marketGone : UInt64 := 3
/-- `marketStatus` of data that Core owns and that is no market in any state. It is never read as gone. -/
abbrev marketMalformed : UInt64 := 4

abbrev portfolioMagic : UInt32 := 0x4f4c4650 -- "PFLO"
namespace Pfl
  abbrev dex      : UInt64 := 8
  abbrev lockedMm : UInt64 := 112
  abbrev im       : UInt64 := 128
  abbrev legs     : UInt64 := 136
end Pfl
/-- Places of a portfolio and their size. -/
abbrev legCount : UInt64 := 8
abbrev legSize : UInt64 := 96
namespace Leg
  abbrev active   : UInt64 := 0
  abbrev side     : UInt64 := 1 -- 0 flat, 1 long, 2 short
  abbrev marketId : UInt64 := 8
  abbrev market   : UInt64 := 16
  abbrev raw      : UInt64 := 48
  abbrev profit   : UInt64 := 64
end Leg

/-! ### Error codes that Layout.lean does not name -/
abbrev errPool : UInt64 := 1404
abbrev errNotActive : UInt64 := 1406
abbrev errNotResolved : UInt64 := 1407
abbrev errNotSwept : UInt64 := 1412
abbrev errWindDown : UInt64 := 1413
abbrev errCohortOpen : UInt64 := 1415
abbrev errNotCurrent : UInt64 := 1417
abbrev errMark : UInt64 := 1418
abbrev errDepositStale : UInt64 := 1419
abbrev errRequest : UInt64 := 1420
abbrev errZeroAmount : UInt64 := 1421
abbrev errTokenAccount : UInt64 := 1422
abbrev errNonceUsed : UInt64 := 1423
abbrev errDelegated : UInt64 := 1424
abbrev errNotPending : UInt64 := 1425
abbrev errNotCollectible : UInt64 := 1426
abbrev errNotOwner : UInt64 := 1427
abbrev errDestination : UInt64 := 1428
abbrev errMinOut : UInt64 := 1430
abbrev errShares : UInt64 := 1431
abbrev errNoRound : UInt64 := 1432
abbrev errTooEarly : UInt64 := 1434
abbrev errRoundExists : UInt64 := 1435
abbrev errLotAddress : UInt64 := 1436
abbrev errOwnerOnly : UInt64 := 1437
abbrev errArmed : UInt64 := 1438
abbrev errLot : UInt64 := 1439
abbrev errLotUsed : UInt64 := 1440
abbrev errNothingLocked : UInt64 := 1441
abbrev errCohortPending : UInt64 := 1442
abbrev errIlliquid : UInt64 := 1443
abbrev errOrphan : UInt64 := 1444
abbrev errFeeAccounts : UInt64 := 1445
abbrev errZeroPayment : UInt64 := 1446
abbrev errAccounting : UInt64 := 1447
abbrev errEpochEnd : UInt64 := 1449
abbrev errOrphanOpen : UInt64 := 1453
abbrev errTreasury : UInt64 := 1455
abbrev errNothingDue : UInt64 := 1456
abbrev errMintInPlace : UInt64 := 1459
/-! The conditions of AssertPortfolio, bits 0 to 3 and 4 to 7, and its two accounts. -/
abbrev errSide : UInt64 := 1460
abbrev errCloseable : UInt64 := 1461
abbrev errProfitAbove : UInt64 := 1462
abbrev errCapitalBelow : UInt64 := 1463
abbrev errMarketId : UInt64 := 1465
abbrev errProfit : UInt64 := 1466
abbrev errCapital : UInt64 := 1467
abbrev errBacking : UInt64 := 1468
abbrev errEffective : UInt64 := 1469
abbrev errPortfolio : UInt64 := 1472
abbrev errClock : UInt64 := 1470
abbrev errSettleStale : UInt64 := 1471
/-- The pool's portfolio holds a position of another market than the pool's. -/
abbrev errOtherMarket : UInt64 := 1464

end PerpUpG0004.Wrapper
