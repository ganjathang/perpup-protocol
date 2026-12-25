-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Percolator.Core.Impl.CreateMarket
import Percolator.Records

/-!
Every read of and call into the pinned Core. All names are upstream's own definitions; a field, constant or operation
that upstream removes or renames stops the build here.
-/
set_option autoImplicit false

namespace PerpUpG0004.Core

export Percolator (POS_SCALE ADL_ONE ADL_MIN K_SCALE BPS_DEN K_ZERO MAX_PRICE MAX_OI MAX_MKT_NOTIONAL MAX_RAW
  MAX_STALENESS MAX_LEGS SLOTS_PER_8H PREM_ZERO PREM_FULL MAX_FUND_8H_BPS MAGIC_DEX MAGIC_MARKET MAGIC_PORTFOLIO
  MAGIC_CLOSED TAG_DEX_VAULT STATUS_ACTIVE STATUS_WINDDOWN STATUS_RESOLVED STATUS_TOMBSTONED SIDE_FLAT SIDE_LONG
  SIDE_SHORT)

namespace PErr
export Percolator.PErr (invalidMagic invalidStatus unauthorized invalidParams oracleClamp oracleNotStale oracleStale
  insufficientMargin insufficientFunds aliasedAccounts marketMismatch ownerMismatch mintMismatch vaultMismatch
  oiLimitExceeded positionHealthy nonzeroOi nonzeroState invalidTokenProg invalidSide stalePortfolioLeg
  invalidInstruction legNotFound oracleSameSlot dexMismatch execPriceClamp)
end PErr

namespace IxOp
export Percolator.IxOp (initDex createMarket updateOracle initPortfolio depositCollateral withdrawCollateral
  depositInsurance withdrawInsurance refreshLeg trade liquidate clearDeadLeg startWindDown takeover resolveMarket
  claimResolved closeAccount closeMarket claimReward setPortfolioMatcher tradeWithMatcher depositBuffer
  withdrawBuffer)
end IxOp

namespace Dex
export Percolator.Rec.Dex (size marker vaultBumpOff decimalsOff allowFreezeOff reservedOff quoteMintOff vaultPdaOff
  nextMarketIdOff)
end Dex

namespace Market
export Percolator.Rec.Market (size marker statusOff reservedOff maxFrontBpsOff marketIdOff dexOff oracleAuthOff
  rewardRecipientOff insuranceAuthOff bufferAuthOff rentToOff imBpsOff mmBpsOff liqFeeBpsOff tradeFeeBpsOff
  maxMoveBpsOff maxOiOff minMmOff maxStalenessOff fundingCfgOff markPriceOff lastOracleSlotOff premiumEwmaOff
  kLongOff kShortOff oiLongOff oiShortOff rawBasisLongOff rawBasisShortOff activeLegsOff realizedPoolOff insuranceOff
  totalPosPnlOff insFrontedOff bufferOff rewardAccruedOff resolvedNumOff resolvedDenOff remLongOff remShortOff
  premiumSlotOff fundingOwedOff)
end Market

namespace Portfolio
export Percolator.Rec.Portfolio (size accountSize placeOff marker reservedOff dexOff ownerOff matcherCtxOff capitalOff
  totalLockedMmOff totalMmOff totalImOff)
end Portfolio

namespace Leg
export Percolator.Rec.Leg (size activeOff sideOff reservedOff reserved2Off marketIdOff marketOff rawBasisOff entryKOff
  posPnlOff cachedMmOff cachedImOff lockedMmOff)
end Leg

/-! ## Calls: the instruction data -/

open LeanSVM LeanSVM.Verify

abbrev Terms := Percolator.Core.Impl.CreateMarket.Terms

/-- The seeds of a dex vault. -/
def vaultSeeds (dex : Pubkey) : List UInt8 := u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes dex

namespace Data

def initDex (allowFreeze : UInt8) : List UInt8 := [Percolator.IxOp.initDex, allowFreeze]

def createMarket (t : Terms) : List UInt8 :=
  Percolator.IxOp.createMarket :: ([t.imBps, t.mmBps, t.liqFeeBps, t.tradeFeeBps, t.maxMoveBps, t.maxOi,
    t.maxStaleness, t.minMm, t.fundingCfg, t.maxFrontBps].flatMap u64ToLeBytes ++
    [t.rewardRecipient, t.insuranceAuth, t.bufferAuth, t.rentTo].flatMap pubkeyToBytes)

/-- An operation whose data is one amount: the price of Op 4, or what Ops 6 to 9, 21, 24 and 25 move. -/
def amount (op : UInt8) (value : UInt64) : List UInt8 := op :: u64ToLeBytes value

/-- An operation without arguments. -/
def bare (op : UInt8) : List UInt8 := [op]

/-- What Op 11 asks of one passed market. -/
structure Order where
  (buyerOnlyReduces sellerOnlyReduces : Bool) (qty price : UInt64)

def Order.bytes (o : Order) : List UInt8 :=
  [o.buyerOnlyReduces.toUInt8, o.sellerOnlyReduces.toUInt8] ++ u64ToLeBytes o.qty ++ u64ToLeBytes o.price

/-- One order for each passed market. -/
def trade (orders : List Order) : List UInt8 := Percolator.IxOp.trade :: orders.flatMap Order.bytes

/-- One quantity for each passed market; all but one are 0. -/
def takeover (quantities : List UInt64) : List UInt8 :=
  Percolator.IxOp.takeover :: quantities.flatMap u64ToLeBytes

def claimResolved (place : UInt8) : List UInt8 := [Percolator.IxOp.claimResolved, place]

end Data
end PerpUpG0004.Core
