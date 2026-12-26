/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The offsets, sizes and markers that the Wrapper and the Verifier use for Core's and the Adapter's
  records are upstream's own.
-/
import Percolator.Records
import Percolator.Oracle.Records
import PerpUpG0004.Wrapper.LpLayout
import PerpUpG0004.Verifier.Layout

set_option autoImplicit false

namespace PerpUpG0004.LayoutProof

open Percolator

theorem wrapper_market :
    [Wrapper.marketSize, Wrapper.Mkt.status, Wrapper.Mkt.marketId, Wrapper.Mkt.dex, Wrapper.Mkt.rewardRecipient, Wrapper.Mkt.maxOi,
      Wrapper.Mkt.markPrice, Wrapper.Mkt.lastOracleSlot, Wrapper.Mkt.buffer] =
    [Rec.Market.size, Rec.Market.statusOff, Rec.Market.marketIdOff, Rec.Market.dexOff, Rec.Market.rewardRecipientOff, Rec.Market.maxOiOff,
      Rec.Market.markPriceOff, Rec.Market.lastOracleSlotOff, Rec.Market.bufferOff] := by decide

theorem wrapper_portfolio :
    [Wrapper.Pfl.owner, Wrapper.Pfl.matcher, Wrapper.Pfl.capital] =
    [Rec.Portfolio.ownerOff, Rec.Portfolio.matcherCtxOff, Rec.Portfolio.capitalOff] := by decide

/-- What the instructions about the pool's shares and `AssertPortfolio` read beyond that. -/
theorem wrapper_read :
    [Wrapper.Mkt.maxStaleness, Wrapper.Mkt.oiLong, Wrapper.Mkt.oiShort, Wrapper.Mkt.rawLong, Wrapper.Mkt.rawShort,
      Wrapper.Mkt.totalPosPnl, Wrapper.Mkt.rewardAccrued, Wrapper.Pfl.dex, Wrapper.Pfl.lockedMm, Wrapper.Pfl.im, Wrapper.Pfl.legs,
      Wrapper.portfolioSize, Wrapper.legSize, Wrapper.Leg.active, Wrapper.Leg.side, Wrapper.Leg.marketId, Wrapper.Leg.market,
      Wrapper.Leg.raw, Wrapper.Leg.profit] =
    [Rec.Market.maxStalenessOff, Rec.Market.oiLongOff, Rec.Market.oiShortOff, Rec.Market.rawBasisLongOff,
      Rec.Market.rawBasisShortOff, Rec.Market.totalPosPnlOff, Rec.Market.rewardAccruedOff,
      Rec.Portfolio.dexOff, Rec.Portfolio.totalLockedMmOff,
      Rec.Portfolio.totalImOff, Rec.Portfolio.size, Rec.Portfolio.accountSize, Rec.Leg.size, Rec.Leg.activeOff, Rec.Leg.sideOff,
      Rec.Leg.marketIdOff, Rec.Leg.marketOff, Rec.Leg.rawBasisOff, Rec.Leg.posPnlOff] := by decide

theorem wrapper_marks : [Wrapper.marketMagic, Wrapper.portfolioMagic] = [Rec.Market.marker, Rec.Portfolio.marker] := by decide

theorem verifier_market :
    [Verifier.marketSize, Verifier.Mkt.status, Verifier.Mkt.reserved, Verifier.Mkt.maxFrontBps, Verifier.Mkt.marketId, Verifier.Mkt.dex,
      Verifier.Mkt.oracleAuth, Verifier.Mkt.rewardRecipient, Verifier.Mkt.insuranceAuth, Verifier.Mkt.bufferAuth, Verifier.Mkt.imBps,
      Verifier.Mkt.mmBps, Verifier.Mkt.liqFeeBps, Verifier.Mkt.tradeFeeBps, Verifier.Mkt.maxMoveBps, Verifier.Mkt.maxOi, Verifier.Mkt.minMm,
      Verifier.Mkt.maxStaleness, Verifier.Mkt.fundingCfg, Verifier.Mkt.markPrice, Verifier.Mkt.lastOracleSlot, Verifier.Mkt.premiumEwma,
      Verifier.Mkt.kLong, Verifier.Mkt.kShort, Verifier.Mkt.exposure, Verifier.Mkt.insurance, Verifier.Mkt.claims, Verifier.Mkt.buffer,
      Verifier.Mkt.history, Verifier.Mkt.fundingOwed] =
    [Rec.Market.size, Rec.Market.statusOff, Rec.Market.reservedOff, Rec.Market.maxFrontBpsOff, Rec.Market.marketIdOff, Rec.Market.dexOff,
      Rec.Market.oracleAuthOff, Rec.Market.rewardRecipientOff, Rec.Market.insuranceAuthOff, Rec.Market.bufferAuthOff, Rec.Market.imBpsOff,
      Rec.Market.mmBpsOff, Rec.Market.liqFeeBpsOff, Rec.Market.tradeFeeBpsOff, Rec.Market.maxMoveBpsOff, Rec.Market.maxOiOff, Rec.Market.minMmOff,
      Rec.Market.maxStalenessOff, Rec.Market.fundingCfgOff, Rec.Market.markPriceOff, Rec.Market.lastOracleSlotOff, Rec.Market.premiumEwmaOff,
      Rec.Market.kLongOff, Rec.Market.kShortOff, Rec.Market.oiLongOff, Rec.Market.insuranceOff, Rec.Market.totalPosPnlOff, Rec.Market.bufferOff,
      Rec.Market.rewardAccruedOff, Rec.Market.fundingOwedOff] := by decide

theorem verifier_portfolio :
    [Verifier.Pfl.reserved, Verifier.Pfl.dex, Verifier.Pfl.owner, Verifier.Pfl.matcher, Verifier.Pfl.capital, Verifier.Pfl.totals,
      Verifier.Pfl.legs, Verifier.portfolioSize] =
    [Rec.Portfolio.reservedOff, Rec.Portfolio.dexOff, Rec.Portfolio.ownerOff, Rec.Portfolio.matcherCtxOff, Rec.Portfolio.capitalOff,
      Rec.Portfolio.totalLockedMmOff, Rec.Portfolio.size, Rec.Portfolio.accountSize] := by decide

theorem verifier_adapter :
    [Verifier.adapterSize, Verifier.Adp.oracleBump, Verifier.Adp.feedType, Verifier.Adp.quoteType, Verifier.Adp.flags, Verifier.Adp.core,
      Verifier.Adp.market, Verifier.Adp.feed, Verifier.Adp.maxFeedAge, Verifier.Adp.maxConf, Verifier.Adp.feedOwner, Verifier.Adp.feedId,
      Verifier.Adp.quoteFeed, Verifier.Adp.ewmaAlpha, Verifier.Adp.average, Verifier.Adp.ewmaMaxDev, Verifier.Adp.movedAt, Verifier.Adp.baseSeen,
      Verifier.Adp.baseLive, Verifier.Adp.baseId, Verifier.Adp.basePrice, Verifier.Adp.baseConf, Verifier.Adp.baseTime, Verifier.Adp.baseLooked,
      Verifier.Adp.quote, Verifier.Adp.dex, Verifier.Adp.marketId] =
    [Oracle.Rec.Adapter.size, Oracle.Rec.Adapter.pdaBumpOff, Oracle.Rec.Adapter.feedTypeOff, Oracle.Rec.Adapter.quoteFeedTypeOff, Oracle.Rec.Adapter.flagsOff, Oracle.Rec.Adapter.percProgOff,
      Oracle.Rec.Adapter.marketOff, Oracle.Rec.Adapter.feedAccountOff, Oracle.Rec.Adapter.maxFeedAgeOff, Oracle.Rec.Adapter.maxConfBpsOff, Oracle.Rec.Adapter.feedOwnerOff,
      Oracle.Rec.Adapter.feedIdOff, Oracle.Rec.Adapter.quoteFeedOff, Oracle.Rec.Adapter.ewmaAlphaBpsOff, Oracle.Rec.Adapter.averageOff, Oracle.Rec.Adapter.ewmaMaxDevBpsOff,
      Oracle.Rec.Adapter.movedAtOff, Oracle.Rec.Adapter.baseSeenOff, Oracle.Rec.Adapter.baseLiveOff, Oracle.Rec.Adapter.baseIdOff, Oracle.Rec.Adapter.basePriceOff,
      Oracle.Rec.Adapter.baseConfOff, Oracle.Rec.Adapter.baseTimeOff, Oracle.Rec.Adapter.baseLookedAtOff, Oracle.Rec.Adapter.quoteSeenOff, Oracle.Rec.Adapter.dexOff,
      Oracle.Rec.Adapter.marketIdOff] := by decide

end PerpUpG0004.LayoutProof
