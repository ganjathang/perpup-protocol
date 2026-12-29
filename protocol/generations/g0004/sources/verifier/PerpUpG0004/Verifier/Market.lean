/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The reserved market after its first price and the pool's portfolio. Every byte of both accounts is
  covered, apart from what strangers may add: the rent receiver, and the insurance and buffer pots.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Verifier.Support

open LeanSVM

namespace PerpUpG0004.Verifier

/-- The terms of the policy. The ceiling is bounded by `checkCeiling`, the trading fee compared by `checkTradingFee`. -/
@[noinline] def checkMarketTerms (m data : Ptr) : SolanaM Unit := do
  let leverage := (← loadU8 data Dat.leverage).toUInt64
  SolanaM.require (leverage == 2 || leverage == 3) errMarketParameters
  SolanaM.require ((← loadU8 m Mkt.status) == 0) errMarketStatus
  SolanaM.require ((← loadU8 m Mkt.reserved) == 0) errMarketReserved
  SolanaM.require ((← loadU16 m Mkt.maxFrontBps) == 0) errMarketParameters
  requireWord m Mkt.maxStaleness Policy.MARKET_MAX_STALENESS_SLOTS errMarketParameters
  requireWord m Mkt.imBps (Policy.marketImBps leverage) errMarketParameters
  requireWord m Mkt.mmBps (Policy.marketMmBps leverage) errMarketParameters
  requireWord m Mkt.liqFeeBps Policy.MARKET_LIQ_FEE_BPS errMarketParameters
  requireWord m Mkt.maxMoveBps Policy.MARKET_MAX_MOVE_BPS errMarketParameters
  requireWord m Mkt.minMm Policy.MARKET_MIN_MM errMarketParameters
  requireWord m Mkt.fundingCfg Policy.MARKET_FUNDING_CFG errMarketParameters

/-- The market has the trading fee of the curve's terms, which the data hold, and it lies in the policy's range. -/
@[noinline] def checkTradingFee (m data : UInt64) : SolanaM Unit := do
  let fee := (← loadU16 data Dat.tradingFeeBps).toUInt64
  SolanaM.require (fee >= Policy.MARKET_TRADE_FEE_MIN_BPS && fee <= Policy.MARKET_TRADE_FEE_MAX_BPS) errMarketParameters
  requireWord m Mkt.tradeFeeBps fee errMarketParameters

/-- At most the current ceiling and at least the policy's share of it. -/
@[noinline] def checkCeiling (m ceiling : UInt64) : SolanaM Unit := do
  let reserved ← loadU64 m Mkt.maxOi
  SolanaM.require (reserved <= ceiling) errCeiling
  SolanaM.require (reserved >= (ceiling * Policy.RESERVATION_MIN_NUM + (Policy.RESERVATION_MIN_DEN - 1)) / Policy.RESERVATION_MIN_DEN) errCeiling

/-- Priced once, now, at the evidence's price, with the indices of a first price and nothing else.
    `buffer` is what the graduation deposited; a stranger's deposit comes on top. -/
@[noinline] def checkFirstPrice (m price slot buffer : UInt64) : SolanaM Unit := do
  requireWord m Mkt.markPrice price errMarketPrice
  requireWord m Mkt.lastOracleSlot slot errMarketSlot
  requireWord m Mkt.kLong (BIASED_ZERO + price * INDEX_PER_PRICE) errAccumulators
  requireWord m Mkt.kShort (BIASED_ZERO - price * INDEX_PER_PRICE) errAccumulators
  requireWord m Mkt.premiumEwma BIASED_ZERO errAccumulators
  requireWord m Mkt.fundingOwed BIASED_ZERO errAccumulators
  requireZero (m + Mkt.exposure) 6 errExposure
  requireZero (m + Mkt.claims) 2 errExposure
  requireZero (m + Mkt.history) 6 errHistory
  SolanaM.require ((← loadU64 m Mkt.buffer) >= buffer) errMarketBuffer

/-- The pool's portfolio: `reserve` of free capital and nothing else. -/
@[noinline] def checkPortfolio (arr r reserve : UInt64) : SolanaM Unit := do
  requireForm (← acc arr 6) (r + Rel.core) portfolioSize portfolioMagic errPortfolioForm
  let p ← dataAt arr 6
  SolanaM.require ((← loadU32 p Pfl.reserved) == 0) errPortfolioHeader
  requireSame (p + Pfl.dex) (← keyAt arr 3) errPortfolioDex
  requireSame (p + Pfl.owner) (← keyAt arr 2) errPortfolioOwner
  requireSame (p + Pfl.matcher) (← keyAt arr 7) errPortfolioMatcher
  requireWord p Pfl.capital reserve errPortfolioCapital
  requireZero (p + Pfl.totals) 3 errPortfolioLocked
  requireZero (p + Pfl.legs) 96 errPortfolioLegs

end PerpUpG0004.Verifier
