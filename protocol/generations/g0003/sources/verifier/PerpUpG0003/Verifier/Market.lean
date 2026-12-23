/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A market and a pool portfolio as Core creates them for a graduation (INTERFACE.md section 9.1).
  Every byte of both accounts is covered.
-/
import PerpUpG0003.Policy
import PerpUpG0003.Verifier.Support

open LeanSVM

namespace PerpUpG0003.Verifier

/-- `m` market, `e` price account, `maxOi` the ceiling of the policy. -/
@[noinline] def checkMarketTerms (m r e clock maxOi : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU8 m Mkt.status) == marketActive) errMarketStatus
  requireSame (m + Mkt.dex) (r + Rel.preState) errMarketDex
  requireWord m Mkt.lastOracleSlot (← loadU64 clock 0) errMarketSlot
  requireWord m Mkt.markPrice (← loadU64 e Price.price) errMarketPrice
  SolanaM.require ((← loadU16 m Mkt.maxFrontBps) == 0) errMarketParameters
  requireWord m Mkt.exitWindow 0 errMarketParameters
  requireWord m Mkt.maxStaleness Policy.MARKET_MAX_STALENESS_SLOTS errMarketParameters
  requireWord m Mkt.imBps Policy.MARKET_IM_BPS errMarketParameters
  requireWord m Mkt.mmBps Policy.MARKET_MM_BPS errMarketParameters
  requireWord m Mkt.liqFeeBps Policy.MARKET_LIQ_FEE_BPS errMarketParameters
  requireWord m Mkt.tradeFeeBps Policy.MARKET_TRADE_FEE_BPS errMarketParameters
  requireWord m Mkt.maxMoveBps Policy.MARKET_MAX_MOVE_BPS errMarketParameters
  requireWord m Mkt.minMm Policy.MARKET_MIN_MM errMarketParameters
  requireWord m Mkt.fundingCfg Policy.MARKET_FUNDING_CFG errMarketParameters
  requireWord m Mkt.maxOi maxOi errCeiling

@[noinline] def checkMarketFresh (m buffer : UInt64) : SolanaM Unit := do
  let open_ ← orLoop (m + Mkt.exposure) 0 8 (← loadU64 m Mkt.activeLegs)
  SolanaM.require ((open_ ||| (← loadU64 m Mkt.rewardAccrued) ||| (← loadU64 m Mkt.insFronted)) == 0) errExposure
  requireWord m Mkt.adlLong ADL_ONE errAccumulators
  requireWord m Mkt.adlShort ADL_ONE errAccumulators
  requireWord m Mkt.kLong BIASED_ZERO errAccumulators
  requireWord m Mkt.kShort BIASED_ZERO errAccumulators
  requireWord m Mkt.premiumEwma BIASED_ZERO errAccumulators
  requireZero (m + Mkt.counters) 3 errHistory
  requireWord m Mkt.windDownSlot 0 errMarketLifecycle
  requireWord m Mkt.resolvedNum 0 errMarketLifecycle
  requireWord m Mkt.resolvedDen 0 errMarketLifecycle
  SolanaM.require ((← loadU8 m Mkt.reservedA) == 0) errMarketReserved
  requireWord m Mkt.reservedB 0 errMarketReserved
  requireWord m Mkt.buffer buffer errMarketBuffer
  requireZero (m + Mkt.bufferAuth) 4 errBufferAuthority
  requireZero (m + Mkt.insuranceAuth) 4 errInsuranceAuthority

/-- The pool's portfolio: `reserve` of free capital and nothing else. -/
@[noinline] def checkPortfolio (arr r reserve : UInt64) : SolanaM Unit := do
  requireForm (← acc arr 6) (r + Rel.core) portfolioSize portfolioMagic errPortfolioForm
  let p ← dataAt arr 6
  requireSame (p + Pfl.dex) (r + Rel.preState) errPortfolioDex
  requireSame (p + Pfl.owner) (← keyAt arr 2) errPortfolioOwner
  requireWord p Pfl.capital reserve errPortfolioCapital
  requireWord p Pfl.lockedMm 0 errPortfolioLocked
  requireWord p Pfl.totalMm 0 errPortfolioLocked
  requireWord p Pfl.totalIm 0 errPortfolioLocked
  SolanaM.require ((← loadU8 p Pfl.legCount) == 0) errPortfolioLegs
  requireZero (p + Pfl.legs) 104 errPortfolioLegs
  requireSame (p + Pfl.matcher) (← keyAt arr 7) errPortfolioMatcher
  SolanaM.require ((← loadU8 p Pfl.padA) == 0 && (← loadU16 p Pfl.padB) == 0) errPortfolioHeader
  requireWord p Pfl.id 0 errPortfolioHeader

end PerpUpG0003.Verifier
