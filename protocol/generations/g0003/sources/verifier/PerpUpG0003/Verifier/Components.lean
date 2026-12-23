/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Matcher context and the Adapter state as their programs initialise them for a graduation
  (INTERFACE.md section 9.1). Every byte of both accounts is covered.
-/
import PerpUpG0003.Policy
import PerpUpG0003.Verifier.Support

open LeanSVM

namespace PerpUpG0003.Verifier

/-- Paused, market count, cross beta, toxic flow and basis surcharge as one word. -/
abbrev matcherFlags : UInt64 :=
  (0x100 : UInt64) ||| (Policy.MATCHER_CROSS_BETA_BPS.toUInt64 <<< 16) ||| (Policy.MATCHER_TOXIC_FLOW_MAX_BPS.toUInt64 <<< 32)
    ||| (Policy.MATCHER_BASIS_SURCHARGE_BPS.toUInt64 <<< 48)
/-- Quadratic impact, volatility multiplier, decay and two zero bytes. -/
abbrev matcherCurve : UInt64 :=
  Policy.MATCHER_QUAD_IMPACT_BPS.toUInt64 ||| (Policy.MATCHER_VOL_MULT_BPS.toUInt64 <<< 16) ||| (Policy.MATCHER_EWMA_DECAY_SLOTS.toUInt64 <<< 32)
/-- Pyth format, pinned feed id, correlation group, and the market's trading fee and margin. -/
abbrev matcherSlotHeader : UInt64 :=
  (0x101 : UInt64) ||| (Policy.MATCHER_CORR_GROUP.toUInt64 <<< 16) ||| (Policy.MARKET_TRADE_FEE_BPS <<< 32) ||| (Policy.MARKET_IM_BPS <<< 48)

/-- Identities, bindings and parameters. -/
@[noinline] def checkMatcherTerms (arr r data : UInt64) : SolanaM Unit := do
  requireForm (← acc arr 7) (r + Rel.matcher) matcherSize matcherMagic errMatcherForm
  let c ← dataAt arr 7
  requireSame (c + Mtx.portfolio) (← keyAt arr 6) errMatcherBinding
  requireSame (c + Mtx.dex) (r + Rel.preState) errMatcherBinding
  requireSame (c + Mtx.core) (r + Rel.core) errMatcherBinding
  requireSame (c + Mtx.feed) (← keyAt arr 1) errMatcherBinding
  requireSame (c + Mtx.feedOwner) (r + Rel.feedProgram) errMatcherBinding
  requireWord c Mtx.markets (← loadU64 (← dataAt arr 5) Mkt.marketId) errMatcherBinding
  requireSame (c + Mtx.feedId) (data + Dat.mint) errMatcherFeedId
  requireWord c Mtx.baseSpread Policy.MATCHER_BASE_SPREAD_BPS errMatcherParameters
  requireWord c Mtx.reduceSpread Policy.MATCHER_REDUCE_SPREAD_BPS errMatcherParameters
  requireWord c Mtx.maxSkew Policy.MATCHER_MAX_SKEW_BPS errMatcherParameters
  requireWord c Mtx.flags matcherFlags errMatcherParameters
  requireWord c Mtx.impact Policy.MATCHER_IMPACT_BPS errMatcherParameters
  requireWord c Mtx.confMult Policy.MATCHER_CONF_MULT_BPS errMatcherParameters
  requireWord c Mtx.maxUtil Policy.MATCHER_MAX_UTIL_BPS errMatcherParameters
  requireWord c Mtx.curve matcherCurve errMatcherParameters
  requireWord c Mtx.cooldown Policy.MATCHER_COOLDOWN_SLOTS errMatcherParameters
  requireWord c Mtx.slotHeader matcherSlotHeader errMatcherParameters
  requireWord c Mtx.maxFeedAge Policy.MATCHER_MAX_FEED_AGE_SECONDS errMatcherParameters
  requireWord c Mtx.maxConf Policy.MATCHER_MAX_CONF_BPS errMatcherParameters
  requireWord c Mtx.minMm Policy.MARKET_MIN_MM errMatcherParameters

/-- `cap` holds the words of `Policy.capacity`. -/
@[noinline] def checkMatcherState (c e cap reserve slot : UInt64) : SolanaM Unit := do
  requireWord c Mtx.maxInventory (← loadU64 cap Policy.Cap.inventory) errMatcherCapacity
  requireWord c Mtx.maxFill (← loadU64 cap Policy.Cap.fill) errMatcherCapacity
  SolanaM.require ((← loadU32 c Mtx.status) == 0) errMatcherState
  requireZero (c + Mtx.seq) 9 errMatcherState
  requireZero (c + (Mtx.markets + 8)) 7 errMatcherState
  requireWord c Mtx.startSlot slot errMatcherState
  requireZero (c + Mtx.exitRequest) 6 errMatcherState
  requireWord c Mtx.rewardSlot slot errMatcherState
  requireWord c Mtx.minEquity reserve errMatcherState
  requireWord c Mtx.lastPrice (← loadU64 e Price.price) errMatcherState
  requireWord c Mtx.quoteSlot 0 errMatcherState
  requireWord c Mtx.averages (FLOW_ZERO <<< 32) errMatcherState
  requireZero (c + Mtx.inventory) 2 errMatcherState
  requireZero (c + Mtx.otherSlots) 161 errMatcherState

/-- `oracleBump` is the canonical bump of the market's oracle authority. -/
@[noinline] def checkAdapter (arr r data oracleBump : UInt64) : SolanaM Unit := do
  requireForm (← acc arr 8) (r + Rel.adapter) adapterSize adapterMagic errAdapterForm
  let a ← dataAt arr 8
  SolanaM.require ((← byteAt a Adp.oracleBump) == oracleBump) errOracleBump
  requireSame (a + Adp.core) (r + Rel.core) errAdapterBinding
  requireSame (a + Adp.market) (← keyAt arr 5) errAdapterBinding
  requireSame (a + Adp.feed) (← keyAt arr 1) errAdapterBinding
  requireSame (a + Adp.feedOwner) (r + Rel.feedProgram) errAdapterBinding
  requireSame (a + Adp.feedId) (data + Dat.mint) errAdapterBinding
  SolanaM.require ((← loadU8 a Adp.feedType) == FEED_TYPE_PYTH) errAdapterParameters
  SolanaM.require ((← loadU8 a Adp.quoteType) == 0) errAdapterParameters
  SolanaM.require ((← loadU8 a Adp.flags) == FLAG_PINNED_FEED) errAdapterParameters
  requireWord a Adp.maxFeedAge Policy.ADAPTER_MAX_FEED_AGE_SECONDS errAdapterParameters
  requireWord a Adp.maxConf Policy.ADAPTER_MAX_CONF_BPS errAdapterParameters
  requireWord a Adp.funding Policy.ADAPTER_FUNDING_BPS_PER_STEP errAdapterParameters
  requireWord a Adp.ewmaAlpha 0 errAdapterParameters
  requireWord a Adp.ewmaMaxDev 0 errAdapterParameters
  requireZero (a + Adp.quoteFeed) 12 errAdapterState
  requireWord a Adp.ewmaPrice 0 errAdapterState

end PerpUpG0003.Verifier
