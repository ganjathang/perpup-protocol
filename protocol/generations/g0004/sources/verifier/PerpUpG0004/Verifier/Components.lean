/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The matcher context and the Adapter state as a graduation leaves them. Every byte of both accounts
  is covered. The depth risk, the base capacity and the ceiling of the matcher are derived here from
  the evidence and the pool's cash, apart from the Wrapper's own computation.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Verifier.Support

open LeanSVM LeanSVM.Math

namespace PerpUpG0004.Verifier

/-! `q` (32 bytes): depth risk @0, market ceiling @8, base capacity @16, matcher ceiling @24. -/
namespace Qty
  abbrev risk    : UInt64 := 0
  abbrev ceiling : UInt64 := 8
  abbrev base    : UInt64 := 16
  abbrev maxOi   : UInt64 := 24
  abbrev block   : UInt64 := 32
end Qty

/-- For `price`, the depth of both venues and `cash` of the pool. -/
@[noinline] def deriveQuantities (price depth cash q : UInt64) : SolanaM Unit := do
  let risk ← mulDiv64 depth Policy.DEPTH_RISK_NUM Policy.DEPTH_RISK_DEN
  let notional := min Policy.OI_NOTIONAL_MAX (← mulDiv64 risk Policy.OI_NUM Policy.OI_DEN)
  let ceiling := min Policy.OI_QUANTITY_MAX (← mulDiv64 notional Policy.POS_SCALE price)
  let funds := min cash risk
  let base := min Policy.OI_QUANTITY_MAX (← mulDiv64 funds Policy.POS_SCALE (Matcher.Policy.INVENTORY_DEN * price))
  SolanaM.require (ceiling != 0 && base != 0) errNoCapacity
  storeU64 q Qty.risk risk
  storeU64 q Qty.ceiling ceiling
  storeU64 q Qty.base base
  storeU64 q Qty.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES))

/-- Form, binding and the settings of the matcher's policy; `marketId` is the market's number. -/
@[noinline] def checkMatcherTerms (arr r marketId : UInt64) : SolanaM Unit := do
  requireForm (← acc arr 7) (r + Rel.matcher) matcherSize matcherMagic errMatcherForm
  let c ← dataAt arr 7
  SolanaM.require ((← loadU32 c Mtx.status) == 0) errMatcherState
  requireZero (c + Mtx.answer) 6 errMatcherState
  requireSame (c + Mtx.adapter) (← keyAt arr 8) errMatcherBinding
  requireZero (c + Mtx.adapter + 32) 7 errMatcherState
  requireSame (c + Mtx.portfolio) (← keyAt arr 6) errMatcherBinding
  requireWord c Mtx.marketId marketId errMatcherBinding
  requireWord c Mtx.halfSpread Matcher.Policy.HALF_SPREAD_BPS errMatcherParameters
  requireWord c Mtx.skew Matcher.Policy.SKEW_BPS errMatcherParameters
  requireWord c Mtx.slope Matcher.Policy.ABOVE_CAPACITY_SLOPE_BPS errMatcherParameters

@[noinline] def checkMatcherQuantities (c q : Ptr) : SolanaM Unit := do
  requireWord c Mtx.depth (← loadU64 q Qty.risk) errMatcherDepth
  requireWord c Mtx.baseCapacity (← loadU64 q Qty.base) errMatcherBase
  requireWord c Mtx.maxOi (← loadU64 q Qty.maxOi) errMatcherMaxOi

/-- `oracleBump` is the canonical bump of the market's price key. -/
@[noinline] def checkAdapterBinding (arr r data oracleBump marketId : UInt64) : SolanaM Unit := do
  requireForm (← acc arr 8) (r + Rel.adapter) adapterSize adapterMagic errAdapterForm
  let a ← dataAt arr 8
  SolanaM.require ((← byteAt a Adp.oracleBump) == oracleBump) errOracleBump
  requireSame (a + Adp.core) (r + Rel.core) errAdapterBinding
  requireSame (a + Adp.market) (← keyAt arr 5) errAdapterBinding
  requireSame (a + Adp.feed) (← keyAt arr 1) errAdapterBinding
  requireSame (a + Adp.feedOwner) (r + Rel.feedProgram) errAdapterBinding
  requireSame (a + Adp.feedId) (data + Dat.mint) errAdapterBinding
  requireSame (a + Adp.dex) (← keyAt arr 3) errAdapterBinding
  requireWord a Adp.marketId marketId errAdapterBinding

/-- The settings and the one round recorded: the price account's, seen in this slot. Every byte is covered. -/
@[noinline] def checkAdapterState (arr e price slot : UInt64) : SolanaM Unit := do
  let a ← dataAt arr 8
  SolanaM.require ((← loadU8 a Adp.feedType) == FEED_TYPE_PYTH) errAdapterParameters
  SolanaM.require ((← loadU8 a Adp.quoteType) == 0) errAdapterParameters
  SolanaM.require ((← loadU8 a Adp.flags) == FLAG_PINNED_FEED) errAdapterParameters
  requireWord a Adp.maxFeedAge (← Policy.adapterMaxAge (← loadU8 e 8)) errAdapterParameters
  requireWord a Adp.maxConf Policy.ADAPTER_MAX_CONF_BPS errAdapterParameters
  requireWord a Adp.ewmaAlpha Policy.ADAPTER_EWMA_ALPHA_BPS errAdapterParameters
  requireWord a Adp.ewmaMaxDev Policy.ADAPTER_EWMA_MAX_DEV_BPS errAdapterParameters
  requireZero (a + Adp.quoteFeed) 12 errAdapterState
  requireZero (a + Adp.quote) 7 errAdapterState
  requireWord a Adp.average price errAdapterState
  requireWord a Adp.movedAt slot errAdapterState
  -- the publication's identity is its publish time
  requireWord a Adp.baseSeen (← loadU64 e Price.publishTime) errAdapterState
  requireWord a Adp.baseLive 1 errAdapterState
  requireWord a Adp.baseId (← loadU64 e Price.publishTime) errAdapterState
  requireWord a Adp.basePrice price errAdapterState
  requireWord a Adp.baseConf (← loadU64 e Price.conf) errAdapterState
  requireWord a Adp.baseTime (← loadU64 e Price.publishTime) errAdapterState
  requireWord a Adp.baseLooked slot errAdapterState

end PerpUpG0004.Verifier
