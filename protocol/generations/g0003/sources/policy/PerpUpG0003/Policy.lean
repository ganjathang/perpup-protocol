/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Policy of release R1 (INTERFACE.md section 12): one source, compiled into Wrapper and Verifier.
  `ReleaseV1.policy` is the hash that commitment.mjs takes over the names and values of all
  constants before the formulas. Slot counts that stand for a time come from sources/slots.mjs.
-/
import LeanSVM

open LeanSVM LeanSVM.Math

namespace PerpUpG0003.Policy

/-- Raised with every change of a formula below: the commitment covers values, not code. -/
abbrev FORMULAS : UInt64 := 1

/-! ### Scales -/
abbrev BPS : UInt64 := 10000
abbrev POS_SCALE : UInt64 := 1000000

/-! ### Evidence -/
abbrev PRICE_MIN : UInt64 := 10000000
abbrev PRICE_MAX : UInt64 := 999999999
abbrev MAX_CONF_BPS : UInt64 := 500
abbrev EVIDENCE_MAX_AGE_SECONDS : UInt64 := 60
abbrev EVIDENCE_MAX_FUTURE_SECONDS : UInt64 := 30
abbrev EVIDENCE_MAX_AGE_SLOTS : UInt64 := 286

/-! ### Capacity -/
abbrev DEPTH_RISK_NUM : UInt64 := 15
abbrev DEPTH_RISK_DEN : UInt64 := 100
abbrev INVENTORY_DEN : UInt64 := 15
abbrev FILL_DEN : UInt64 := 90
abbrev OI_NUM : UInt64 := 4
abbrev OI_DEN : UInt64 := 45
abbrev OI_NOTIONAL_MAX : UInt64 := 100000000000000
abbrev OI_QUANTITY_MAX : UInt64 := 10000000000000

/-! ### Market -/
abbrev MARKET_IM_BPS : UInt64 := 3334
abbrev MARKET_MM_BPS : UInt64 := 1667
abbrev MARKET_LIQ_FEE_BPS : UInt64 := 50
abbrev MARKET_TRADE_FEE_BPS : UInt64 := 10
abbrev MARKET_MAX_MOVE_BPS : UInt64 := 75
abbrev MARKET_MAX_STALENESS_SLOTS : UInt64 := 9000
abbrev MARKET_MIN_MM : UInt64 := 10000
abbrev MARKET_FUNDING_CFG : UInt64 := 0

/-! ### Adapter -/
abbrev ADAPTER_MAX_FEED_AGE_SECONDS : UInt64 := 60
abbrev ADAPTER_MAX_CONF_BPS : UInt64 := 500
abbrev ADAPTER_FUNDING_BPS_PER_STEP : UInt64 := 0

/-! ### Matcher -/
abbrev MATCHER_BASE_SPREAD_BPS : UInt64 := 15
abbrev MATCHER_REDUCE_SPREAD_BPS : UInt64 := 3
abbrev MATCHER_MAX_SKEW_BPS : UInt64 := 18
abbrev MATCHER_IMPACT_BPS : UInt64 := 10
abbrev MATCHER_CONF_MULT_BPS : UInt64 := 20000
abbrev MATCHER_MAX_UTIL_BPS : UInt64 := 15000
abbrev MATCHER_CROSS_BETA_BPS : UInt16 := 0
abbrev MATCHER_TOXIC_FLOW_MAX_BPS : UInt16 := 50
abbrev MATCHER_BASIS_SURCHARGE_BPS : UInt16 := 0
abbrev MATCHER_QUAD_IMPACT_BPS : UInt16 := 0
abbrev MATCHER_VOL_MULT_BPS : UInt16 := 10000
abbrev MATCHER_EWMA_DECAY_SLOTS : UInt16 := 286
abbrev MATCHER_CORR_GROUP : UInt8 := 0
abbrev MATCHER_MAX_FEED_AGE_SECONDS : UInt64 := 60
abbrev MATCHER_MAX_CONF_BPS : UInt64 := 500
abbrev MATCHER_COOLDOWN_SLOTS : UInt64 := 5080

/-! ### Liquidity providers (12.4). The block joins the constants above in this order. -/
/-- Raised with every change of an LP rule that is a formula: returned buffer, fee income, carry, lot
    rounding, redemption quotient. -/
abbrev LP_FORMULAS : UInt64 := 1
abbrev LP_RESERVE_MULT : UInt64 := 5
abbrev LP_FEE_SHARE_BPS : UInt64 := 8000
abbrev LP_CANCEL_MIN_SLOTS : UInt64 := 286
abbrev LP_RETURN_SLOTS : UInt64 := 3429
/-- An armed movement limit counts for this long (8.4). -/
abbrev ARMED_SECONDS : UInt64 := 1200
abbrev LP_DEPOSIT_PENDING_BPS : UInt64 := 500
abbrev LP_REFRESH_MIN_BPS : UInt64 := 1000
/-! The treasury owner as four little-endian words. Here stands the test key of the drafts;
    generate.mjs writes the key of a release. -/
abbrev LP_TREASURY_OWNER_0 : UInt64 := 16600310568997868
abbrev LP_TREASURY_OWNER_1 : UInt64 := 14349561744466697045
abbrev LP_TREASURY_OWNER_2 : UInt64 := 14156861788270789377
abbrev LP_TREASURY_OWNER_3 : UInt64 := 12884971490261069732
/-- Without a price round for this long, the owner may cancel a request that has a qualifying round. -/
abbrev LP_OUTAGE_SLOTS : UInt64 := 3429
/-- From this age a request can only be returned. -/
abbrev LP_EXPIRY_SLOTS : UInt64 := 411429
/-- In an open market a locked cohort is settled only on a market updated within this many slots. -/
abbrev LP_SETTLE_MAX_AGE_SLOTS : UInt64 := 286

/-! ### Qualification (9.3, 12.1) -/
/-- A recommendation shows opening trades of the largest fill divided by this, at least one unit.
    No program reads it; it is here so that the release commits to it. -/
abbrev QUALIFICATION_FILL_DIVISOR : UInt64 := 10

/-! ### Formulas (12.2). `capacity` writes these words. -/
namespace Cap
  abbrev riskBase  : UInt64 := 0
  abbrev inventory : UInt64 := 8
  abbrev fill      : UInt64 := 16
  abbrev maxOi     : UInt64 := 24
  abbrev block     : UInt64 := 32
end Cap

/-- Capacity of a pool with `equity` at `depth` and a positive `price`. A fill limit or a ceiling
    of zero is written as such: the caller refuses it. -/
@[noinline] def capacity (equity depth price out : UInt64) : SolanaM Unit := do
  let depthRisk ← mulDiv64 depth DEPTH_RISK_NUM DEPTH_RISK_DEN
  let riskBase := min equity depthRisk
  let notional := min OI_NOTIONAL_MAX (← mulDiv64 depthRisk OI_NUM OI_DEN)
  storeU64 out Cap.riskBase riskBase
  storeU64 out Cap.inventory (← mulDiv64 (riskBase / INVENTORY_DEN) POS_SCALE price)
  storeU64 out Cap.fill (← mulDiv64 (riskBase / FILL_DEN) POS_SCALE price)
  storeU64 out Cap.maxOi (min OI_QUANTITY_MAX (← mulDiv64 notional POS_SCALE price))

end PerpUpG0003.Policy
