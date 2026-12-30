/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Policy of the next release: one source, compiled into Wrapper and Verifier. The matcher's settings
  are those of its own policy and are not repeated here. `ReleaseV1.policy` is the hash that
  commitment.mjs takes over the names and values of the matcher's constants and of all constants here
  before the formulas.
-/
import LeanSVM
import PerpUpG0004.Matcher.Policy

open LeanSVM LeanSVM.Math

namespace PerpUpG0004.Policy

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
/-- The age of a publication that a market on a Pyth price records and adds at: Pyth's push accounts leave up to about two
minutes between two publications. -/
abbrev PYTH_MAX_AGE_SECONDS : UInt64 := 120
abbrev EVIDENCE_MAX_FUTURE_SECONDS : UInt64 := 30
abbrev EVIDENCE_MAX_AGE_SLOTS : UInt64 := 286

/-! ### The price account of the price program. A pool source is taken only with these sampling parameters, a Pyth
    source only with the age limit and the confidence limit above: anybody may open a price account with others. -/
/-- `restSlots` 16, `restSeconds` 4, `gapSlots` 150, `capBps` 50. -/
abbrev PRICE_TIMING : UInt64 := 14074393080889360
/-- `nMin` 4, `nInit` 90, `confFloorBps` 5, `confCapBps` 500. -/
abbrev PRICE_COUNTS : UInt64 := 140737509836062724

/-! ### Market size and ceiling -/
/-- The size the opener chose stands for the depth `D` of the capacity rule: the curve's target, this many times.
    At that `marketCeiling` is about the matcher's ceiling at the graduation's cash. A reservation holds the market to
    a share of it, so Core refuses an addition before the matcher's ceiling does. -/
abbrev OPENER_DEPTH_PER_TARGET : UInt64 := 10
abbrev DEPTH_RISK_NUM : UInt64 := 15
abbrev DEPTH_RISK_DEN : UInt64 := 100
abbrev OI_NUM : UInt64 := 4
abbrev OI_DEN : UInt64 := 45
abbrev OI_NOTIONAL_MAX : UInt64 := 100000000000000
abbrev OI_QUANTITY_MAX : UInt64 := 10000000000000
/-- A reservation takes this share of the ceiling of its price, rounded up, so that the price can move both ways
    before the graduation. -/
abbrev RESERVATION_NUM : UInt64 := 3
abbrev RESERVATION_DEN : UInt64 := 4
/-- A reserved market serves as long as its ceiling is at most the current one and at least this share of it,
    rounded up. -/
abbrev RESERVATION_MIN_NUM : UInt64 := 1
abbrev RESERVATION_MIN_DEN : UInt64 := 2

/-! ### Market -/
/-! The margins of the leverage that the curve's offer names. -/
abbrev MARKET_IM_BPS_2X : UInt64 := 5000
abbrev MARKET_MM_BPS_2X : UInt64 := 2500
abbrev MARKET_IM_BPS_3X : UInt64 := 3334
abbrev MARKET_MM_BPS_3X : UInt64 := 1667
abbrev MARKET_LIQ_FEE_BPS : UInt64 := 50
/-- A market takes the trading fee of its curve, which lies in this range. The upper end is the most Core takes. -/
abbrev MARKET_TRADE_FEE_MIN_BPS : UInt64 := 10
abbrev MARKET_TRADE_FEE_MAX_BPS : UInt64 := 1000
abbrev MARKET_MAX_MOVE_BPS : UInt64 := 75
abbrev MARKET_MAX_STALENESS_SLOTS : UInt64 := 9000
abbrev MARKET_MIN_MM : UInt64 := 1000000
abbrev MARKET_FUNDING_CFG : UInt64 := 0
abbrev MARKET_MAX_FRONT_BPS : UInt64 := 0

/-! ### Adapter -/
abbrev ADAPTER_MAX_FEED_AGE_SECONDS : UInt64 := 60
abbrev ADAPTER_MAX_CONF_BPS : UInt64 := 500
abbrev ADAPTER_EWMA_ALPHA_BPS : UInt64 := 0
abbrev ADAPTER_EWMA_MAX_DEV_BPS : UInt64 := 0

/-! ### Liquidity providers. The block joins the constants above in this order. -/
/-- Raised with every change of an LP rule that is a formula: buffer, fee income, carry, reserve,
    redemption, exit fee. -/
abbrev LP_FORMULAS : UInt64 := 6
/-- What stays in the pool for its open position, as a part of the position's value at the mark. -/
abbrev LP_RESERVE_POSITION_BPS : UInt64 := 33300
/-- While anything is open, a redemption also leaves this much of the larger open side, and this much of the market's
    ceiling per side, both at the mark, whichever is larger. -/
abbrev LP_RESERVE_OPEN_BPS : UInt64 := 40000
abbrev LP_RESERVE_CEILING_BPS : UInt64 := 25000
/-- And never less than this: `MARKET_MIN_MM`, the least margin of a position whatever its rate, and the highest trading fee
    on the largest value whose multiple `LP_RESERVE_OPEN_BPS` stays below. So the pool can take a closing trader's position. -/
abbrev LP_RESERVE_LEAST : UInt64 := 1025642
/-- What a priced redemption leaves in the pool for those who stay, of its payment. -/
abbrev LP_EXIT_FEE_BPS : UInt64 := 20
abbrev LP_FEE_SHARE_BPS : UInt64 := 8000
abbrev LP_CANCEL_MIN_SLOTS : UInt64 := 286
abbrev LP_RETURN_SLOTS : UInt64 := 3429
/-! The treasury owner as four little-endian words. Here stands the test key of the drafts;
    generate.mjs writes the key of a release. -/
abbrev LP_TREASURY_OWNER_0 : UInt64 := 16600310568997868
abbrev LP_TREASURY_OWNER_1 : UInt64 := 14349561744466697045
abbrev LP_TREASURY_OWNER_2 : UInt64 := 14156861788270789377
abbrev LP_TREASURY_OWNER_3 : UInt64 := 12884971490261069732
/-- Without a price round for this long, the owner may cancel a request that has a qualifying round. -/
abbrev LP_OUTAGE_SLOTS : UInt64 := 3429
/-- A request is priced while it is younger than this. From then on it can only be returned. -/
abbrev LP_PRICE_WINDOW_SLOTS : UInt64 := 1500

example : EVIDENCE_MAX_AGE_SECONDS = Matcher.Policy.MARK_MAX_AGE_SECONDS := rfl
example : PYTH_MAX_AGE_SECONDS = Matcher.Policy.PYTH_MARK_MAX_AGE_SECONDS := rfl

/-! ### Formulas. The depth `D` comes from the size the opener chose, the two quantities the matcher is set up with
    from it, the graduation's price and the pool's cash. -/

/-- The initial margin of a market of leverage 2 or 3; the caller refuses every other number. -/
@[inline] def marketImBps (leverage : UInt64) : UInt64 := Math.select64 (leverage == 3) MARKET_IM_BPS_3X MARKET_IM_BPS_2X
@[inline] def marketMmBps (leverage : UInt64) : UInt64 := Math.select64 (leverage == 3) MARKET_MM_BPS_3X MARKET_MM_BPS_2X

/-- `D` for a curve of `target`: the one place where the opener's choice becomes the market's size. -/
@[noinline] def openerDepth (target : UInt64) : SolanaM UInt64 := do
  SolanaM.require (target <= 0xffffffffffffffff / OPENER_DEPTH_PER_TARGET) Err.arithmeticOverflow
  return target * OPENER_DEPTH_PER_TARGET

/-- 0 iff the price program's record at `e` has the layout the consumers read and the compiled parameters. The
    consumer checks owner, length and mint. -/
@[noinline] def recordDiff (e : Ptr) : SolanaM UInt64 := do
  let form := ((← loadU64 e 0) ^^^ 0xcdf47e9d6323f122) ||| ((← loadU16 e 288).toUInt64 ^^^ 3)
    ||| ((← loadU8 e 40).toUInt64 ^^^ 1) ||| ((← loadU32 e 89).toUInt64 ^^^ 0xfffffffa)
  let timing ← loadU64 e 109
  let counts ← loadU64 e 117
  if (← loadU8 e 8) < 2 then return form ||| (timing ^^^ PRICE_TIMING) ||| (counts ^^^ PRICE_COUNTS)
  else return form ||| (timing ^^^ PYTH_MAX_AGE_SECONDS) ||| (counts ^^^ MAX_CONF_BPS)

/-- The oldest publication that the Adapter of a market records, by the kind of its price record. -/
@[noinline] def adapterMaxAge (kind : UInt8) : SolanaM UInt64 := do
  return if kind < 2 then ADAPTER_MAX_FEED_AGE_SECONDS else PYTH_MAX_AGE_SECONDS

/-- The ceiling of a market for a price and a depth `D`. The caller refuses zero. -/
@[noinline] def marketCeiling (price depth : UInt64) : SolanaM UInt64 := do
  let depthRisk ← mulDiv64 depth DEPTH_RISK_NUM DEPTH_RISK_DEN
  let notional := min OI_NOTIONAL_MAX (← mulDiv64 depthRisk OI_NUM OI_DEN)
  return min OI_QUANTITY_MAX (← mulDiv64 notional POS_SCALE price)

end PerpUpG0004.Policy
