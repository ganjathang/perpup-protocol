/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Calls into Curve, Core, Adapter, Matcher and Token during a graduation (INTERFACE.md section
  10.2, steps 3 to 6). Data layouts are those of the pinned accounting programs; every economic
  value comes from Policy.
-/
import PerpUpG0003.Policy
import PerpUpG0003.Wrapper.Create

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Wrapper

@[inline] def entry (entryPtr info : UInt64) (a : AccountView) (writable signer : UInt8) : SolanaM Unit := do
  writeMeta entryPtr a writable signer
  writeAccountInfo info a

/-- Curve.HandoverV1 (7.8), signed by the pool. -/
@[noinline] def callHandover (ctx arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 1320
  entry (buf + 40) (buf + 280) (← acc arr 24) 1 0
  entry (buf + 56) (buf + 336) (← acc arr 20) 0 0
  entry (buf + 72) (buf + 392) (← acc arr 27) 0 0
  entry (buf + 88) (buf + 448) (← acc arr 1) 0 1
  entry (buf + 104) (buf + 504) (← acc arr 25) 1 0
  entry (buf + 120) (buf + 560) (← acc arr 26) 1 0
  entry (buf + 136) (buf + 616) (← acc arr 9) 1 0
  entry (buf + 152) (buf + 672) (← acc arr 8) 1 0
  entry (buf + 168) (buf + 728) (← acc arr 19) 1 0
  entry (buf + 184) (buf + 784) (← acc arr 7) 0 0
  entry (buf + 200) (buf + 840) (← acc arr 3) 0 0
  entry (buf + 216) (buf + 896) (← acc arr 28) 0 0
  entry (buf + 232) (buf + 952) (← acc arr 11) 0 0
  entry (buf + 248) (buf + 1008) (← acc arr 18) 0 0
  entry (buf + 264) (buf + 1064) (← acc arr 10) 0 0
  let data ← loadU64 ctx Ctx.data
  storeU8 buf 1120 30
  storeU64 buf 1121 (← loadU64 data 1)
  storeU8 buf 1129 (← loadU8 data Bump.pool)
  writeInstruction buf (← keyAt arr 23) (buf + 40) 15 (buf + 1120) 10
  let seeds ← poolSigner (buf + 1136) ctx
  let rc ← sysInvokeSignedC buf (buf + 280) 15 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core CreateMarket. -/
@[noinline] def callCreateMarket (ctx arr : Ptr) (price maxOi : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 464
  let d := buf + 328
  entry (buf + 40) (buf + 104) (← acc arr 10) 1 0
  entry (buf + 56) (buf + 160) (← acc arr 12) 1 0
  entry (buf + 72) (buf + 216) (← acc arr 7) 0 0
  entry (buf + 88) (buf + 272) (← acc arr 13) 0 0
  storeU8 d 0 2
  storeU64 d 1 price
  storeU64 d 9 Policy.MARKET_IM_BPS
  storeU64 d 17 Policy.MARKET_MM_BPS
  storeU64 d 25 Policy.MARKET_LIQ_FEE_BPS
  storeU64 d 33 Policy.MARKET_TRADE_FEE_BPS
  storeU64 d 41 Policy.MARKET_MAX_MOVE_BPS
  storeU64 d 49 maxOi
  storeU64 d 57 0
  storeU64 d 65 Policy.MARKET_MAX_STALENESS_SLOTS
  storeU64 d 73 Policy.MARKET_MIN_MM
  pubkeyCopy (d + 81) (ctx + Ctx.reward)
  storeU64 d 113 Policy.MARKET_FUNDING_CFG
  writeInstruction buf (← keyAt arr 4) (buf + 40) 4 d 121
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc

/-- Adapter Init, signed by the adapter state's address. -/
@[noinline] def callInitAdapter (ctx arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 648
  let d := buf + 400
  let data ← loadU64 ctx Ctx.data
  entry (buf + 40) (buf + 120) (← acc arr 14) 1 1
  entry (buf + 56) (buf + 176) (← acc arr 0) 0 0
  entry (buf + 72) (buf + 232) (← acc arr 4) 0 0
  entry (buf + 88) (buf + 288) (← acc arr 12) 0 0
  entry (buf + 104) (buf + 344) (← acc arr 18) 0 0
  storeU8 d 0 0
  storeU8 d 1 (← loadU8 data Bump.oracle)
  storeU8 d 2 1
  storeU8 d 3 0
  storeU64 d 4 Policy.ADAPTER_MAX_FEED_AGE_SECONDS
  storeU64 d 12 Policy.ADAPTER_MAX_CONF_BPS
  storeU64 d 20 Policy.ADAPTER_FUNDING_BPS_PER_STEP
  pubkeyCopy (d + 28) ((← loadU64 ctx Ctx.curve) + Crv.mint)
  writeInstruction buf (← keyAt arr 5) (buf + 40) 5 d 60
  let seeds ← ownedSigner (buf + 464) ctx adapterTag Bump.adapter
  let rc ← sysInvokeSignedC buf (buf + 120) 5 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core InitPortfolio with the pool as owner. -/
@[noinline] def callInitPortfolio (ctx arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 448
  entry (buf + 40) (buf + 88) (← acc arr 10) 0 0
  entry (buf + 56) (buf + 144) (← acc arr 15) 1 0
  entry (buf + 72) (buf + 200) (← acc arr 1) 0 1
  storeU8 buf 256 5
  writeInstruction buf (← keyAt arr 4) (buf + 40) 3 (buf + 256) 1
  let seeds ← poolSigner (buf + 264) ctx
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core SetPortfolioMatcher. -/
@[noinline] def callBindMatcher (ctx arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 448
  entry (buf + 40) (buf + 88) (← acc arr 15) 1 0
  entry (buf + 56) (buf + 144) (← acc arr 1) 0 1
  entry (buf + 72) (buf + 200) (← acc arr 16) 0 0
  storeU8 buf 256 22
  writeInstruction buf (← keyAt arr 4) (buf + 40) 3 (buf + 256) 1
  let seeds ← poolSigner (buf + 264) ctx
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core DepositCollateral (6) into the portfolio or DepositBuffer (24) into the market. -/
@[noinline] def callDeposit (ctx : Ptr) (target source : AccountView) (op : UInt8) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 744
  let arr ← loadU64 ctx Ctx.list
  entry (buf + 40) (buf + 152) (← acc arr 10) 1 0
  entry (buf + 56) (buf + 208) target 1 0
  entry (buf + 72) (buf + 264) (← acc arr 1) 0 1
  entry (buf + 88) (buf + 320) source 1 0
  entry (buf + 104) (buf + 376) (← acc arr 7) 0 0
  entry (buf + 120) (buf + 432) (← acc arr 11) 1 0
  entry (buf + 136) (buf + 488) (← acc arr 3) 0 0
  storeU8 buf 544 op
  storeU64 buf 545 amount
  writeInstruction buf (← keyAt arr 4) (buf + 40) 7 (buf + 544) 9
  let seeds ← poolSigner (buf + 560) ctx
  let rc ← sysInvokeSignedC buf (buf + 152) 7 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def matcherPolicy (d : Ptr) : SolanaM Unit := do
  storeU8 d 0 0
  storeU8 d 1 0
  storeU8 d 2 1
  storeU8 d 3 0
  storeU64 d 4 Policy.MATCHER_BASE_SPREAD_BPS
  storeU64 d 12 Policy.MATCHER_REDUCE_SPREAD_BPS
  storeU64 d 20 Policy.MATCHER_MAX_SKEW_BPS
  storeU64 d 28 Policy.MATCHER_IMPACT_BPS
  storeU64 d 36 Policy.MATCHER_CONF_MULT_BPS
  storeU64 d 44 Policy.MATCHER_MAX_UTIL_BPS
  storeU16 d 52 Policy.MATCHER_CROSS_BETA_BPS
  storeU16 d 54 Policy.MATCHER_TOXIC_FLOW_MAX_BPS
  storeU16 d 56 Policy.MATCHER_BASIS_SURCHARGE_BPS
  storeU16 d 58 Policy.MATCHER_QUAD_IMPACT_BPS
  storeU16 d 60 Policy.MATCHER_VOL_MULT_BPS
  storeU16 d 62 Policy.MATCHER_EWMA_DECAY_SLOTS
  storeU8 d 64 1
  storeU8 d 65 1
  storeU8 d 66 Policy.MATCHER_CORR_GROUP
  storeU8 d 67 0
  storeU32 d 68 0
  storeU64 d 96 Policy.MATCHER_MAX_FEED_AGE_SECONDS
  storeU64 d 104 Policy.MATCHER_MAX_CONF_BPS
  storeU64 d 144 Policy.MATCHER_COOLDOWN_SLOTS

/-- Matcher InitOracleAmm of version 0, signed by the context's address. -/
@[noinline] def callInitMatcher (ctx arr : Ptr) (inventory fill : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 816
  let d := buf + 472
  entry (buf + 40) (buf + 136) (← acc arr 16) 1 1
  entry (buf + 56) (buf + 192) (← acc arr 15) 0 0
  entry (buf + 72) (buf + 248) (← acc arr 4) 0 0
  entry (buf + 88) (buf + 304) (← acc arr 18) 0 0
  entry (buf + 104) (buf + 360) (← acc arr 12) 0 0
  entry (buf + 120) (buf + 416) (← acc arr 14) 0 0
  matcherPolicy d
  storeU64 d 72 (← loadU64 (← dataAt arr 12) Mkt.marketId)
  storeU64 d 80 inventory
  storeU64 d 88 fill
  pubkeyCopy (d + 112) ((← loadU64 ctx Ctx.curve) + Crv.mint)
  writeInstruction buf (← keyAt arr 6) (buf + 40) 6 d 152
  matcherSeeds (buf + 632) ctx
  let seeds ← signerFor (buf + 632) 3
  let rc ← sysInvokeSignedC buf (buf + 136) 6 seeds 1
  SolanaM.require (rc == 0) rc

/-- Token CloseAccount of the empty reserve receiver; its lamports go to the payer. -/
@[noinline] def closeReceiver (ctx arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 448
  entry (buf + 40) (buf + 88) (← acc arr 8) 1 0
  entry (buf + 56) (buf + 144) (← acc arr 0) 1 0
  entry (buf + 72) (buf + 200) (← acc arr 1) 0 1
  storeU8 buf 256 9
  writeInstruction buf (← keyAt arr 3) (buf + 40) 3 (buf + 256) 1
  let seeds ← poolSigner (buf + 264) ctx
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

end PerpUpG0003.Wrapper
