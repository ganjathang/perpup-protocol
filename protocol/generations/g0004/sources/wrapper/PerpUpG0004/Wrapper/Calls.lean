/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Calls into Curve, Adapter, Core, matcher and Token during a graduation. Data layouts are those of
  the pinned programs; every economic value comes from the policy.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Wrapper.Create

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

@[inline] def entry (entryPtr info : UInt64) (a : AccountView) (writable signer : UInt8) : SolanaM Unit := do
  writeMeta entryPtr a writable signer
  writeAccountInfo info a

/-- Curve.HandoverV1, signed by the pool. -/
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

/-- Adapter Init for a record of the price program, read as a Pyth price account, with a pinned feed id and no average of its own,
    signed by the adapter state's address. -/
@[noinline] def callInitAdapter (ctx arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 800
  let d := buf + 400
  entry (buf + 40) (buf + 120) (← acc arr 14) 1 1
  entry (buf + 56) (buf + 176) (← acc arr 13) 0 0
  entry (buf + 72) (buf + 232) (← acc arr 4) 0 0
  entry (buf + 88) (buf + 288) (← acc arr 12) 0 0
  entry (buf + 104) (buf + 344) (← acc arr 18) 0 0
  storeU8 d 0 0
  storeU8 d 1 0
  storeU8 d 2 1
  storeU8 d 3 0
  storeU64 d 4 (← Policy.adapterMaxAge (← loadU8 (← dataAt arr 18) 8))
  storeU64 d 12 Policy.ADAPTER_MAX_CONF_BPS
  pubkeyCopy (d + 20) ((← loadU64 ctx Ctx.curve) + Crv.mint)
  storeU64 d 52 0
  storeU64 d 60 0
  storeU64 d 68 0
  storeU64 d 76 0
  storeU8 d 84 0
  storeU64 d 85 Policy.ADAPTER_EWMA_ALPHA_BPS
  storeU64 d 93 Policy.ADAPTER_EWMA_MAX_DEV_BPS
  writeInstruction buf (← keyAt arr 5) (buf + 40) 5 d 101
  let s := buf + 512
  numberedSeeds s ctx adapterTag Bump.adapter
  let seeds ← signerFor s 3
  let rc ← sysInvokeSignedC buf (buf + 120) 5 seeds 1
  SolanaM.require (rc == 0) rc

/-- Adapter Record of the base price account. -/
@[noinline] def callRecord (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 256
  entry (buf + 40) (buf + 72) (← acc arr 14) 1 0
  entry (buf + 56) (buf + 128) (← acc arr 18) 0 0
  storeU8 buf 192 2
  storeU8 buf 193 1
  writeInstruction buf (← keyAt arr 5) (buf + 40) 2 (buf + 192) 2
  let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
  SolanaM.require (rc == 0) rc

/-- Adapter Crank: it moves the market's mark to the recorded price under its own signature. -/
@[noinline] def callCrank (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 512
  entry (buf + 40) (buf + 104) (← acc arr 14) 0 0
  entry (buf + 56) (buf + 160) (← acc arr 12) 1 0
  entry (buf + 72) (buf + 216) (← acc arr 13) 0 0
  entry (buf + 88) (buf + 272) (← acc arr 4) 0 0
  storeU8 buf 336 1
  writeInstruction buf (← keyAt arr 5) (buf + 40) 4 (buf + 336) 1
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc

/-- Core DepositCollateral (6) into the portfolio or DepositBuffer (24) into the market. -/
@[noinline] def callDeposit (ctx : Ptr) (target source : AccountView) (op : UInt8) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 744
  let arr ← loadU64 ctx Ctx.list
  entry (buf + 40) (buf + 152) (← acc arr 10) 0 0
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

/-- Core InitPortfolio with the pool as owner; the portfolio's address signs as well. -/
@[noinline] def callInitPortfolio (ctx arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 744
  entry (buf + 40) (buf + 88) (← acc arr 10) 0 0
  entry (buf + 56) (buf + 144) (← acc arr 15) 1 1
  entry (buf + 72) (buf + 200) (← acc arr 1) 0 1
  storeU8 buf 256 5
  writeInstruction buf (← keyAt arr 4) (buf + 40) 3 (buf + 256) 1
  let pool ← poolSigner (buf + 264) ctx
  let portfolio ← ownedSigner (buf + 448) ctx portfolioTag Bump.portfolio
  let signers := buf + 640
  storeU64 signers 0 (← loadU64 pool 0)
  storeU64 signers 8 (← loadU64 pool 8)
  storeU64 signers 16 (← loadU64 portfolio 0)
  storeU64 signers 24 (← loadU64 portfolio 8)
  let rc ← sysInvokeSignedC buf (buf + 88) 3 signers 2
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

/-- Matcher Init, signed by the context's address. The three quantities are those the graduation
    computed; `values` holds depth risk @16, base capacity @24 and ceiling @32. -/
@[noinline] def callInitMatcher (ctx arr values : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 672
  let d := buf + 200
  entry (buf + 40) (buf + 72) (← acc arr 16) 1 1
  storeU64 d 0 0
  pubkeyCopy (d + 8) (← keyAt arr 15)
  storeU64 d 40 (← loadU64 (← dataAt arr 12) Mkt.marketId)
  storeU64 d 48 (← loadU64 values 16)
  storeU64 d 56 Matcher.Policy.HALF_SPREAD_BPS
  storeU64 d 64 Matcher.Policy.SKEW_BPS
  storeU64 d 72 Matcher.Policy.ABOVE_CAPACITY_SLOPE_BPS
  storeU64 d 80 (← loadU64 values 32)
  storeU64 d 88 (← loadU64 values 24)
  pubkeyCopy (d + 96) (← keyAt arr 14)
  writeInstruction buf (← keyAt arr 6) (buf + 40) 1 d 128
  matcherSeeds (buf + 352) ctx
  let seeds ← signerFor (buf + 352) 3
  let rc ← sysInvokeSignedC buf (buf + 72) 1 seeds 1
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

end PerpUpG0004.Wrapper
