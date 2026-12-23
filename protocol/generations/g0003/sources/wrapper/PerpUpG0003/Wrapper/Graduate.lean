/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 6, GraduateV1 (INTERFACE.md section 10.2).
-/
import PerpUpG0003.Wrapper.Calls

open LeanSVM

namespace PerpUpG0003.Wrapper

/-- Payer, writable accounts and the identities compiled here. The Curve checks its own escrows and
    the config, and the Verifier the mint reference. -/
@[noinline] def checkFixed (arr : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner (← acc arr 0)) Err.missingRequiredSignature
  requireWritable (← acc arr 0)
  SolanaM.require (← systemKey (← keyAt arr 2)) errPosition
  SolanaM.require (← keyIs (← keyAt arr 3) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 4) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 5) ADAPTER_PROGRAM_0 ADAPTER_PROGRAM_1 ADAPTER_PROGRAM_2 ADAPTER_PROGRAM_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 6) MATCHER_PROGRAM_0 MATCHER_PROGRAM_1 MATCHER_PROGRAM_2 MATCHER_PROGRAM_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 7) QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 10) DEX_0 DEX_1 DEX_2 DEX_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 11) VAULT_0 VAULT_1 VAULT_2 VAULT_3) errPosition
  SolanaM.require (← keyIs (← keyAt arr 23) CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3) errPosition

/-- The curve record, whose share mint is account 9. The Curve checks its address in the handover. -/
@[noinline] def curveRecord (arr : Ptr) : SolanaM Ptr := do
  let curve ← acc arr 24
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) (← keyAt arr 23)) errCurve
  SolanaM.require ((← AccountView.dataLen curve) == curveSize) errCurve
  let c := AccountView.dataPtr curve
  SolanaM.require ((← loadU64 c 0) == curveMagic) errCurve
  requireKey (← acc arr 9) (c + Crv.shareMint) errCurve
  return c

/-- The release is the one the curve is bound to and names this program. That config and release
    belong to the Register is checked by the Curve in the handover, before anything is moved. -/
@[noinline] def checkRelease (arr c program : Ptr) : SolanaM Unit := do
  let release ← acc arr 27
  SolanaM.require ((← AccountView.dataLen release) == releaseSize) errRelease
  requireKey release (c + Crv.release) errRelease
  SolanaM.require (← pubkeyEq (AccountView.dataPtr release + releaseWrapper) program) errRelease

/-- Price and capacity after the handover. The Verifier judges the evidence; here it only has to be
    an account of the FEED that yields a capacity. `out` holds price @0, depth @8 and the words of
    `Policy.capacity` from @16 on. -/
@[noinline] def readEvidence (arr c out : Ptr) : SolanaM Unit := do
  let evidence ← acc arr 18
  SolanaM.require (← keyIs (AccountView.ownerPtr evidence) FEED_PROGRAM_0 FEED_PROGRAM_1 FEED_PROGRAM_2 FEED_PROGRAM_3) errEvidence
  SolanaM.require ((← AccountView.dataLen evidence) == priceSize) errEvidence
  let e := AccountView.dataPtr evidence
  let price ← loadU64 e Price.price
  SolanaM.require (price > 0) errEvidence
  let depthA ← loadU64 e Price.depthA
  let depth := depthA + (← loadU64 e Price.depthB)
  SolanaM.require (depth >= depthA) errOverflow
  storeU64 out 0 price
  storeU64 out 8 depth
  Policy.capacity (← loadU64 c Crv.reserve) depth price (out + 16)
  SolanaM.require ((← loadU64 (out + 16) Policy.Cap.fill) != 0) errEvidence
  SolanaM.require ((← loadU64 (out + 16) Policy.Cap.maxOi) != 0) errEvidence

/-- Both receivers were created in this instruction, so they hold exactly what the Curve paid. -/
@[noinline] def checkReceived (arr c : Ptr) : SolanaM Unit := do
  SolanaM.require ((← balance (← acc arr 8)) == (← loadU64 c Crv.reserve)) errReceived
  SolanaM.require ((← balance (← acc arr 19)) == (← loadU64 c Crv.bufferPaid)) errReceived

@[noinline] def checkDeposited (ctx arr : Ptr) : SolanaM Unit := do
  let c ← loadU64 ctx Ctx.curve
  let m ← dataAt arr 12
  let p ← dataAt arr 15
  SolanaM.require ((← balance (← acc arr 8)) == 0) errCoreResult
  SolanaM.require ((← balance (← acc arr 19)) == 0) errCoreResult
  SolanaM.require ((← loadU64 p Pfl.capital) == (← loadU64 c Crv.reserve)) errCoreResult
  SolanaM.require (← pubkeyEq (p + Pfl.owner) (← keyAt arr 1)) errCoreResult
  SolanaM.require (← pubkeyEq (p + Pfl.matcher) (← keyAt arr 16)) errCoreResult
  SolanaM.require ((← loadU64 m Mkt.buffer) == (← loadU64 c Crv.bufferPaid)) errCoreResult
  SolanaM.require (← pubkeyEq (m + Mkt.rewardRecipient) (ctx + Ctx.reward)) errCoreResult

@[noinline] def poolKeys (arr p : Ptr) : SolanaM Unit := do
  pubkeyCopy (p + Pool.curve) (← keyAt arr 24)
  pubkeyCopy (p + Pool.shareMint) (← keyAt arr 9)
  pubkeyCopy (p + Pool.market) (← keyAt arr 12)
  pubkeyCopy (p + Pool.portfolio) (← keyAt arr 15)
  pubkeyCopy (p + Pool.matcherCtx) (← keyAt arr 16)
  pubkeyCopy (p + Pool.adapter) (← keyAt arr 14)
  pubkeyCopy (p + Pool.feed) (← keyAt arr 18)
  pubkeyCopy (p + Pool.mintRef) (← keyAt arr 29)
  pubkeyCopy (p + Pool.feeEscrow) (← keyAt arr 19)
  pubkeyCopy (p + Pool.releaseEscrow) (← keyAt arr 17)
  pubkeyCopy (p + Pool.depositEscrow) (← keyAt arr 21)
  pubkeyCopy (p + Pool.shareEscrow) (← keyAt arr 22)
  pubkeyCopy (p + Pool.release) (← keyAt arr 27)

/-- PoolV1. The account was created in this instruction: every field not written is zero. -/
@[noinline] def writePool (ctx arr values : Ptr) : SolanaM Unit := do
  let p ← dataAt arr 1
  let c ← loadU64 ctx Ctx.curve
  let data ← loadU64 ctx Ctx.data
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  storeU64 p 0 poolMagic
  storeU8 p Pool.bump (← loadU8 data Bump.pool)
  storeU8 p Pool.rewardBump (← loadU8 data Bump.reward)
  storeU8 p Pool.unit (← loadU8 (← dataAt arr 18) Price.unit)
  storeU16 p Pool.epoch (← loadU16 c Crv.epoch)
  pubkeyCopy (p + Pool.mint) (c + Crv.mint)
  poolKeys arr p
  storeU64 p Pool.marketId (← loadU64 (← dataAt arr 12) Mkt.marketId)
  storeU64 p Pool.migrationPrice (← loadU64 values 0)
  storeU64 p Pool.migrationDepth (← loadU64 values 8)
  storeU64 p Pool.bufferSeed (← loadU64 c Crv.bufferPaid)
  storeU64 p Pool.lastRiskBase (← loadU64 (values + 16) Policy.Cap.riskBase)
  storeU64 p Pool.graduatedSlot (← loadU64 clock 0)

@[noinline] def openMarket (ctx arr values : Ptr) : SolanaM Unit := do
  let c ← loadU64 ctx Ctx.curve
  let cap := values + 16
  callCreateMarket ctx arr (← loadU64 values 0) (← loadU64 cap Policy.Cap.maxOi)
  callDeposit ctx (← acc arr 12) (← acc arr 19) 24 (← loadU64 c Crv.bufferPaid)
  callInitAdapter ctx arr
  callInitPortfolio ctx arr
  callDeposit ctx (← acc arr 15) (← acc arr 8) 6 (← loadU64 c Crv.reserve)
  callInitMatcher ctx arr (← loadU64 cap Policy.Cap.inventory) (← loadU64 cap Policy.Cap.fill)
  callBindMatcher ctx arr

@[noinline] def graduate (arr data program : Ptr) : SolanaM Unit := do
  let ctx ← stackAlloc Ctx.block
  let values ← stackAlloc 48
  storeU64 ctx Ctx.list arr
  storeU64 ctx Ctx.data data
  storeU64 ctx Ctx.program program
  checkFixed arr
  let c ← curveRecord arr
  storeU64 ctx Ctx.curve c
  checkRelease arr c program
  checkAddresses ctx
  checkFundings arr data
  createAccounts ctx
  callHandover ctx arr
  checkReceived arr c
  readEvidence arr c values
  openMarket ctx arr values
  checkDeposited ctx arr
  closeReceiver ctx arr
  writePool ctx arr values

end PerpUpG0003.Wrapper
