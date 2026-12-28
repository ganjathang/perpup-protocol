/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 6, Graduate, the second step: in a later slot than the reservation, and in one transaction
  with Curve.FinalizeHandover. Everything that can refuse for the market or the evidence is checked
  before anything is created or moved. The capital is known when the handover has returned: the
  quantities that depend on it are derived then, and a refusal undoes the whole transaction.
-/
import PerpUpG0004.Wrapper.Calls

open LeanSVM LeanSVM.Math

namespace PerpUpG0004.Wrapper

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

/-- The release is the one the curve is bound to and names this program. -/
@[noinline] def checkRelease (arr c program : Ptr) : SolanaM Unit := do
  let release ← acc arr 27
  SolanaM.require ((← AccountView.dataLen release) == releaseSize) errRelease
  requireKey release (c + Crv.release) errRelease
  SolanaM.require (← pubkeyEq (AccountView.dataPtr release + releaseWrapper) program) errRelease

/-- The market at the reserved address: Core's, active, never priced, created before this slot, for
    this DEX, paying its reward to the pool's reward address. -/
@[noinline] def checkReservation (ctx arr clock : Ptr) : SolanaM Unit := do
  let market ← acc arr 12
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) (← keyAt arr 4)) errReservation
  SolanaM.require ((← AccountView.dataLen market) == marketSize) errReservation
  let m := AccountView.dataPtr market
  SolanaM.require ((← loadU32 m 0) == marketMagic) errReservation
  SolanaM.require ((← loadU8 m Mkt.status) == 0) errReservation
  SolanaM.require ((← loadU64 m Mkt.markPrice) == 0) errReservation
  SolanaM.require ((← loadU64 m Mkt.lastOracleSlot) < (← loadU64 clock 0)) errReservation
  SolanaM.require (← pubkeyEq (m + Mkt.dex) (← keyAt arr 10)) errReservation
  SolanaM.require (← pubkeyEq (m + Mkt.rewardRecipient) (ctx + Ctx.reward)) errReservation

/-! `values` (56 bytes): price @0, depth @8, depth risk @16, base capacity @24, matcher ceiling @32,
    the market's buffer @40 and the vault's balance @48 before anything moves. -/
namespace Val
  abbrev price   : UInt64 := 0
  abbrev depth   : UInt64 := 8
  abbrev risk    : UInt64 := 16
  abbrev base    : UInt64 := 24
  abbrev maxOi   : UInt64 := 32
  abbrev buffer  : UInt64 := 40
  abbrev vault   : UInt64 := 48
  abbrev block   : UInt64 := 56
end Val

/-- The price account is the FEED's, for this mint, signed in a recent slot, with a price inside the
    policy's bounds. The Adapter accepts any account and price, so this is asked here; the Verifier
    judges the rest of the evidence. -/
@[noinline] def readEvidence (arr c clock values : Ptr) : SolanaM Unit := do
  let evidence ← acc arr 18
  SolanaM.require (← keyIs (AccountView.ownerPtr evidence) FEED_PROGRAM_0 FEED_PROGRAM_1 FEED_PROGRAM_2 FEED_PROGRAM_3) errEvidence
  SolanaM.require ((← AccountView.dataLen evidence) == priceSize) errEvidence
  let e := AccountView.dataPtr evidence
  SolanaM.require ((← loadU64 e 0) == priceMagic) errEvidence
  SolanaM.require (← pubkeyEq (e + Price.feedId) (c + Crv.mint)) errEvidence
  let price ← loadU64 e Price.price
  SolanaM.require (price >= Policy.PRICE_MIN && price <= Policy.PRICE_MAX) errEvidence
  let slot ← loadU64 clock 0
  let signed ← loadU64 e Price.signedSlot
  SolanaM.require (signed <= slot) errEvidence
  SolanaM.require (slot - signed <= Policy.EVIDENCE_MAX_AGE_SLOTS) errEvidence
  let depthA ← loadU64 e Price.depthA
  let depth := depthA + (← loadU64 e Price.depthB)
  SolanaM.require (depth >= depthA) errOverflow
  storeU64 values Val.price price
  storeU64 values Val.depth depth

/-- The reserved ceiling is at most the current one and at least the policy's share of it. -/
@[noinline] def checkReservedCeiling (arr values : Ptr) : SolanaM Unit := do
  let price ← loadU64 values Val.price
  let depth ← loadU64 values Val.depth
  let ceiling ← Policy.marketCeiling price depth
  let reserved ← loadU64 (← dataAt arr 12) Mkt.maxOi
  SolanaM.require (reserved <= ceiling) errCeiling
  SolanaM.require (reserved >= (ceiling * Policy.RESERVATION_MIN_NUM + (Policy.RESERVATION_MIN_DEN - 1)) / Policy.RESERVATION_MIN_DEN) errCeiling

/-- The depth risk `D`, the base capacity `C0` and the matcher's ceiling come from the evidence and the
    pool's cash: the capital that the handover paid, which its record names. -/
@[noinline] def deriveCapacity (c values : Ptr) : SolanaM Unit := do
  let price ← loadU64 values Val.price
  let depth ← loadU64 values Val.depth
  let risk ← mulDiv64 depth Policy.DEPTH_RISK_NUM Policy.DEPTH_RISK_DEN
  let money ← loadU64 c Crv.capitalPaid
  let funds := min money risk
  let base := min Policy.OI_QUANTITY_MAX (← mulDiv64 funds Policy.POS_SCALE (Matcher.Policy.INVENTORY_DEN * price))
  SolanaM.require (base != 0) errCapacity
  storeU64 values Val.risk risk
  storeU64 values Val.base base
  storeU64 values Val.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES))

/-- Both receivers were created in this instruction, so they hold exactly what the Curve paid:
    the capital and the buffer of its record. -/
@[noinline] def checkReceived (arr c : Ptr) : SolanaM Unit := do
  SolanaM.require ((← balance (← acc arr 8)) == (← loadU64 c Crv.capitalPaid)) errReceived
  SolanaM.require ((← balance (← acc arr 19)) == (← loadU64 c Crv.bufferPaid)) errReceived

/-- The market's buffer and the vault grew by exactly what was deposited; anything that was there
    before stays apart. The portfolio is new. -/
@[noinline] def checkDeposited (ctx arr values : Ptr) : SolanaM Unit := do
  let c ← loadU64 ctx Ctx.curve
  let m ← dataAt arr 12
  let p ← dataAt arr 15
  let capital ← loadU64 c Crv.capitalPaid
  let buffer ← loadU64 c Crv.bufferPaid
  SolanaM.require ((← balance (← acc arr 8)) == 0) errCoreResult
  SolanaM.require ((← balance (← acc arr 19)) == 0) errCoreResult
  SolanaM.require ((← loadU64 p Pfl.capital) == capital) errCoreResult
  SolanaM.require (← pubkeyEq (p + Pfl.owner) (← keyAt arr 1)) errCoreResult
  SolanaM.require (← pubkeyEq (p + Pfl.matcher) (← keyAt arr 16)) errCoreResult
  SolanaM.require ((← loadU64 m Mkt.buffer) - (← loadU64 values Val.buffer) == buffer) errCoreResult
  SolanaM.require ((← balance (← acc arr 11)) - (← loadU64 values Val.vault) == capital + buffer) errCoreResult
  SolanaM.require ((← loadU64 m Mkt.markPrice) == (← loadU64 values Val.price)) errCoreResult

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

/-- The pool record. The account was created in this instruction: every field not written is zero. -/
@[noinline] def writePool (ctx arr values clock : Ptr) : SolanaM Unit := do
  let p ← dataAt arr 1
  let c ← loadU64 ctx Ctx.curve
  let data ← loadU64 ctx Ctx.data
  storeU64 p 0 poolMagic
  storeU8 p Pool.bump (← loadU8 data Bump.pool)
  storeU8 p Pool.rewardBump (← loadU8 data Bump.reward)
  storeU8 p Pool.unit (← loadU8 (← dataAt arr 18) Price.unit)
  storeU16 p Pool.epoch (← loadU16 c Crv.epoch)
  pubkeyCopy (p + Pool.mint) (c + Crv.mint)
  poolKeys arr p
  storeU64 p Pool.marketId (← loadU64 (← dataAt arr 12) Mkt.marketId)
  storeU64 p Pool.migrationPrice (← loadU64 values Val.price)
  storeU64 p Pool.migrationDepth (← loadU64 values Val.depth)
  storeU64 p Pool.reservation (← loadU64 data reservationAt)
  storeU64 p Pool.depthRisk (← loadU64 values Val.risk)
  storeU64 p Pool.graduatedSlot (← loadU64 clock 0)
  storeU64 p Pool.baseCapacity (← loadU64 values Val.base)

/-- The first price, the handover, the quantities for the paid capital and the two deposits, then the
    pool's trading account and matcher. -/
@[noinline] def openMarket (ctx arr values : Ptr) : SolanaM Unit := do
  let c ← loadU64 ctx Ctx.curve
  callInitAdapter ctx arr
  callRecord arr
  callCrank arr
  callHandover ctx arr
  checkReceived arr c
  deriveCapacity c values
  storeU64 values Val.buffer (← loadU64 (← dataAt arr 12) Mkt.buffer)
  storeU64 values Val.vault (← balance (← acc arr 11))
  callDeposit ctx (← acc arr 12) (← acc arr 19) 24 (← loadU64 c Crv.bufferPaid)
  callInitPortfolio ctx arr
  callDeposit ctx (← acc arr 15) (← acc arr 8) 6 (← loadU64 c Crv.capitalPaid)
  callInitMatcher ctx arr values
  callBindMatcher ctx arr

@[noinline] def graduate (arr data program : Ptr) : SolanaM Unit := do
  let ctx ← stackAlloc Ctx.block
  let values ← stackAlloc Val.block
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  storeU64 ctx Ctx.list arr
  storeU64 ctx Ctx.data data
  storeU64 ctx Ctx.program program
  checkFixed arr
  let c ← curveRecord arr
  storeU64 ctx Ctx.curve c
  checkRelease arr c program
  checkAddresses ctx
  checkReservation ctx arr clock
  readEvidence arr c clock values
  checkReservedCeiling arr values
  checkFundings arr data
  createAccounts ctx
  openMarket ctx arr values
  checkDeposited ctx arr values
  closeReceiver ctx arr
  writePool ctx arr values clock

end PerpUpG0004.Wrapper
