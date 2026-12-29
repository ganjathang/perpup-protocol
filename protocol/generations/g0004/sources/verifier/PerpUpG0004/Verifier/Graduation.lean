/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 0, AssertGraduationV1: the accounts a graduation left behind are exactly those the policy
  prescribes for the capital and the buffer paid in, the curve's trading fee and the evidence.
-/
import PerpUpG0004.Verifier.Release
import PerpUpG0004.Verifier.Evidence
import PerpUpG0004.Verifier.Market
import PerpUpG0004.Verifier.Components
import PerpUpG0004.Verifier.Pool

open LeanSVM

namespace PerpUpG0004.Verifier

/-! Accounts: 0 release, 1 price account, 2 pool, 3 DEX, 4 vault, 5 market, 6 portfolio, 7 matcher
    context, 8 adapter state, 9 deposit escrow, 10 share escrow, 11 release
    escrow, 12 fee escrow. The data is that of the Curve (`Dat`). -/

/-- `["curv", curve, epoch]` under the Wrapper. -/
@[noinline] def poolBump (r data target : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc seedBlock
  seedStart s poolTag (data + Dat.curve)
  part (s + 16) 2 (data + Dat.epoch) 2
  search s 3 (r + Rel.wrapper) errPoolAddress
  requireSame (s + 80) target errPoolAddress
  byteAt s 112

/-- `["mctx", pool, 0]` under the Wrapper. -/
@[noinline] def matcherBump (r pool target : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc seedBlock
  storeU32 s 8 0
  seedStart s matcherTag pool
  part (s + 16) 2 (s + 8) 4
  search s 3 (r + Rel.wrapper) errMatcherAddress
  requireSame (s + 80) target errMatcherAddress
  byteAt s 112

/-- `[tag, pool, number]` under the Wrapper; `number` points at eight bytes of the pool record. -/
@[noinline] def numberedBump (tag : UInt32) (r pool number target : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc seedBlock
  seedStart s tag pool
  part (s + 16) 2 number 8
  search s 3 (r + Rel.wrapper) errMarketAddress
  requireSame (s + 80) target errMarketAddress
  byteAt s 112

@[inline] def requireTailBump (data i found : UInt64) : SolanaM Unit := do
  SolanaM.require ((← byteAt data (Dat.bumps + i)) == found) errTailBump

/-- The market's form comes first because its stored authorities are compared here. `l` is the pool
    record, which holds the number of the reservation. -/
@[noinline] def checkMarketAddresses (arr r data found l : Ptr) : SolanaM Unit := do
  let pool ← keyAt arr 2
  let wrapper := r + Rel.wrapper
  requireTailBump data 0 (← numberedBump marketTag r pool (l + Pool.reservation) (← keyAt arr 5))
  let adapter ← keyAt arr 8
  requireTailBump data 1 (← numberedBump adapterTag r pool (l + Pool.reservation) adapter)
  requireForm (← acc arr 5) (r + Rel.core) marketSize marketMagic errMarketForm
  let m ← dataAt arr 5
  let oracle ← canonical oracleTag adapter (r + Rel.adapter) (m + Mkt.oracleAuth) errStoredOracle
  requireTailBump data 2 oracle
  storeU64 found 16 oracle
  let reward ← canonical rewardTag pool wrapper (m + Mkt.rewardRecipient) errStoredReward
  requireTailBump data 3 reward
  storeU64 found 8 reward

@[noinline] def checkEscrowAddresses (arr r data : Ptr) : SolanaM Unit := do
  let pool ← keyAt arr 2
  let wrapper := r + Rel.wrapper
  requireTailBump data 6 (← canonical depositEscrowTag pool wrapper (← keyAt arr 9) errDepositEscrow)
  requireTailBump data 7 (← canonical shareEscrowTag pool wrapper (← keyAt arr 10) errShareEscrow)
  requireTailBump data 8 (← canonical releaseEscrowTag pool wrapper (← keyAt arr 11) errReleaseEscrow)
  requireTailBump data 9 (← canonical feeEscrowTag pool wrapper (← keyAt arr 12) errFeeEscrow)
  let _ ← canonical reserveTag pool wrapper (data + Dat.reserveReceiver) errReserveReceiver
  requireSame (data + Dat.bufferReceiver) (← keyAt arr 12) errBufferReceiver

@[noinline] def checkAddresses (arr r data found l : Ptr) : SolanaM Unit := do
  let pool ← keyAt arr 2
  storeU64 found 0 (← poolBump r data pool)
  checkMarketAddresses arr r data found l
  requireTailBump data 4 (← canonical portfolioTag pool (r + Rel.wrapper) (← keyAt arr 6) errPortfolioAddress)
  requireTailBump data 5 (← matcherBump r pool (← keyAt arr 7))
  checkEscrowAddresses arr r data

/-- The DEX is the release's, and a graduation does not write it: it has the hash the Curve took at
    the handover. -/
@[noinline] def checkDex (arr r data : Ptr) : SolanaM Unit := do
  requireSame (← keyAt arr 3) (r + Rel.preState) errDexNotRelease
  requireSame (← keyAt arr 4) (r + Rel.vault) errVaultNotRelease
  let d ← dexRecord (← acc arr 3) (r + Rel.core) (r + Rel.quoteMint) (r + Rel.vault)
  let buf ← stackAlloc 48
  storeU64 buf 0 d
  storeU64 buf 8 dexSize
  let rc ← sysSha256 buf 1 (buf + 16)
  SolanaM.require (rc == 0) rc
  requireSame (buf + 16) (data + Dat.preState) errDexPreState
  checkVault (← acc arr 4) (r + Rel.quoteMint)
  -- Anyone can send tokens to the vault, so it may hold more than this graduation deposited.
  let paid := (← loadU64 data Dat.capital) + (← loadU64 data Dat.buffer)
  SolanaM.require ((← loadU64 (← dataAt arr 4) Tok.amount) >= paid) errVaultShort

/-- With equal precision of share and quote, at most one quote atom per share atom. -/
@[noinline] def checkSupply (data : Ptr) : SolanaM Unit := do
  let reserve ← loadU64 data Dat.capital
  SolanaM.require (reserve != 0) errReserveZero
  SolanaM.require ((← loadU64 data Dat.supply) >= reserve) errSupply

@[noinline] def checkPool (arr l data values q : Ptr) : SolanaM Unit := do
  checkPoolKeys arr l data
  checkPoolValues arr l data values q
  checkPoolZeros l

/-- Market, portfolio, matcher and adapter for the price of `e` and the quantities `q`. `values`
    holds the slot @0. -/
@[noinline] def checkMarketSide (arr r data values q : Ptr) : SolanaM Unit := do
  let e ← dataAt arr 1
  let m ← dataAt arr 5
  let price ← loadU64 e Price.price
  let slot ← loadU64 values 0
  checkMarketTerms m data
  checkTradingFee m data
  requireSame (m + Mkt.dex) (← keyAt arr 3) errMarketDex
  requireZero (m + Mkt.insuranceAuth) 4 errInsuranceAuthority
  requireSame (m + Mkt.bufferAuth) (← keyAt arr 2) errBufferAuthority
  checkCeiling m (← loadU64 q Qty.ceiling)
  checkFirstPrice m price slot (← loadU64 data Dat.buffer)
  checkPortfolio arr r (← loadU64 data Dat.capital)
  let marketId ← loadU64 m Mkt.marketId
  checkMatcherTerms arr r marketId
  checkMatcherQuantities (← dataAt arr 7) q
  -- the matcher's ceiling is the market's own
  requireWord (← dataAt arr 7) Mtx.maxOi (← loadU64 m Mkt.maxOi) errMatcherMaxOi

/-- `found` holds the bumps found: pool @0, reward @8, price key @16. -/
@[noinline] def checkOracleSide (arr r data found values : Ptr) : SolanaM Unit := do
  let e ← dataAt arr 1
  let marketId ← loadU64 (← dataAt arr 5) Mkt.marketId
  checkAdapterBinding arr r data (← loadU64 found 16) marketId
  checkAdapterState arr e (← loadU64 e Price.price) (← loadU64 values 0)

@[noinline] def assertGraduation (arr data program : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 data Dat.tailLen) == 10) errMalformed
  let clock ← stackAlloc 40
  let found ← stackAlloc 24
  let values ← stackAlloc 16
  let q ← stackAlloc Qty.block
  let r ← releaseRecord (← acc arr 0) program
  SolanaM.require (← keyIs (r + Rel.policy) POLICY_0 POLICY_1 POLICY_2 POLICY_3) errPolicy
  let l ← poolRecord (← acc arr 2) (r + Rel.wrapper)
  checkAddresses arr r data found l
  SolanaM.require ((← byteAt l Pool.bump) == (← loadU64 found 0)) errPoolBump
  SolanaM.require ((← byteAt l Pool.rewardBump) == (← loadU64 found 8)) errRewardBump
  readClock clock
  storeU64 values 0 (← loadU64 clock 0)
  let e ← checkEvidence arr r data clock (values + 8)
  deriveQuantities (← loadU64 e Price.price) (← loadU64 values 8) (← loadU64 data Dat.capital) q
  checkMarketSide arr r data values q
  checkOracleSide arr r data found values
  checkDex arr r data
  checkPool arr l data values q
  checkEscrows arr r data
  checkSupply data

end PerpUpG0004.Verifier
