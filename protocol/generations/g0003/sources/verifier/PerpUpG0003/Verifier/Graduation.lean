/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 0, AssertGraduationV1 (INTERFACE.md section 9.1): the accounts a graduation left behind are
  exactly those the policy prescribes for the curve's reserve, buffer and evidence.
-/
import PerpUpG0003.Verifier.Release
import PerpUpG0003.Verifier.Evidence
import PerpUpG0003.Verifier.Market
import PerpUpG0003.Verifier.Components
import PerpUpG0003.Verifier.Pool

open LeanSVM

namespace PerpUpG0003.Verifier

/-! Accounts: 0 release, 1 price account, 2 pool, 3 DEX, 4 vault, 5 market, 6 portfolio, 7 matcher
    context, 8 adapter state, 9 mint reference, 10 deposit escrow, 11 share escrow, 12 release
    escrow, 13 fee escrow. The data is that of the Curve (`Dat`). -/

/-! Bumps found by the search, kept as words for the stored ones: pool @0, reward @8, oracle @16. -/

/-- `["curv", mint, epoch]` under the Wrapper. -/
@[noinline] def poolBump (r data target : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc seedBlock
  seedStart s poolTag (data + Dat.mint)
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

@[inline] def requireTailBump (data i found : UInt64) : SolanaM Unit := do
  SolanaM.require ((← byteAt data (Dat.bumps + i)) == found) errTailBump

/-- The market's form comes first because its stored authorities are compared here. -/
@[noinline] def checkMarketAddresses (arr r data found : Ptr) : SolanaM Unit := do
  let pool ← keyAt arr 2
  let wrapper := r + Rel.wrapper
  requireTailBump data 0 (← canonical marketTag pool wrapper (← keyAt arr 5) errMarketAddress)
  let adapter ← keyAt arr 8
  requireTailBump data 1 (← canonical adapterTag pool wrapper adapter errAdapterAddress)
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
  requireTailBump data 6 (← canonical depositEscrowTag pool wrapper (← keyAt arr 10) errDepositEscrow)
  requireTailBump data 7 (← canonical shareEscrowTag pool wrapper (← keyAt arr 11) errShareEscrow)
  requireTailBump data 8 (← canonical releaseEscrowTag pool wrapper (← keyAt arr 12) errReleaseEscrow)
  requireTailBump data 9 (← canonical feeEscrowTag pool wrapper (← keyAt arr 13) errFeeEscrow)
  let _ ← canonical reserveTag pool wrapper (data + Dat.reserveReceiver) errReserveReceiver
  requireSame (data + Dat.bufferReceiver) (← keyAt arr 13) errBufferReceiver

@[noinline] def checkAddresses (arr r data found : Ptr) : SolanaM Unit := do
  let pool ← keyAt arr 2
  storeU64 found 0 (← poolBump r data pool)
  checkMarketAddresses arr r data found
  requireTailBump data 4 (← canonical portfolioTag pool (r + Rel.wrapper) (← keyAt arr 6) errPortfolioAddress)
  requireTailBump data 5 (← matcherBump r pool (← keyAt arr 7))
  checkEscrowAddresses arr r data

/-- The DEX before the graduation, rebuilt from the DEX after it, has the hash the Curve took at the
    handover. Every byte of the DEX is covered by that hash or by the difference. -/
@[noinline] def checkDexChange (d m data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 184
  let next ← loadU64 d Dex.nextMarketId
  SolanaM.require (next != 0 && (← loadU64 m Mkt.marketId) == next - 1) errDexMarketId
  let reserve ← loadU64 data Dat.reserve
  let buffer ← loadU64 data Dat.buffer
  let paid := reserve + buffer
  let held ← loadU64 d Dex.vaultBalance
  let capital ← loadU64 d Dex.totalCapital
  let buffers ← loadU64 d Dex.totalBuffer
  SolanaM.require (paid >= reserve && held >= paid && capital >= reserve && buffers >= buffer) errDexArithmetic
  storeU64 buf 0 (next - 1)
  storeU64 buf 8 (held - paid)
  storeU64 buf 16 (capital - reserve)
  storeU64 buf 24 (buffers - buffer)
  part (buf + 32) 0 d Dex.nextMarketId
  part (buf + 32) 1 buf 8
  part (buf + 32) 2 (d + 80) 8
  part (buf + 32) 3 (buf + 8) 16
  part (buf + 32) 4 (d + 104) 24
  part (buf + 32) 5 (buf + 24) 8
  let rc ← sysSha256 (buf + 32) 6 (buf + 128)
  SolanaM.require (rc == 0) rc
  requireSame (buf + 128) (data + Dat.preState) errDexPreState

@[noinline] def checkDex (arr r data : Ptr) : SolanaM Unit := do
  requireSame (← keyAt arr 3) (r + Rel.preState) errDexNotRelease
  requireSame (← keyAt arr 4) (r + Rel.vault) errVaultNotRelease
  let d ← dexRecord (← acc arr 3) (r + Rel.core) (r + Rel.quoteMint) (r + Rel.vault)
  checkDexChange d (← dataAt arr 5) data
  checkVault (← acc arr 4) (r + Rel.quoteMint)
  -- Anyone can send tokens to the vault, so it may hold more than the DEX records.
  SolanaM.require ((← loadU64 (← dataAt arr 4) Tok.amount) >= (← loadU64 d Dex.vaultBalance)) errVaultShort

/-- With equal precision of share and quote, at most one quote atom per share atom (9.1). -/
@[noinline] def checkSupply (data : Ptr) : SolanaM Unit := do
  let reserve ← loadU64 data Dat.reserve
  SolanaM.require (reserve != 0) errReserveZero
  SolanaM.require ((← loadU64 data Dat.supply) >= reserve) errSupply

/-- `values` holds slot @0, depth @8 and the words of `Policy.capacity` from @16 on. -/
@[noinline] def checkCapacity (e data values : Ptr) : SolanaM Unit := do
  let cap := values + 16
  Policy.capacity (← loadU64 data Dat.reserve) (← loadU64 values 8) (← loadU64 e Price.price) cap
  SolanaM.require ((← loadU64 cap Policy.Cap.fill) != 0 && (← loadU64 cap Policy.Cap.maxOi) != 0) errNoCapacity

@[noinline] def checkPool (arr r data found values : Ptr) : SolanaM Unit := do
  let l ← poolRecord (← acc arr 2) (r + Rel.wrapper)
  SolanaM.require ((← byteAt l Pool.bump) == (← loadU64 found 0)) errPoolBump
  SolanaM.require ((← byteAt l Pool.rewardBump) == (← loadU64 found 8)) errRewardBump
  checkPoolKeys arr l data
  checkPoolValues arr l data values

@[noinline] def assertGraduation (arr data program : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 data Dat.tailLen) == 10) errMalformed
  let clock ← stackAlloc 40
  let found ← stackAlloc 24
  let values ← stackAlloc 48
  let r ← releaseRecord (← acc arr 0) program
  SolanaM.require (← keyIs (r + Rel.policy) POLICY_0 POLICY_1 POLICY_2 POLICY_3) errPolicy
  checkAddresses arr r data found
  readClock clock
  storeU64 values 0 (← loadU64 clock 0)
  let e ← checkEvidence arr r data clock (values + 8)
  checkCapacity e data values
  let m ← dataAt arr 5
  checkMarketTerms m r e clock (← loadU64 (values + 16) Policy.Cap.maxOi)
  checkMarketFresh m (← loadU64 data Dat.buffer)
  checkPortfolio arr r (← loadU64 data Dat.reserve)
  checkMatcherTerms arr r data
  checkMatcherState (← dataAt arr 7) e (values + 16) (← loadU64 data Dat.reserve) (← loadU64 clock 0)
  checkAdapter arr r data (← loadU64 found 16)
  checkDex arr r data
  checkPool arr r data found values
  checkEscrows arr r data
  checkSupply data

end PerpUpG0003.Verifier
