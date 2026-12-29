/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Pool record and escrows. Every byte of these accounts is covered.
-/
import PerpUpG0004.Policy
import PerpUpG0004.Verifier.Components

open LeanSVM

namespace PerpUpG0004.Verifier

@[noinline] def poolRecord (pool : AccountView) (wrapper : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) wrapper) errPoolOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) errPoolForm
  let l := AccountView.dataPtr pool
  SolanaM.require ((← loadU64 l 0) == poolMagic) errPoolForm
  return l

@[noinline] def checkPoolKeys (arr l data : Ptr) : SolanaM Unit := do
  requireSame (l + Pool.mint) (data + Dat.mint) errPoolMint
  requireSame (l + Pool.curve) (data + Dat.curve) errPoolCurve
  requireSame (l + Pool.shareMint) (data + Dat.shareMint) errPoolShareMint
  requireSame (l + Pool.market) (← keyAt arr 5) errPoolMarket
  requireSame (l + Pool.portfolio) (← keyAt arr 6) errPoolPortfolio
  requireSame (l + Pool.matcherCtx) (← keyAt arr 7) errPoolMatcher
  requireSame (l + Pool.adapter) (← keyAt arr 8) errPoolAdapter
  requireSame (l + Pool.feed) (← keyAt arr 1) errPoolFeed
  requireSame (l + Pool.feeEscrow) (← keyAt arr 12) errPoolFeeEscrow
  requireSame (l + Pool.releaseEscrow) (← keyAt arr 11) errPoolReleaseEscrow
  requireSame (l + Pool.depositEscrow) (← keyAt arr 9) errPoolDepositEscrow
  requireSame (l + Pool.shareEscrow) (← keyAt arr 10) errPoolShareEscrow
  requireSame (l + Pool.release) (← keyAt arr 0) errPoolRelease

/-- `values` holds the slot @0 and `D` @8. -/
@[noinline] def checkPoolValues (arr l data values q : Ptr) : SolanaM Unit := do
  let e ← dataAt arr 1
  SolanaM.require ((← loadU16 l Pool.epoch).toUInt64 == (← loadU16 data Dat.epoch).toUInt64) errPoolEpoch
  requireWord l Pool.marketId (← loadU64 (← dataAt arr 5) Mkt.marketId) errPoolMarketId
  SolanaM.require ((← byteAt l Pool.unit) == (← byteAt e Price.unit)) errPoolUnit
  -- The number of the reservation names the price account.
  SolanaM.require (((← loadU64 l Pool.reservation) >>> 8) == ((← loadU64 (← keyAt arr 1) 0) >>> 8)) errPoolFeed
  requireWord l Pool.migrationPrice (← loadU64 e Price.price) errPoolPrice
  requireWord l Pool.migrationDepth (← loadU64 values 8) errPoolDepth
  requireWord l Pool.graduatedSlot (← loadU64 values 0) errPoolSlot
  requireWord l Pool.depthRisk (← loadU64 q Qty.risk) errPoolDepthRisk
  requireWord l Pool.baseCapacity (← loadU64 q Qty.base) errPoolBaseCapacity

@[noinline] def checkPoolZeros (l : Ptr) : SolanaM Unit := do
  requireZero (l + Pool.mintRef) 4 errPoolReserved
  SolanaM.require ((← loadU8 l Pool.gapA) == 0 && (← loadU16 l Pool.gapB) == 0) errPoolReserved
  requireZero (l + Pool.shareAccounts) 4 errPoolCounters
  requireZero (l + Pool.incomeAccounts) 8 errPoolCounters
  requireZero (l + Pool.lateAccounts) 3 errPoolCounters

/-- A token account as it is created: only mint, authority and state are set. `errors` is the first
    code of its range. -/
@[noinline] def checkEscrow (escrow : AccountView) (mint authority errors : UInt64) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr escrow) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3) (errors + Escrow.form)
  SolanaM.require ((← AccountView.dataLen escrow) == tokenSize) (errors + Escrow.form)
  let t := AccountView.dataPtr escrow
  SolanaM.require ((← loadU8 t Tok.state) == 1) (errors + Escrow.form)
  requireSame t mint (errors + Escrow.mint)
  requireSame (t + Tok.owner) authority (errors + Escrow.authority)
  requireWord t Tok.amount 0 (errors + Escrow.balance)
  let delegate ← orLoop (t + Tok.delegate) 0 4 (← loadU32 t (Tok.delegate + 32)).toUInt64
  SolanaM.require ((delegate ||| (← loadU64 t Tok.delegatedAmount)) == 0) (errors + Escrow.delegate)
  let native ← loadU64 t Tok.native
  SolanaM.require ((native ||| (← loadU32 t (Tok.native + 8)).toUInt64) == 0) (errors + Escrow.native)
  let close ← orLoop (t + Tok.close) 0 4 (← loadU32 t (Tok.close + 32)).toUInt64
  SolanaM.require (close == 0) (errors + Escrow.close)

@[noinline] def checkEscrows (arr r data : Ptr) : SolanaM Unit := do
  let pool ← keyAt arr 2
  checkEscrow (← acc arr 9) (r + Rel.quoteMint) pool depositEscrowErrors
  checkEscrow (← acc arr 10) (data + Dat.shareMint) pool shareEscrowErrors
  checkEscrow (← acc arr 11) (r + Rel.quoteMint) pool releaseEscrowErrors
  checkEscrow (← acc arr 12) (r + Rel.quoteMint) pool feeEscrowErrors

end PerpUpG0004.Verifier
