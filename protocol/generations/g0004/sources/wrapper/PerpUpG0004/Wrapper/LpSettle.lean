/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 13, 7 and 15: SettleLocked, RedeemResolved and RecoverOrphan.
-/
import PerpUpG0004.Wrapper.LpRecords
import PerpUpG0004.Wrapper.LpFees

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

/-! ### 13 SettleLocked: [0 payer S W, 1 to 13 pool block, 14 release escrow W, 15 epoch end W, 16 system
    program]; data 9: fund @1. -/

/-- State of the market (1413), then the claim, the evidence and the fees that belong to it. Core's
    freshness and the age of the last update are judged on the market's own fields. -/
@[noinline] def prepareSettlement (block p : Ptr) : SolanaM Unit := do
  let market ← acc block Blk.market
  let status ← knownMarket market p
  if status >= 2 then
    claimPool block
    settleFees block p
    SolanaM.require (← marketSwept market p) errNotSwept
  else
    let clock ← stackAlloc 40
    SolanaM.require (status == 0) errWindDown
    readClock clock
    let m := AccountView.dataPtr market
    let code := settleCode status (← loadU64 clock 0) (← loadU64 m Mkt.lastOracleSlot) (← loadU64 m Mkt.maxStaleness)
    SolanaM.require (code == 0) code
    checkValuation block clock 0 false
    refreshPool block 0
    settleFees block p

/-- The cohort's payment: its pending profit rounds to zero (1442) and the payment is available (1443). -/
@[noinline] def cohortPayment (v : Ptr) : SolanaM UInt64 := do
  let locked ← loadU64 v PoolVal.locked
  let total ← loadU64 v PoolVal.total
  SolanaM.require (shareOf locked (← loadU64 v PoolVal.profit) total == 0) errCohortPending
  let pay := shareOf locked (← loadU64 v PoolVal.equity) total
  SolanaM.require (pay <= (← loadU64 v PoolVal.available)) errIlliquid
  return pay

/-- The current lock epoch has no record yet (1449). Returns the bump of its address. -/
@[noinline] def checkEpochEnd (arr p program : Ptr) : SolanaM UInt8 := do
  let s ← stackAlloc recordBlock
  let target ← acc arr 15
  epochEndSeeds s (← keyAt arr 1) (← loadU64 p Pool.lockEpoch)
  let bump ← canonicalBump s 3 program target errEpochEnd
  SolanaM.require (← absent target) errEpochEnd
  return bump

@[noinline] def writeEpochEnd (arr program : Ptr) (bump : UInt8) (fund pay : UInt64) : SolanaM Unit := do
  let s ← stackAlloc recordBlock
  let p ← dataAt arr 1
  let target ← acc arr 15
  let epoch ← loadU64 p Pool.lockEpoch
  epochEndSeeds s (← keyAt arr 1) epoch
  let seeds ← recordSigner s 3 bump
  createRecord (← acc arr 0) (← acc arr 16) target program fund epochEndSize seeds
  let e := AccountView.dataPtr target
  storeU64 e 0 epochEndMagic
  storeU64 e End.epoch epoch
  storeU64 e End.shares (← loadU64 p Pool.lockedShares)
  storeU64 e End.payment pay

@[noinline] def checkSettleAccounts (arr program : Ptr) : SolanaM Ptr := do
  requireSigned (← acc arr 0)
  requireWritable (← acc arr 0)
  blockWritable (arr + 8)
  requireWritable (← acc arr 14)
  requireWritable (← acc arr 15)
  let p ← lpPool (← acc arr 1) program
  blockBindings (arr + 8) p program
  requireKey (← acc arr 14) (p + Pool.releaseEscrow) errPosition
  requireSystem (← acc arr 16)
  return p

@[noinline] def settleLocked (arr data program : Ptr) : SolanaM Unit := do
  let block := arr + 8
  let p ← checkSettleAccounts arr program
  let bump ← checkEpochEnd arr p program
  SolanaM.require ((← loadU64 p Pool.lockedShares) != 0) errNothingLocked
  prepareSettlement block p
  let v ← stackAlloc PoolVal.block
  readValues block v
  let pay ← cohortPayment v
  raise (p + Pool.settledUnpaid) pay
  let epoch ← loadU64 p Pool.lockEpoch
  SolanaM.require (epoch != 0xffffffffffffffff) errOverflow
  let fund ← loadU64 data 1
  requireFunded (← acc arr 15) fund
  writeEpochEnd arr program bump fund pay
  withdraw block v (← acc arr 14) pay
  storeU64 p Pool.lockedShares 0
  storeU64 p Pool.lockEpoch (epoch + 1)

/-! ### 7 RedeemResolved: [0 holder S W, 1 to 13 pool block, 14 holder's share account W, 15 holder's quote
    account W]; data 18: shares @1, minOut @9, flags @17. -/

@[noinline] def checkRedeemer (arr data program : Ptr) : SolanaM Ptr := do
  requireSigned (← acc arr 0)
  requireWritable (← acc arr 0)
  blockWritable (arr + 8)
  requireWritable (← acc arr 14)
  requireWritable (← acc arr 15)
  let p ← lpPool (← acc arr 1) program
  blockBindings (arr + 8) p program
  let source ← acc arr 14
  SolanaM.require (← tokensOf source (← acc arr 2) (← keyAt arr 0)) errTokenAccount
  let shares ← loadU64 data 1
  SolanaM.require (shares != 0 && shares <= (← balance source)) errShares
  SolanaM.require ((← knownMarket (← acc arr 3) p) >= 2) errNotResolved
  SolanaM.require ((← loadU64 p Pool.lockedShares) == 0) errCohortOpen
  return p

/-- No share is locked and no margin is, so the whole equity is available: `floor(shares x E / T)`. -/
@[noinline] def terminalPayment (data v : Ptr) : SolanaM UInt64 := do
  let pay := shareOf (← loadU64 data 1) (← loadU64 v PoolVal.equity) (← loadU64 v PoolVal.total)
  SolanaM.require (pay != 0 || (← loadU8 data 17) == 1) errZeroPayment
  SolanaM.require (pay >= (← loadU64 data 9)) errMinOut
  return pay

@[noinline] def redeemResolved (arr data program : Ptr) : SolanaM Unit := do
  let block := arr + 8
  let p ← checkRedeemer arr data program
  claimPool block
  settleFees block p
  SolanaM.require (← marketSwept (← acc arr 3) p) errNotSwept
  let v ← stackAlloc PoolVal.block
  readValues block v
  let pay ← terminalPayment data v
  let holder ← acc arr 0
  let dest ← acc arr 15
  let mint ← acc arr 2
  SolanaM.require (← usable dest (← acc arr 10) (AccountView.keyPtr holder)) errDestination
  let shares ← loadU64 data 1
  tokenBurn (← acc arr 11) (← acc arr 14) mint holder shares
  SolanaM.require ((← loadU64 v PoolVal.ordinary) - (← supply mint) == shares) errAccounting
  withdraw block v dest pay

/-! ### 15 RecoverOrphan: [0 to 12 pool block]; data 1. -/

/-- No share exists and no request has a claim (1444). The market has to be resolved or gone as well
    (1453): until then the money stays where closing traders may need it. Payments of settled epochs lie in the release
    escrow, which this instruction never touches. -/
@[noinline] def requireOwnerless (block p : Ptr) : SolanaM Unit := do
  SolanaM.require ((← supply (← acc block Blk.shareMint)) == 0 && (← loadU64 p Pool.lockedShares) == 0) errOrphan
  SolanaM.require ((← loadU64 p Pool.pendingDepositQuote) == 0 && (← loadU64 p Pool.pendingRedeemShares) == 0) errOrphan
  SolanaM.require ((← loadU64 p Pool.owedQuote) == 0 && (← loadU64 p Pool.owedShares) == 0) errOrphan

@[noinline] def recoverOrphan (block program : Ptr) : SolanaM Unit := do
  let v ← stackAlloc PoolVal.block
  blockWritable block
  let p ← lpPool (← acc block Blk.pool) program
  blockBindings block p program
  requireOwnerless block p
  SolanaM.require ((← knownMarket (← acc block Blk.market) p) >= 2) errOrphanOpen
  claimPool block
  settleFees block p
  readValues block v
  let amount ← loadU64 v PoolVal.available
  SolanaM.require (amount != 0) errOrphan
  creditTreasury p amount
  withdraw block v (← acc block Blk.feeEscrow) amount
  storeU64 p Pool.ownerlessAccrued ((← loadU64 p Pool.ownerlessAccrued) + amount)

end PerpUpG0004.Wrapper
