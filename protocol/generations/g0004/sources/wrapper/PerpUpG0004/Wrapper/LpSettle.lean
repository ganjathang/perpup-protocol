/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 7 and 15: RedeemResolved and RecoverOrphan.
-/
import PerpUpG0004.Wrapper.LpFees

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

/-! ### 7 RedeemResolved: [0 holder S W, 1 to 12 pool block, 13 holder's share account W, 14 holder's quote
    account W]; data 18: shares @1, minOut @9, flags @17. -/

@[noinline] def checkRedeemer (arr data program : Ptr) : SolanaM Ptr := do
  requireSigned (← acc arr 0)
  requireWritable (← acc arr 0)
  blockWritable (arr + 8)
  requireWritable (← acc arr 13)
  requireWritable (← acc arr 14)
  let p ← lpPool (← acc arr 1) program
  blockBindings (arr + 8) p program
  let source ← acc arr 13
  SolanaM.require (← tokensOf source (← acc arr 2) (← keyAt arr 0)) errTokenAccount
  let shares ← loadU64 data 1
  SolanaM.require (shares != 0 && shares <= (← balance source)) errShares
  SolanaM.require ((← knownMarket (← acc arr 3) p) >= 2) errNotResolved
  -- The payment is valued from the pool's account, also once the market is gone.
  requirePortfolio (← acc (arr + 8) Blk.portfolio)
  return p

/-- No margin is locked any more, so the whole equity is available: `floor(shares x E / T)`. No exit fee. -/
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
  let dest ← acc arr 14
  let mint ← acc arr 2
  SolanaM.require (← usable dest (← acc arr 10) (AccountView.keyPtr holder)) errDestination
  let shares ← loadU64 data 1
  tokenBurn (← acc arr 11) (← acc arr 13) mint holder shares
  SolanaM.require ((← loadU64 v PoolVal.total) - (← supply mint) == shares) errAccounting
  withdraw block v dest pay

/-! ### 15 RecoverOrphan: [0 to 11 pool block]; data 1. -/

/-- No share exists and no request has a claim (1444). The market has to be resolved or gone as well
    (1453): until then the money stays where closing traders may need it. -/
@[noinline] def requireOwnerless (block p : Ptr) : SolanaM Unit := do
  SolanaM.require ((← supply (← acc block Blk.shareMint)) == 0) errOrphan
  SolanaM.require ((← loadU64 p Pool.pendingDepositQuote) == 0 && (← loadU64 p Pool.pendingRedeemShares) == 0) errOrphan
  SolanaM.require ((← loadU64 p Pool.owedQuote) == 0 && (← loadU64 p Pool.owedShares) == 0) errOrphan
  -- What is recovered is valued from the pool's account, also once the market is gone.
  requirePortfolio (← acc block Blk.portfolio)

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
