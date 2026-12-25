/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Fee settlement and opcodes 9 and 10, SettleFees and ClaimFees. Every instruction that settles fees
  runs all of it through `settleFees`: the reward pot is split, four fifths to the pool's capital and
  one fifth to the treasury with a carry, and in a resolved market the buffer pot goes to the pool's
  capital in full. The two amounts are the fields of Core's market before the calls, so a transfer to
  one of the pool's token accounts moves neither.
-/
import PerpUpG0004.Wrapper.LpMarket

open LeanSVM

namespace PerpUpG0004.Wrapper

/-- The market pays its reward to the pool's recipient, and the fee escrow is a quote account under
    the pool's authority. A frozen escrow is left to the transfer that meets it. -/
@[noinline] def checkFeeAccounts (block : Ptr) : SolanaM Unit := do
  let m ← dataAt block Blk.market
  SolanaM.require (← pubkeyEq (m + Mkt.rewardRecipient) (← keyAt block Blk.reward)) errFeeAccounts
  SolanaM.require (← tokensOf (← acc block Blk.feeEscrow) (← acc block Blk.quote) (← keyAt block Blk.pool)) errFeeAccounts

/-- The whole accrued reward moves into the fee escrow. -/
@[noinline] def collectReward (block : Ptr) (reward : UInt64) : SolanaM Unit := do
  if reward == 0 then return ()
  let m ← dataAt block Blk.market
  let escrow ← acc block Blk.feeEscrow
  let before ← balance escrow
  claimReward block reward
  SolanaM.require ((← balance escrow) - before == reward && (← loadU64 m Mkt.rewardAccrued) == 0) errAccounting

/-- `amount` of the fee escrow becomes capital of the pool. -/
@[noinline] def depositEscrowed (block : Ptr) (amount : UInt64) : SolanaM Unit := do
  if amount == 0 then return ()
  let escrow ← acc block Blk.feeEscrow
  let portfolio ← acc block Blk.portfolio
  let held ← balance escrow
  let before ← capital portfolio
  moveCollateral block escrow 6 amount
  SolanaM.require (held - (← balance escrow) == amount && (← capital portfolio) - before == amount) errAccounting

/-- The LP part of the fee income becomes pool capital. -/
@[noinline] def splitReward (block p : Ptr) (reward : UInt64) : SolanaM Unit := do
  let carry ← loadU64 p Pool.feeCarry
  depositEscrowed block (lpFee reward carry)
  storeU64 p Pool.feeCarry (nextCarry reward carry)

/-- What of the buffer pot the pool takes: all of it once the market is resolved, nothing before. The
    buffer stands behind the traders until then. -/
@[inline] def bufferDue (status buffer : UInt64) : UInt64 :=
  if status == 2 then buffer else 0

@[noinline] def takeBuffer (block : Ptr) (status : UInt64) : SolanaM Unit := do
  let m ← dataAt block Blk.market
  let due := bufferDue status (← loadU64 m Mkt.buffer)
  if due == 0 then return ()
  let escrow ← acc block Blk.feeEscrow
  let before ← balance escrow
  withdrawBuffer block due
  SolanaM.require ((← balance escrow) - before == due && (← loadU64 m Mkt.buffer) == 0) errAccounting
  depositEscrowed block due

/-- `treasuryHeld` is checked, the lifetime total wraps. -/
@[noinline] def creditTreasury (p : Ptr) (amount : UInt64) : SolanaM Unit := do
  raise (p + Pool.treasuryHeld) amount
  storeU64 p Pool.treasuryAccrued ((← loadU64 p Pool.treasuryAccrued) + amount)

/-- The accrued reward is known before it is claimed, so the treasury's part is recorded before a
    token moves, and a counter that does not fit is refused first. -/
@[noinline] def settleFees (block p : Ptr) : SolanaM Unit := do
  let status ← knownMarket (← acc block Blk.market) p
  -- Core closes a market only with empty pots, so nothing was left in one.
  if status == marketGone then return ()
  checkFeeAccounts block
  let reward ← loadU64 (← dataAt block Blk.market) Mkt.rewardAccrued
  creditTreasury p (treasuryFee reward (← loadU64 p Pool.feeCarry))
  collectReward block reward
  splitReward block p reward
  takeBuffer block status

/-- [0 pool W, 1 market W, 2 pool portfolio W, 3 reward recipient, 4 fee escrow W, 5 DEX, 6 vault W,
    7 quote mint, 8 token program, 9 Core]; data 1. Its accounts are the pool block without the share
    mint, the price account and the mint reference; position 5 is read only. -/
@[noinline] def settleFeesAlone (arr program : Ptr) : SolanaM Unit := do
  let block ← stackAlloc Blk.size
  storeU64 block 0 (← acc arr 0)
  storeU64 block 16 (← acc arr 1)
  storeU64 block 24 (← acc arr 2)
  storeU64 block 40 (← acc arr 3)
  storeU64 block 48 (← acc arr 4)
  storeU64 block 56 (← acc arr 5)
  storeU64 block 64 (← acc arr 6)
  storeU64 block 72 (← acc arr 7)
  storeU64 block 80 (← acc arr 8)
  storeU64 block 88 (← acc arr 9)
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 2)
  requireWritable (← acc arr 4)
  requireWritable (← acc arr 6)
  let p ← lpPool (← acc arr 0) program
  marketBindings block p
  paymentBindings block p program
  settleFees block p

/-! ### 10 ClaimFees: [0 pool W, 1 fee escrow W, 2 quote mint, 3 treasury's quote account W, 4 token
    program]; data 1. Anyone may send it. No LP instruction depends on it. -/

/-- A usable quote account of the owner compiled into the policy (1455). -/
@[noinline] def requireTreasury (dest quote : AccountView) : SolanaM Unit := do
  let owner ← stackAlloc 32
  storeU64 owner 0 Policy.LP_TREASURY_OWNER_0
  storeU64 owner 8 Policy.LP_TREASURY_OWNER_1
  storeU64 owner 16 Policy.LP_TREASURY_OWNER_2
  storeU64 owner 24 Policy.LP_TREASURY_OWNER_3
  SolanaM.require (← usable dest quote owner) errTreasury

@[noinline] def claimFees (arr program : Ptr) : SolanaM Unit := do
  let pool ← acc arr 0
  let escrow ← acc arr 1
  let quote ← acc arr 2
  let dest ← acc arr 3
  let token ← acc arr 4
  requireWritable pool
  requireWritable escrow
  requireWritable dest
  let p ← lpPool pool program
  requireKey escrow (p + Pool.feeEscrow) errPosition
  requireQuoteMint quote
  requireTokenProgram token
  requireTreasury dest quote
  let before ← balance escrow
  let due := claimable (← loadU64 p Pool.treasuryHeld) before
  SolanaM.require (due != 0) errNothingDue
  lower (p + Pool.treasuryHeld) due
  storeU64 p Pool.treasuryPaid ((← loadU64 p Pool.treasuryPaid) + due) -- a lifetime total, which wraps
  let args ← stackAlloc 16
  storeU64 args 0 quote
  storeU64 args 8 due
  transferSigned token escrow dest pool args
  SolanaM.require (before - (← balance escrow) == due) errAccounting

end PerpUpG0004.Wrapper
