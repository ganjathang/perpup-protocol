/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Fee settlement, steps F1 to F6 of INTERFACE.md section 11.10, and opcodes 9 and 10, SettleFees and
  ClaimFees. Every instruction that settles fees runs all six steps through `settleFees`.

  Whatever Core sweeps beyond the returned buffer (a donated remainder, rounding dust, orphan
  insurance) counts as fee income. `returnedBuffer` and `splitReward` decide it.
-/
import PerpUpG0003.Wrapper.LpMarket

open LeanSVM

namespace PerpUpG0003.Wrapper

/-- F2: the market pays its reward to the pool's recipient, and the fee escrow is a quote account under
    the pool's authority (1445). A frozen escrow is left to the transfer that meets it. -/
@[noinline] def checkFeeAccounts (block : Ptr) : SolanaM Unit := do
  let m ← dataAt block Blk.market
  SolanaM.require (← pubkeyEq (m + Mkt.rewardRecipient) (← keyAt block Blk.reward)) errFeeAccounts
  SolanaM.require (← tokensOf (← acc block Blk.feeEscrow) (← acc block Blk.quote) (← keyAt block Blk.pool)) errFeeAccounts

/-- F3: the whole accrued reward moves into the fee escrow. -/
@[noinline] def collectReward (block : Ptr) (reward : UInt64) : SolanaM Unit := do
  if reward == 0 then return ()
  let m ← dataAt block Blk.market
  let escrow ← acc block Blk.feeEscrow
  let before ← balance escrow
  claimReward block reward
  SolanaM.require ((← balance escrow) - before == reward && (← loadU64 m Mkt.reward) == 0) errAccounting

/-- F4: the first settlement that finds the market swept records the returned buffer, once. An amount
    above the reward of this call is broken accounting: it is recorded as zero, with a flag that
    changes no payout. -/
@[noinline] def returnedBuffer (block p : Ptr) (reward : UInt64) : SolanaM UInt64 := do
  if (← loadU8 p Pool.bufferRecorded) != 0 then return 0
  let market ← acc block Blk.market
  if !(← marketSwept market) then return 0
  let seed ← loadU64 p Pool.bufferSeed
  let paid ← loadU64 (AccountView.dataPtr market) Mkt.badDebtPaid
  let left := if paid > seed then 0 else seed - paid
  let returned := if left > reward then 0 else left
  if left > reward then storeU8 p Pool.bufferInconsistent 1
  storeU64 p Pool.bufferReturned returned
  storeU8 p Pool.bufferRecorded 1
  return returned

/-- F5: the LP part of the fee income and the returned buffer become pool capital. -/
@[noinline] def splitReward (block p : Ptr) (reward returned : UInt64) : SolanaM Unit := do
  let income := reward - returned
  let carry ← loadU64 p Pool.feeCarry
  let deposit := lpFee income carry + returned
  if deposit != 0 then
    let escrow ← acc block Blk.feeEscrow
    let portfolio ← acc block Blk.portfolio
    let held ← balance escrow
    let before ← capital portfolio
    moveCollateral block escrow 6 deposit
    SolanaM.require (held - (← balance escrow) == deposit && (← capital portfolio) - before == deposit) errAccounting
  storeU64 p Pool.feeCarry (nextCarry income carry)

/-- F6: `treasuryHeld` is checked (1448), the lifetime total wraps. -/
@[noinline] def creditTreasury (p : Ptr) (amount : UInt64) : SolanaM Unit := do
  raise (p + Pool.treasuryHeld) amount
  storeU64 p Pool.treasuryAccrued ((← loadU64 p Pool.treasuryAccrued) + amount)

/-- The accrued reward is known before it is claimed, so every step that only computes or records runs
    before the claim, and a counter that does not fit is refused before a token moves. -/
@[noinline] def settleFees (block p : Ptr) : SolanaM Unit := do
  if (← knownMarket (← acc block Blk.market)) == marketGone then -- F1
    -- Core closes a market only with a zero reward, so nothing was swept into one.
    if (← loadU8 p Pool.bufferRecorded) == 0 then
      storeU64 p Pool.bufferReturned 0
      storeU8 p Pool.bufferRecorded 1
  else
    checkFeeAccounts block
    let reward ← loadU64 (← dataAt block Blk.market) Mkt.reward
    let returned ← returnedBuffer block p reward
    creditTreasury p (treasuryFee (reward - returned) (← loadU64 p Pool.feeCarry))
    collectReward block reward
    splitReward block p reward returned

/-- [0 pool W, 1 market W, 2 pool portfolio W, 3 reward recipient, 4 fee escrow W, 5 DEX W, 6 vault W,
    7 quote mint, 8 token program, 9 Core]; data 1. Its accounts are the pool block without the share
    mint, the price account and the mint reference. -/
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
  requireWritable (← acc arr 5)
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

end PerpUpG0003.Wrapper
