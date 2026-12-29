/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Calls into Core and Token of a pool's share accounting, signed by the pool or by its reward address.
  Data layouts and account order are those of the pinned Core; `block` is the pool block of thirteen
  account words. Core reads the DEX account only, so it is passed read-only.
-/
import PerpUpG0004.Wrapper.LpSupport
import PerpUpG0004.Wrapper.Calls

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

/-! Positions in the pool block. -/
namespace Blk
  abbrev pool      : UInt64 := 0
  abbrev shareMint : UInt64 := 1
  abbrev market    : UInt64 := 2
  abbrev portfolio : UInt64 := 3
  abbrev price     : UInt64 := 4
  abbrev reward    : UInt64 := 5
  abbrev feeEscrow : UInt64 := 6
  abbrev dex       : UInt64 := 7
  abbrev vault     : UInt64 := 8
  abbrev quote     : UInt64 := 9
  abbrev token     : UInt64 := 10
  abbrev core      : UInt64 := 11
  abbrev size      : UInt64 := 96
end Blk

/-- Signer vector of the pool from its stored bump, in the first 144 bytes of a seed block. -/
@[inline] def poolSigns (s : Ptr) (pool : AccountView) : SolanaM Ptr := do
  let p := AccountView.dataPtr pool
  seedStart s poolTag (← loadU8 p Pool.bump) (p + Pool.curve)
  part (s + 32) 2 (p + Pool.epoch) 2
  signerFor s 3

/-- The seven accounts and the data that both collateral calls begin with. -/
@[noinline] def collateralCall (buf block : Ptr) (tokens op amount : UInt64) : SolanaM Unit := do
  entry (buf + 40) (buf + 168) (← acc block Blk.dex) 0 0
  entry (buf + 56) (buf + 224) (← acc block Blk.portfolio) 1 0
  entry (buf + 72) (buf + 280) (← acc block Blk.pool) 0 1
  entry (buf + 88) (buf + 336) tokens 1 0
  entry (buf + 104) (buf + 392) (← acc block Blk.quote) 0 0
  entry (buf + 120) (buf + 448) (← acc block Blk.vault) 1 0
  entry (buf + 136) (buf + 504) (← acc block Blk.token) 0 0
  storeU8 buf 616 op.toUInt8
  storeU64 buf 617 amount

/-- Core DepositCollateral (6) out of `tokens`, or WithdrawCollateral (7) into it, of a pool without a
    position. -/
@[noinline] def moveCollateral (block : Ptr) (tokens op amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 776
  collateralCall buf block tokens op amount
  writeInstruction buf (← keyAt block Blk.core) (buf + 40) 7 (buf + 616) 9
  let seeds ← poolSigns (buf + 632) (← acc block Blk.pool)
  let rc ← sysInvokeSignedC buf (buf + 168) 7 seeds 1
  SolanaM.require (rc == 0) rc

/-- WithdrawCollateral of a pool with a position: Core reads the position's market too. -/
@[noinline] def withdrawPositioned (block : Ptr) (tokens amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 776
  collateralCall buf block tokens 7 amount
  entry (buf + 152) (buf + 560) (← acc block Blk.market) 0 0
  writeInstruction buf (← keyAt block Blk.core) (buf + 40) 8 (buf + 616) 9
  let seeds ← poolSigns (buf + 632) (← acc block Blk.pool)
  let rc ← sysInvokeSignedC buf (buf + 168) 8 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core Refresh (10) of the pool's portfolio with its one market. Anyone may call it. -/
@[noinline] def callRefresh (block : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 400
  entry (buf + 40) (buf + 88) (← acc block Blk.dex) 0 0
  entry (buf + 56) (buf + 144) (← acc block Blk.portfolio) 1 0
  entry (buf + 72) (buf + 200) (← acc block Blk.market) 1 0
  storeU8 buf 256 10
  writeInstruction buf (← keyAt block Blk.core) (buf + 40) 3 (buf + 256) 1
  let rc ← sysInvokeSignedC buf (buf + 88) 3 0 0
  SolanaM.require (rc == 0) rc

/-- Core ClaimResolved (17) for the position in place `place` of the pool portfolio. -/
@[noinline] def claimResolved (block : Ptr) (place : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 272
  entry (buf + 40) (buf + 88) (← acc block Blk.market) 1 0
  entry (buf + 56) (buf + 144) (← acc block Blk.portfolio) 1 0
  storeU8 buf 256 17
  storeU8 buf 257 place.toUInt8
  writeInstruction buf (← keyAt block Blk.core) (buf + 40) 2 (buf + 256) 2
  let rc ← sysInvokeSignedC buf (buf + 88) 2 0 0
  SolanaM.require (rc == 0) rc

/-- The seven accounts and the data of Core's two payouts from a pot of the market: ClaimReward (21)
    and WithdrawBuffer (25). The authority signs. -/
@[noinline] def payoutCall (buf block : Ptr) (auth : AccountView) (op amount : UInt64) : SolanaM Unit := do
  entry (buf + 40) (buf + 168) (← acc block Blk.dex) 0 0
  entry (buf + 56) (buf + 224) (← acc block Blk.market) 1 0
  entry (buf + 72) (buf + 280) auth 0 1
  entry (buf + 88) (buf + 336) (← acc block Blk.feeEscrow) 1 0
  entry (buf + 104) (buf + 392) (← acc block Blk.quote) 0 0
  entry (buf + 120) (buf + 448) (← acc block Blk.vault) 1 0
  entry (buf + 136) (buf + 504) (← acc block Blk.token) 0 0
  storeU8 buf 616 op.toUInt8
  storeU64 buf 617 amount

/-- Core ClaimReward (21) into the fee escrow, signed by the reward recipient's address. -/
@[noinline] def claimReward (block : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 776
  payoutCall buf block (← acc block Blk.reward) 21 amount
  writeInstruction buf (← keyAt block Blk.core) (buf + 40) 7 (buf + 616) 9
  let pool ← acc block Blk.pool
  let s := buf + 632
  seedStart s rewardTag (← loadU8 (AccountView.dataPtr pool) Pool.rewardBump) (AccountView.keyPtr pool)
  let seeds ← signerFor s 2
  let rc ← sysInvokeSignedC buf (buf + 168) 7 seeds 1
  SolanaM.require (rc == 0) rc

/-- Core WithdrawBuffer (25) into the fee escrow, signed by the pool as the buffer's key. Only
    `takeBuffer` calls it: Core itself allows it before a resolution. -/
@[noinline] def withdrawBuffer (block : Ptr) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 776
  payoutCall buf block (← acc block Blk.pool) 25 amount
  writeInstruction buf (← keyAt block Blk.core) (buf + 40) 7 (buf + 616) 9
  let seeds ← poolSigns (buf + 632) (← acc block Blk.pool)
  let rc ← sysInvokeSignedC buf (buf + 168) 7 seeds 1
  SolanaM.require (rc == 0) rc

/-- Token MintTo (7) into, or Burn (8) out of, a share account; the pool is mint authority and owner
    of the share escrow. The two calls name mint and account in opposite order. -/
@[noinline] def changeShares (block : Ptr) (tokens op amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 416
  let pool ← acc block Blk.pool
  let mint ← acc block Blk.shareMint
  entry (buf + 40) (buf + 88) (if op == 7 then mint else tokens) 1 0
  entry (buf + 56) (buf + 144) (if op == 7 then tokens else mint) 1 0
  entry (buf + 72) (buf + 200) pool 0 1
  storeU8 buf 256 op.toUInt8
  storeU64 buf 257 amount
  writeInstruction buf (← keyAt block Blk.token) (buf + 40) 3 (buf + 256) 9
  let seeds ← poolSigns (buf + 272) pool
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

/-! ### 25 RefreshIfStale: [0 market W, 1 Core, 2 adapter state, 3 adapter program, 4 the adapter's price key];
    data 1. A trade that may add to the pool wants the mark of its own slot, and Core takes one mark a slot: who
    signs cannot know whether somebody else was first. Returns at once if the market's mark is of this slot, else it
    is the Adapter's Crank of the recorded round. It gives no signature away, so anybody could call the same. -/

@[noinline] def refreshIfStale (arr : Ptr) : SolanaM Unit := do
  let market ← acc arr 0
  SolanaM.require (← keyIs (AccountView.ownerPtr market) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3) errPosition
  SolanaM.require ((← AccountView.dataLen market) == marketSize) errPosition
  SolanaM.require (← keyIs (← keyAt arr 3) ADAPTER_PROGRAM_0 ADAPTER_PROGRAM_1 ADAPTER_PROGRAM_2 ADAPTER_PROGRAM_3) errPosition
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  if (← loadU64 (AccountView.dataPtr market) Mkt.lastOracleSlot) == (← loadU64 clock 0) then return ()
  let buf ← stackAlloc 512
  entry (buf + 40) (buf + 104) (← acc arr 2) 0 0
  entry (buf + 56) (buf + 160) market 1 0
  entry (buf + 72) (buf + 216) (← acc arr 4) 0 0
  entry (buf + 88) (buf + 272) (← acc arr 1) 0 0
  storeU8 buf 336 1
  writeInstruction buf (← keyAt arr 3) (buf + 40) 4 (buf + 336) 1
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc

end PerpUpG0004.Wrapper
