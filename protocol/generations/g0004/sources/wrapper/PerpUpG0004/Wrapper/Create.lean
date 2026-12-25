/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Addresses, funding and creation of the nine accounts a graduation creates; the reserved market is
  the tenth and exists already. Every address and every funding is checked before the first creation.
-/
import PerpUpG0004.Wrapper.Support

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

/-! Accounts of Graduate: 0 payer S W, 1 pool W, 2 system, 3 token program, 4 Core, 5 Adapter
    program, 6 matcher program, 7 quote mint, 8 reserve receiver W, 9 share mint W, 10 DEX, 11 vault W,
    12 reserved market W, 13 price-key address, 14 adapter state W, 15 portfolio W, 16 matcher context
    W, 17 release escrow W, 18 price account, 19 fee escrow W, 20 config, 21 deposit escrow W,
    22 share escrow W, 23 Curve program, 24 curve W, 25 curve escrow W, 26 curve fee escrow W,
    27 release, 28 instructions sysvar, 29 mint reference. -/

/-- `target` stands at `[tag, pool, bump]` and is unused; the bump is byte `bump` of the data. -/
@[noinline] def checkOwned (ctx : Ptr) (target : AccountView) (tag : UInt32) (bump : UInt64) : SolanaM Unit := do
  let pool ← keyAt (← loadU64 ctx Ctx.list) 1
  let packed := packTag tag (← loadU8 ((← loadU64 ctx Ctx.data) + bump) 0)
  SolanaM.require ((← addressDiff packed pool (← loadU64 ctx Ctx.program) (AccountView.keyPtr target)) == 0) errAddress
  SolanaM.require (← absent target) errAddress

/-- 0 iff `target` is at `[tag, pool, number]` with the bump at byte `bump` of the data. -/
@[noinline] def numberedDiff (ctx : Ptr) (target : AccountView) (tag : UInt32) (bump : UInt64) : SolanaM UInt64 := do
  let s ← stackAlloc seedBlock
  numberedSeeds s ctx tag bump
  seedsDiff s 3 (← loadU64 ctx Ctx.program) (AccountView.keyPtr target)

@[noinline] def checkPool (ctx : Ptr) (pool : AccountView) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  poolSeeds s ctx
  SolanaM.require ((← seedsDiff s 3 (← loadU64 ctx Ctx.program) (AccountView.keyPtr pool)) == 0) errAddress
  SolanaM.require (← absent pool) errAddress

@[noinline] def checkMatcher (ctx : Ptr) (target : AccountView) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  matcherSeeds s ctx
  SolanaM.require ((← seedsDiff s 3 (← loadU64 ctx Ctx.program) (AccountView.keyPtr target)) == 0) errAddress
  SolanaM.require (← absent target) errAddress

/-- The reward recipient is no account of the instruction: the reserved market has to hold it. -/
@[noinline] def deriveReward (ctx : Ptr) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  seedStart s rewardTag (← loadU8 (← loadU64 ctx Ctx.data) Bump.reward) (← keyAt (← loadU64 ctx Ctx.list) 1)
  let _ ← seedsDiff s 2 (← loadU64 ctx Ctx.program) (s + 144)
  pubkeyCopy (ctx + Ctx.reward) (s + 144)

@[noinline] def checkAddresses (ctx : Ptr) : SolanaM Unit := do
  let arr ← loadU64 ctx Ctx.list
  checkPool ctx (← acc arr 1)
  checkOwned ctx (← acc arr 8) reserveTag Bump.reserve
  SolanaM.require ((← numberedDiff ctx (← acc arr 12) marketTag Bump.market) == 0) errAddress
  SolanaM.require ((← numberedDiff ctx (← acc arr 14) adapterTag Bump.adapter) == 0) errAddress
  SolanaM.require (← absent (← acc arr 14)) errAddress
  let oracle := packTag oracleTag (← loadU8 (← loadU64 ctx Ctx.data) Bump.oracle)
  SolanaM.require ((← addressDiff oracle (← keyAt arr 14) (← keyAt arr 5) (← keyAt arr 13)) == 0) errAddress
  deriveReward ctx
  checkOwned ctx (← acc arr 15) portfolioTag Bump.portfolio
  checkMatcher ctx (← acc arr 16)
  checkOwned ctx (← acc arr 21) depositEscrowTag Bump.depositEscrow
  checkOwned ctx (← acc arr 22) shareEscrowTag Bump.shareEscrow
  checkOwned ctx (← acc arr 17) releaseEscrowTag Bump.releaseEscrow
  checkOwned ctx (← acc arr 19) feeEscrowTag Bump.feeEscrow

@[noinline] def checkTokenFunding (data : Ptr) (target : AccountView) : SolanaM Unit :=
  checkFunding data target tokenSize

@[noinline] def checkFundings (arr data : Ptr) : SolanaM Unit := do
  checkFunding data (← acc arr 1) poolSize
  checkTokenFunding data (← acc arr 8)
  checkFunding data (← acc arr 14) adapterSize
  checkFunding data (← acc arr 15) portfolioSize
  checkFunding data (← acc arr 16) matcherSize
  checkTokenFunding data (← acc arr 21)
  checkTokenFunding data (← acc arr 22)
  checkTokenFunding data (← acc arr 17)
  checkTokenFunding data (← acc arr 19)

/-- Signer vector of `[tag, pool, bump]`; the bump is byte `bump` of the data. -/
@[inline] def ownedSigner (s ctx : Ptr) (tag : UInt32) (bump : UInt64) : SolanaM Ptr := do
  seedStart s tag (← loadU8 ((← loadU64 ctx Ctx.data) + bump) 0) (← keyAt (← loadU64 ctx Ctx.list) 1)
  signerFor s 2

/-! One function per account: the certified creation needs a literal size. -/

@[noinline] def createPool (ctx : Ptr) (target : AccountView) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  createSigned ctx target poolSize (← loadU64 ctx Ctx.program) (← poolSigner s ctx)

@[noinline] def createAdapter (ctx : Ptr) (target : AccountView) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  let program ← keyAt (← loadU64 ctx Ctx.list) 5
  numberedSeeds s ctx adapterTag Bump.adapter
  createSigned ctx target adapterSize program (← signerFor s 3)

@[noinline] def createPortfolio (ctx : Ptr) (target : AccountView) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  let core ← keyAt (← loadU64 ctx Ctx.list) 4
  createSigned ctx target portfolioSize core (← ownedSigner s ctx portfolioTag Bump.portfolio)

@[noinline] def createMatcher (ctx : Ptr) (target : AccountView) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  let program ← keyAt (← loadU64 ctx Ctx.list) 6
  matcherSeeds s ctx
  createSigned ctx target matcherSize program (← signerFor s 3)

/-- Token account of `mint` at `[tag, pool, bump]` with the pool as token authority. -/
@[noinline] def createToken (ctx : Ptr) (target mint : AccountView) (tag : UInt32) (bump : UInt64) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  let arr ← loadU64 ctx Ctx.list
  let token ← acc arr 3
  createSigned ctx target tokenSize (AccountView.keyPtr token) (← ownedSigner s ctx tag bump)
  tokenInitializeAccount3 token target mint (← keyAt arr 1)

@[noinline] def createAccounts (ctx : Ptr) : SolanaM Unit := do
  let arr ← loadU64 ctx Ctx.list
  let quote ← acc arr 7
  createPool ctx (← acc arr 1)
  createAdapter ctx (← acc arr 14)
  createPortfolio ctx (← acc arr 15)
  createMatcher ctx (← acc arr 16)
  createToken ctx (← acc arr 8) quote reserveTag Bump.reserve
  createToken ctx (← acc arr 21) quote depositEscrowTag Bump.depositEscrow
  createToken ctx (← acc arr 22) (← acc arr 9) shareEscrowTag Bump.shareEscrow
  createToken ctx (← acc arr 17) quote releaseEscrowTag Bump.releaseEscrow
  createToken ctx (← acc arr 19) quote feeEscrowTag Bump.feeEscrow

end PerpUpG0004.Wrapper
