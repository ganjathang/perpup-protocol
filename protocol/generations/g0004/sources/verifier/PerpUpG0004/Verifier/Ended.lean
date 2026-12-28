/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 3 and 4: the assertions the Register asks before it records a market as resolved and as emptied.
-/
import PerpUpG0004.Verifier.Release
import PerpUpG0004.Verifier.Pool

open LeanSVM

namespace PerpUpG0004.Verifier

/-- `m` is the instance the pool `l` graduated into, in the DEX of the release `r`. Core can close a market
    and another can be reserved at its address. -/
@[noinline] def samePoolMarket (m r l : Ptr) : SolanaM Bool := do
  if !(← pubkeyEq (m + Mkt.dex) (r + Rel.preState)) then return false
  return (← loadU64 m Mkt.marketId) == (← loadU64 l Pool.marketId)

/-- The pool's market ended: not Core's account any more, closed by Core, another instance, or resolved. -/
@[noinline] def requireTerminal (market : AccountView) (r l : Ptr) : SolanaM Unit := do
  let core := r + Rel.core
  if (← pubkeyEq (AccountView.ownerPtr market) core) then
    let len ← AccountView.dataLen market
    SolanaM.require (len >= 4) errNotResolved
    let m := AccountView.dataPtr market
    let magic ← loadU32 m 0
    if magic == closedMagic then return ()
    SolanaM.require (magic == marketMagic && len == marketSize) errNotResolved
    if !(← samePoolMarket m r l) then return ()
    SolanaM.require ((← loadU8 m Mkt.status) == 2) errNotResolved
  else return ()

/-- [0 release, 1 market, 2 pool]; data [3]. -/
@[noinline] def assertResolved (arr program : Ptr) : SolanaM Unit := do
  let r ← releaseRecord (← acc arr 0) program
  let l ← poolRecord (← acc arr 2) (r + Rel.wrapper)
  requireSame (l + Pool.market) (← keyAt arr 1) errPoolMarket
  requireSame (l + Pool.release) (← keyAt arr 0) errPoolRelease
  requireTerminal (← acc arr 1) r l

/-- No share of the pool exists and none can come back: none in circulation or escrow, none locked,
    none waiting for a redemption, none owed. Deposits that wait and quote that is owed do not count. -/
@[noinline] def checkNoShares (mint : AccountView) (l : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr mint) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3) errShareMint
  SolanaM.require ((← AccountView.dataLen mint) == mintSize) errShareMint
  let s := AccountView.dataPtr mint
  SolanaM.require ((← loadU8 s Mnt.initialized) == 1) errShareMint
  SolanaM.require ((← loadU64 s Mnt.supply) == 0) errShareSupply
  SolanaM.require ((← loadU64 l Pool.lockedShares) == 0) errLockedShares
  SolanaM.require ((← loadU64 l Pool.pendingRedeem) == 0) errPendingShares
  SolanaM.require ((← loadU64 l Pool.owedShares) == 0) errOwedShares

/-- [0 release, 1 market, 2 pool, 3 share mint]; data [4]. The state of the market is not read. -/
@[noinline] def assertEmptied (arr program : Ptr) : SolanaM Unit := do
  let r ← releaseRecord (← acc arr 0) program
  let l ← poolRecord (← acc arr 2) (r + Rel.wrapper)
  requireSame (l + Pool.market) (← keyAt arr 1) errPoolMarket
  requireSame (l + Pool.release) (← keyAt arr 0) errPoolRelease
  requireSame (l + Pool.shareMint) (← keyAt arr 3) errPoolShareMint
  checkNoShares (← acc arr 3) l

end PerpUpG0004.Verifier
