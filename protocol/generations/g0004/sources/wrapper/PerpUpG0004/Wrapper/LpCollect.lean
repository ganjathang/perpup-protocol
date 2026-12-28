/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcode 23, CollectRequest. It pays what an escrow already holds and reads neither a price nor an account
  of Core.
-/
import PerpUpG0004.Wrapper.LpRecords

open LeanSVM

namespace PerpUpG0004.Wrapper

/-! ### 23 CollectRequest: [0 owner S W, 1 pool W, 2 request W, 3 deposit escrow W, 4 share escrow W,
    5 quote destination W, 6 share destination W, 7 quote mint, 8 share mint, 9 token program]; data 1.
    Position 5 may be position 7, and 6 may be 8, for a component that is not owed. -/

abbrev collectAliases : UInt64 := 0x06080507

@[noinline] def collectAccounts (arr p : Ptr) : SolanaM Unit := do
  requireKey (← acc arr 3) (p + Pool.depositEscrow) errPosition
  requireKey (← acc arr 4) (p + Pool.shareEscrow) errPosition
  requireQuoteMint (← acc arr 7)
  requireKey (← acc arr 8) (p + Pool.shareMint) errPosition
  requireTokenProgram (← acc arr 9)

/-- A mint in place of a destination need not be writable. -/
@[noinline] def requireDestinationWritable (dest mint : AccountView) : SolanaM Unit := do
  if dest != mint then requireWritable dest

/-- One component of a receipt and the account it goes to, or the mint when nothing is owed. -/
@[noinline] def checkComponent (dest mint : AccountView) (owner : Ptr) (owed : UInt64) : SolanaM Unit := do
  if dest == mint then SolanaM.require (owed == 0) errMintInPlace
  else if owed == 0 then SolanaM.require (← holdsMint dest mint) errDestination
  else SolanaM.require (← usable dest mint owner) errDestination

@[noinline] def payComponent (arr : Ptr) (escrow dest mint amount : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 16
  storeU64 args 0 mint
  storeU64 args 8 amount
  payFromEscrow (← acc arr 9) escrow dest (← acc arr 1) args

@[noinline] def collectRequest (arr program : Ptr) : SolanaM Unit := do
  let owner ← acc arr 0
  let pool ← acc arr 1
  let request ← acc arr 2
  requireSigned owner
  requireWritable owner
  requireWritable pool
  requireWritable request
  requireWritable (← acc arr 3)
  requireWritable (← acc arr 4)
  requireDestinationWritable (← acc arr 5) (← acc arr 7)
  requireDestinationWritable (← acc arr 6) (← acc arr 8)
  let p ← lpPool pool program
  collectAccounts arr p
  let r ← lpRequest request pool program
  SolanaM.require ((← loadU8 r Req.state).toUInt64 == stateCollectible) errNotCollectible
  requireKey owner (r + Req.user) errNotOwner
  let quote ← loadU64 r Req.owedQuote
  let shares ← loadU64 r Req.owedShares
  checkComponent (← acc arr 5) (← acc arr 7) (AccountView.keyPtr owner) quote
  checkComponent (← acc arr 6) (← acc arr 8) (AccountView.keyPtr owner) shares
  lower (p + Pool.owedQuote) quote
  lower (p + Pool.owedShares) shares
  payComponent arr (← acc arr 3) (← acc arr 5) (← acc arr 7) quote
  payComponent arr (← acc arr 4) (← acc arr 6) (← acc arr 8) shares
  closeRequest request owner

end PerpUpG0004.Wrapper
