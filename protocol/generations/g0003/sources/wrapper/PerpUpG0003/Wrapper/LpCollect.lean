/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 23 and 14, CollectRequest and CollectLocked (INTERFACE.md sections 11.4, 11.5 and 11.10).
  Both pay what an escrow already holds. They read neither a price nor an account of Core.
-/
import PerpUpG0003.Wrapper.LpRecords

open LeanSVM

namespace PerpUpG0003.Wrapper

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

/-! ### 14 CollectLocked: [0 holder S W, 1 pool W, 2 lot W, 3 epoch end, 4 release escrow W, 5 holder's
    quote account W, 6 quote mint, 7 token program]; data 1. -/

/-- The lot records shares of this holder in this pool (1439). A reservation is refused before
    anything else is read from it. -/
@[noinline] def recordedLot (lot pool holder : AccountView) (program : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lot) program) errLot
  SolanaM.require ((← AccountView.dataLen lot) == lotSize) errLot
  let d := AccountView.dataPtr lot
  SolanaM.require ((← loadU64 d 0) == lotMagic) errLot
  SolanaM.require ((← loadU64 d Lot.lock) != 0) errLot
  requireKey pool (d + Lot.pool) errLot
  requireKey holder (d + Lot.holder) errLot
  let s ← stackAlloc recordBlock
  lotSeeds s (d + Lot.pool) (d + Lot.holder) (← loadU32 d Lot.number)
  requireStored s 4 program lot errLot
  return d

/-- The record of a settled epoch (1449). -/
@[noinline] def settledEpoch (epochEnd pool : AccountView) (program : Ptr) (epoch : UInt64) : SolanaM Ptr := do
  let s ← stackAlloc recordBlock
  epochEndSeeds s (AccountView.keyPtr pool) epoch
  let _ ← canonicalBump s 3 program epochEnd errEpochEnd
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr epochEnd) program) errEpochEnd
  SolanaM.require ((← AccountView.dataLen epochEnd) == epochEndSize) errEpochEnd
  let e := AccountView.dataPtr epochEnd
  SolanaM.require ((← loadU64 e 0) == epochEndMagic && (← loadU64 e End.epoch) == epoch) errEpochEnd
  return e

/-- The part of the lot, which lies inside its epoch (1439). -/
@[noinline] def lotDue (d e : Ptr) : SolanaM UInt64 := do
  let start ← loadU64 d Lot.start
  let lock ← loadU64 d Lot.lock
  let total ← loadU64 e End.shares
  SolanaM.require (lotInside start lock total) errLot
  return lotPayment start lock total (← loadU64 e End.payment)

@[noinline] def collectLocked (arr program : Ptr) : SolanaM Unit := do
  let holder ← acc arr 0
  let pool ← acc arr 1
  let lot ← acc arr 2
  let escrow ← acc arr 4
  let dest ← acc arr 5
  let quote ← acc arr 6
  requireSigned holder
  requireWritable holder
  requireWritable pool
  requireWritable lot
  requireWritable escrow
  requireWritable dest
  let p ← lpPool pool program
  requireKey escrow (p + Pool.releaseEscrow) errPosition
  requireQuoteMint quote
  requireTokenProgram (← acc arr 7)
  let d ← recordedLot lot pool holder program
  SolanaM.require ((← loadU8 d Lot.used) == 0) errLotUsed
  SolanaM.require (← usable dest quote (AccountView.keyPtr holder)) errDestination
  let due ← lotDue d (← settledEpoch (← acc arr 3) pool program (← loadU64 d Lot.epoch))
  lower (p + Pool.settledUnpaid) due
  let before ← balance escrow
  let args ← stackAlloc 16
  storeU64 args 0 quote
  storeU64 args 8 due
  payFromEscrow (← acc arr 7) escrow dest pool args
  SolanaM.require ((← balance escrow) == before - due) errAccounting
  closeLot lot holder

end PerpUpG0003.Wrapper
