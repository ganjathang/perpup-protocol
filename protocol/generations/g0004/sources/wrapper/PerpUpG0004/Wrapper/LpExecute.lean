/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 21 and 22, ExecuteLpRequest and CancelLpRequest, and the delivery both end with.
-/
import PerpUpG0004.Wrapper.LpRecords
import PerpUpG0004.Wrapper.LpFees

open LeanSVM

namespace PerpUpG0004.Wrapper

/-! What the end of a request needs, as words. -/
namespace Way
  abbrev token   : UInt64 := 0
  abbrev pool    : UInt64 := 8
  abbrev owner   : UInt64 := 16
  abbrev request : UInt64 := 24
  abbrev block   : UInt64 := 32
end Way

@[noinline] def payAsset (way : Ptr) (escrow dest mint : AccountView) (amount : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 16
  storeU64 args 0 mint
  storeU64 args 8 amount
  payFromEscrow (← loadU64 way Way.token) escrow dest (← loadU64 way Way.pool) args

/-! The delivery step: what stays owed is known first, `recordEnd` checks and writes every
    counter once, then the transfers run, and `closeEnded` comes after the last of them. A failed
    transfer undoes the counters with everything else. -/

/-- What of `amount` stays owed in the escrow, because the destination cannot take it. -/
@[noinline] def owedTo (way : Ptr) (dest mint : AccountView) (amount : UInt64) : SolanaM UInt64 := do
  if amount == 0 then return 0
  if ← usable dest mint (AccountView.keyPtr (← loadU64 way Way.owner)) then return 0 else return amount

/-- New liabilities, then the pending amount that ends (1448 for each). A request that still owes
    something becomes a receipt. -/
@[noinline] def recordEnd (way : Ptr) (owedQuote owedShares : UInt64) : SolanaM Unit := do
  let p := AccountView.dataPtr (← loadU64 way Way.pool)
  let r := AccountView.dataPtr (← loadU64 way Way.request)
  raise (p + Pool.owedQuote) owedQuote
  raise (p + Pool.owedShares) owedShares
  let amount ← loadU64 r Req.amount
  if (← loadU8 r Req.kind) == 0 then lower (p + Pool.pendingDepositQuote) amount
  else lower (p + Pool.pendingRedeemShares) amount
  if owedQuote != 0 || owedShares != 0 then
    storeU8 r Req.state stateCollectible.toUInt8
    storeU64 r Req.owedQuote owedQuote
    storeU64 r Req.owedShares owedShares

/-- Closes the request, unless it is a receipt now. Every lamport goes to the owner that it records. -/
@[noinline] def closeEnded (way : Ptr) : SolanaM Unit := do
  let request ← loadU64 way Way.request
  if (← loadU8 (AccountView.dataPtr request) Req.state).toUInt64 == statePending then closeRequest request (← loadU64 way Way.owner)

/-- The whole asset goes back out of `escrow`: a quote amount for a deposit, shares for a redemption. -/
@[noinline] def giveAssetBack (way : Ptr) (escrow dest mint : AccountView) : SolanaM Unit := do
  let r := AccountView.dataPtr (← loadU64 way Way.request)
  let amount ← loadU64 r Req.amount
  let owed ← owedTo way dest mint amount
  if (← loadU8 r Req.kind) == 0 then recordEnd way owed 0 else recordEnd way 0 owed
  payAsset way escrow dest mint (amount - owed)
  closeEnded way

/-! ### 21 ExecuteLpRequest: [0 payer S W, 1 to 13 pool block, 14 request W, 15 owner W, 16 owner's quote
    account W, 17 owner's share account W, 18 deposit escrow W, 19 share escrow W]; data 1. Position 15
    may be position 0. -/

abbrev executeAliases : UInt64 := 15

@[noinline] def returnAsset (arr way r : Ptr) : SolanaM Unit := do
  if (← loadU8 r Req.kind) == 0 then giveAssetBack way (← acc arr 18) (← acc arr 16) (← acc arr 10)
  else giveAssetBack way (← acc arr 19) (← acc arr 17) (← acc arr 2)

/-- `cost` of the deposit becomes capital, `minted` shares and the rest of the amount go to the depositor.
    What an account cannot take stays owed in its escrow. -/
@[noinline] def takeDeposit (arr way v : Ptr) (cost minted : UInt64) : SolanaM Unit := do
  let block := arr + 8
  let amount ← loadU64 (← dataAt arr 14) Req.amount
  let escrow ← acc arr 18
  let shareAcc ← acc arr 17
  let shareEscrow ← acc arr 19
  let shareMint ← acc arr 2
  let held ← balance escrow
  let rest := amount - cost
  let owedRest ← owedTo way (← acc arr 16) (← acc arr 10) rest
  let owedShares ← owedTo way shareAcc shareMint minted
  recordEnd way owedRest owedShares
  moveCollateral block escrow 6 cost
  SolanaM.require (held - (← balance escrow) == cost) errAccounting
  SolanaM.require ((← capital (← acc arr 4)) - (← loadU64 v PoolVal.capital) == cost) errAccounting
  changeShares block (if owedShares == 0 then shareAcc else shareEscrow) 7 minted
  SolanaM.require ((← supply shareMint) - (← loadU64 v PoolVal.total) == minted) errAccounting
  payAsset way escrow (← acc arr 16) (← acc arr 10) (rest - owedRest)
  closeEnded way

/-- The outcome is decided from the values before anything moves. -/
@[noinline] def executeDeposit (arr way r v : Ptr) : SolanaM Unit := do
  let amount ← loadU64 r Req.amount
  let total ← loadU64 v PoolVal.total
  let equity ← loadU64 v PoolVal.equity
  let profit ← loadU64 v PoolVal.profit
  let buffer ← loadU64 v PoolVal.buffer
  let base := equity + profit + buffer
  let least ← loadU64 r Req.minOut
  let minted := depositShares amount least total equity profit buffer
  if minted == 0 then returnAsset arr way r
  else
    let cost := depositCost minted base total
    if exitLoss minted cost total equity > (← loadU64 r Req.maxForfeit) then returnAsset arr way r
    else takeDeposit arr way v cost minted

/-- `burned` shares end and the payment leaves the pool; the rest of the shares goes back to the holder.
    What an account cannot take stays owed in its escrow. -/
@[noinline] def redeem (arr way v : Ptr) (pay burned : UInt64) : SolanaM Unit := do
  let block := arr + 8
  let shares ← loadU64 (← dataAt arr 14) Req.amount
  let quoteAcc ← acc arr 16
  let shareAcc ← acc arr 17
  let escrow ← acc arr 18
  let shareEscrow ← acc arr 19
  let shareMint ← acc arr 2
  let rest := shares - burned
  let owed ← owedTo way quoteAcc (← acc arr 10) pay
  let owedRest ← owedTo way shareAcc shareMint rest
  recordEnd way owed owedRest
  changeShares block shareEscrow 8 burned
  SolanaM.require ((← loadU64 v PoolVal.total) - (← supply shareMint) == burned) errAccounting
  payAsset way shareEscrow shareAcc shareMint (rest - owedRest)
  withdraw block v (if owed == 0 then quoteAcc else escrow) pay
  closeEnded way

/-- A redemption in full or nothing of which not all is free. A limit that all shares miss sends them back.
    Otherwise the request stays for a later execution: the call is refused, except to the holder, who gets
    the shares back by executing it. -/
@[noinline] def redemptionWaits (arr way r v : Ptr) : SolanaM Unit := do
  let shares ← loadU64 r Req.amount
  let total ← loadU64 v PoolVal.total
  let equity ← loadU64 v PoolVal.equity
  let gross := shareOf shares equity total
  let pay := gross - exitFee gross shares total
  let forfeit := forfeitOf shares equity (← loadU64 v PoolVal.profit) total
  let missed := redemptionReturns shares shares pay forfeit (← loadU64 r Req.minOut) (← loadU64 r Req.maxForfeit)
    (← loadU8 r Req.flags).toUInt64
  SolanaM.require (missed || (← pubkeyEq (← keyAt arr 0) (r + Req.user))) errNotFree
  returnAsset arr way r

/-- The shares that what is free pays for end, at what a share is worth less the exit fee. -/
@[noinline] def executeRedemption (arr way r v : Ptr) : SolanaM Unit := do
  let shares ← loadU64 r Req.amount
  let total ← loadU64 v PoolVal.total
  let equity ← loadU64 v PoolVal.equity
  let burned := burnedShares shares total equity (← loadU64 v PoolVal.available)
  let gross := shareOf burned equity total
  let pay := gross - exitFee gross burned total
  let forfeit := forfeitOf burned equity (← loadU64 v PoolVal.profit) total
  let flags := (← loadU8 r Req.flags).toUInt64
  if burned < shares && flags &&& flagTakeFree == 0 then redemptionWaits arr way r v
  else if redemptionReturns shares burned pay forfeit (← loadU64 r Req.minOut) (← loadU64 r Req.maxForfeit) flags then returnAsset arr way r
  else redeem arr way v pay burned

@[noinline] def executePriced (arr way r clock : Ptr) : SolanaM Unit := do
  let block := arr + 8
  let v ← stackAlloc PoolVal.block
  let e ← dataAt arr 5
  let kind ← loadU8 r Req.kind
  SolanaM.require (priceQualifies (← loadU64 e Price.postedSlot) (← loadU64 e Price.publishTime) (← loadU64 r Req.requestSlot) (← loadU64 r Req.requestTime)) errNoRound
  checkValuation block clock 0 true
  if kind == 0 then SolanaM.require (!(← overdue (← acc arr 3) (← loadU64 clock 0))) errDepositStale
  refreshPool block 0
  settleFees block (← dataAt arr 1)
  readValues block v
  if kind == 0 then executeDeposit arr way r v else executeRedemption arr way r v

/-- Whether this execution prices the request. The one read of the clock is here, in an
    Active market only: everywhere else the asset goes back without a condition. -/
@[noinline] def pricesRequest (arr r clock : Ptr) : SolanaM Bool := do
  if (← knownMarket (← acc arr 3) (← dataAt arr 1)) != 0 then return false
  readClock clock
  return executesPriced true (ageOf (← loadU64 clock 0) (← loadU64 r Req.requestSlot))

/-- The decision : one of the rows E1 to E5. proofs/LpDecision.lean is about this function. -/
@[inline] def priceOrReturn (arr way r clock : Ptr) : SolanaM Unit := do
  if ← pricesRequest arr r clock then executePriced arr way r clock
  else returnAsset arr way r

@[noinline] def checkExecution (arr program : UInt64) : SolanaM Unit := do
  requireSigned (← acc arr 0)
  requireWritable (← acc arr 0)
  blockWritable (arr + 8)
  requireWritable (← acc arr 14)
  requireWritable (← acc arr 15)
  requireWritable (← acc arr 16)
  requireWritable (← acc arr 17)
  requireWritable (← acc arr 18)
  requireWritable (← acc arr 19)
  let p ← lpPool (← acc arr 1) program
  blockBindings (arr + 8) p program
  requireKey (← acc arr 18) (p + Pool.depositEscrow) errPosition
  requireKey (← acc arr 19) (p + Pool.shareEscrow) errPosition

@[noinline] def executeLpRequest (arr program : UInt64) : SolanaM Unit := do
  checkExecution arr program
  let pool ← acc arr 1
  let request ← acc arr 14
  let r ← lpRequest request pool program
  SolanaM.require ((← loadU8 r Req.state).toUInt64 == statePending) errNotPending
  requireKey (← acc arr 15) (r + Req.user) errRequest
  requireKey (← acc arr 16) (r + Req.quoteAcc) errRequest
  requireKey (← acc arr 17) (r + Req.shareAcc) errRequest
  let way ← stackAlloc Way.block
  storeU64 way Way.token (← acc arr 11)
  storeU64 way Way.pool pool
  storeU64 way Way.owner (← acc arr 15)
  storeU64 way Way.request request
  priceOrReturn arr way r (← stackAlloc 40)

/-! ### 22 CancelLpRequest: [0 caller S, 1 pool W, 2 market, 3 price account, 4 mint reference, 5 request
    W, 6 owner W, 7 escrow of the request's kind W, 8 destination W, 9 mint of the asset, 10 token
    program]; data 1. Position 6 may be position 0. -/

abbrev cancelAliases : UInt64 := 6

@[noinline] def feedRecord (a : AccountView) (size magic : UInt64) : SolanaM Ptr := do
  SolanaM.require (← keyIs (AccountView.ownerPtr a) FEED_PROGRAM_0 FEED_PROGRAM_1 FEED_PROGRAM_2 FEED_PROGRAM_3) errPosition
  SolanaM.require ((← AccountView.dataLen a) == size) errPosition
  let d := AccountView.dataPtr a
  SolanaM.require ((← loadU64 d 0) == magic) errPosition
  return d

/-- Either test of a qualifying round: the round the price account shows, or one that `Publish` could show there. -/
@[noinline] def roundExists (e f r : Ptr) : SolanaM Bool := do
  let slot ← loadU64 r Req.requestSlot
  let time ← loadU64 r Req.requestTime
  if priceQualifies (← loadU64 e Price.postedSlot) (← loadU64 e Price.publishTime) slot time then return true
  let newer := priceQualifies (← loadU64 f Ref.postedSlot) (← loadU64 f Ref.time) slot time
  let biased (unit : UInt8) : UInt64 := (unit ^^^ 0x80).toUInt64
  let shown := showable (← loadU64 f Ref.price) (biased (← loadU8 f Ref.unit)) (biased (← loadU8 e Price.unit))
  return referenceQualifies (← loadU8 f Ref.hasHistory).toUInt64 newer shown

@[noinline] def publicationInterrupted (f clock : Ptr) : SolanaM Bool := do
  return outage (← loadU8 f Ref.hasHistory).toUInt64 (← loadU64 clock 0) (← loadU64 f Ref.postedSlot) (← loadU8 f Ref.armed).toUInt64
    (← loadU64 f Ref.candPostedSlot)

/-- Whether the state permits this cancellation. -/
@[noinline] def checkCancellation (arr r : Ptr) (byOwner : Bool) : SolanaM Unit := do
  if (← knownMarket (← acc arr 2) (← dataAt arr 1)) != 0 then
    let code := cancelCode false false false byOwner false 0
    SolanaM.require (code == 0) code
  else
    let clock ← stackAlloc 40
    readClock clock
    let e ← feedRecord (← acc arr 3) priceSize priceMagic
    let f ← feedRecord (← acc arr 4) referenceSize referenceMagic
    SolanaM.require (← pubkeyEq (f + Ref.mint) ((← dataAt arr 1) + Pool.mint)) errPosition
    let age := ageOf (← loadU64 clock 0) (← loadU64 r Req.requestSlot)
    let interrupted ← publicationInterrupted f clock
    let code := cancelCode true (← roundExists e f r) interrupted byOwner (← limitIsArmed f clock) age
    SolanaM.require (code == 0) code

/-- Escrow and mint of the request's kind (1405). -/
@[noinline] def checkCancelAsset (arr p r : Ptr) : SolanaM Unit := do
  if (← loadU8 r Req.kind) == 0 then
    requireKey (← acc arr 7) (p + Pool.depositEscrow) errPosition
    requireQuoteMint (← acc arr 9)
  else
    requireKey (← acc arr 7) (p + Pool.shareEscrow) errPosition
    requireKey (← acc arr 9) (p + Pool.shareMint) errPosition

@[noinline] def checkCancelAccounts (arr program : UInt64) : SolanaM Ptr := do
  requireSigned (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 5)
  requireWritable (← acc arr 6)
  requireWritable (← acc arr 7)
  requireWritable (← acc arr 8)
  let p ← lpPool (← acc arr 1) program
  requireKey (← acc arr 2) (p + Pool.market) errPosition
  requireKey (← acc arr 3) (p + Pool.feed) errPosition
  requireKey (← acc arr 4) (p + Pool.mintRef) errPosition
  requireTokenProgram (← acc arr 10)
  return p

/-- The owner names any account of theirs that is usable; for anyone else it is the recorded one and
    the delivery rule applies. -/
@[noinline] def returnCancelled (arr way r : Ptr) (byOwner : Bool) : SolanaM Unit := do
  let dest ← acc arr 8
  let mint ← acc arr 9
  if byOwner then SolanaM.require (← usable dest mint (← keyAt arr 0)) errDestination
  else requireKey dest (r + (if (← loadU8 r Req.kind) == 0 then Req.quoteAcc else Req.shareAcc)) errRequest
  giveAssetBack way (← acc arr 7) dest mint

@[noinline] def cancelLpRequest (arr program : UInt64) : SolanaM Unit := do
  let p ← checkCancelAccounts arr program
  let pool ← acc arr 1
  let request ← acc arr 5
  let r ← lpRequest request pool program
  SolanaM.require ((← loadU8 r Req.state).toUInt64 == statePending) errNotPending
  requireKey (← acc arr 6) (r + Req.user) errRequest
  checkCancelAsset arr p r
  let way ← stackAlloc Way.block
  storeU64 way Way.token (← acc arr 10)
  storeU64 way Way.pool pool
  storeU64 way Way.owner (← acc arr 6)
  storeU64 way Way.request request
  let byOwner ← pubkeyEq (← keyAt arr 0) (r + Req.user)
  checkCancellation arr r byOwner
  returnCancelled arr way r byOwner

end PerpUpG0004.Wrapper
