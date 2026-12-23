/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Opcodes 12 and 16, RequestDeposit and RequestRedeem (INTERFACE.md sections 11.1, 11.2 and 11.10). The
  asset moves into the escrow of its kind and the request records what its owner agreed to.
-/
import PerpUpG0003.Wrapper.LpRecords

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Wrapper

/-! What a request is made of, as words. Accounts: user @0, pool @8, request @16, quote account @24,
    share account @32, system program @40. Then program @48, amount @56, minOut @64, nonce @72, kind
    @80, flags @88, lot number @96, maxForfeit @104, funding target @112, bump @120, slot @128 and time
    @136 of the request. -/
namespace Ask
  abbrev user       : UInt64 := 0
  abbrev pool       : UInt64 := 8
  abbrev request    : UInt64 := 16
  abbrev quoteAcc   : UInt64 := 24
  abbrev shareAcc   : UInt64 := 32
  abbrev system     : UInt64 := 40
  abbrev program    : UInt64 := 48
  abbrev amount     : UInt64 := 56
  abbrev minOut     : UInt64 := 64
  abbrev nonce      : UInt64 := 72
  abbrev kind       : UInt64 := 80
  abbrev flags      : UInt64 := 88
  abbrev lot        : UInt64 := 96
  abbrev maxForfeit : UInt64 := 104
  abbrev fund       : UInt64 := 112
  abbrev bump       : UInt64 := 120
  abbrev slot       : UInt64 := 128
  abbrev time       : UInt64 := 136
  abbrev block      : UInt64 := 144
end Ask

/-- The request's canonical address (1420), which nothing occupies (1423). -/
@[noinline] def checkNewRequest (ask : Ptr) : SolanaM Unit := do
  let s ← stackAlloc recordBlock
  let request ← loadU64 ask Ask.request
  requestSeeds s (AccountView.keyPtr (← loadU64 ask Ask.pool)) (AccountView.keyPtr (← loadU64 ask Ask.user)) (← loadU32 ask Ask.nonce)
  let bump ← canonicalBump s 4 (← loadU64 ask Ask.program) request errRequest
  SolanaM.require (← absent request) errNonceUsed
  storeU64 ask Ask.bump bump.toUInt64

@[noinline] def createRequest (ask : Ptr) : SolanaM Unit := do
  let s ← stackAlloc recordBlock
  let user ← loadU64 ask Ask.user
  let request ← loadU64 ask Ask.request
  let system ← loadU64 ask Ask.system
  requestSeeds s (AccountView.keyPtr (← loadU64 ask Ask.pool)) (AccountView.keyPtr user) (← loadU32 ask Ask.nonce)
  let seeds ← recordSigner s 4 (← loadU64 ask Ask.bump).toUInt8
  createRecord user system request (← loadU64 ask Ask.program) (← loadU64 ask Ask.fund) requestSize seeds

/-- The new account is zero, so it is pending and owes nothing. -/
@[noinline] def writeRequest (ask : Ptr) : SolanaM Unit := do
  let r := AccountView.dataPtr (← loadU64 ask Ask.request)
  storeU64 r 0 requestMagic
  storeU8 r Req.bump (← loadU64 ask Ask.bump).toUInt8
  storeU8 r Req.kind (← loadU64 ask Ask.kind).toUInt8
  storeU8 r Req.flags (← loadU64 ask Ask.flags).toUInt8
  storeU32 r Req.nonce (← loadU32 ask Ask.nonce)
  pubkeyCopy (r + Req.pool) (AccountView.keyPtr (← loadU64 ask Ask.pool))
  pubkeyCopy (r + Req.user) (AccountView.keyPtr (← loadU64 ask Ask.user))
  pubkeyCopy (r + Req.quoteAcc) (AccountView.keyPtr (← loadU64 ask Ask.quoteAcc))
  pubkeyCopy (r + Req.shareAcc) (AccountView.keyPtr (← loadU64 ask Ask.shareAcc))
  storeU64 r Req.amount (← loadU64 ask Ask.amount)
  storeU64 r Req.minOut (← loadU64 ask Ask.minOut)
  storeU64 r Req.requestSlot (← loadU64 ask Ask.slot)
  storeU64 r Req.requestTime (← loadU64 ask Ask.time)
  storeU32 r Req.lockLot (← loadU32 ask Ask.lot)
  storeU64 r Req.maxForfeit (← loadU64 ask Ask.maxForfeit)

@[noinline] def askTime (ask : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  readClock clock
  storeU64 ask Ask.slot (← loadU64 clock 0)
  storeU64 ask Ask.time (← loadU64 clock 32)

/-- Fields both kinds take from the same places: positions 0, 1 and 4, amount and minimum output;
    and the clock. -/
@[inline] def startAsk (ask arr data program : Ptr) : SolanaM Unit := do
  askTime ask
  storeU64 ask Ask.user (← acc arr 0)
  storeU64 ask Ask.pool (← acc arr 1)
  storeU64 ask Ask.request (← acc arr 4)
  storeU64 ask Ask.program program
  storeU64 ask Ask.amount (← loadU64 data 1)
  storeU64 ask Ask.minOut (← loadU64 data 9)

/-- Signature and writable positions; both kinds have the same ones here. -/
@[noinline] def checkAsker (arr : Ptr) : SolanaM Unit := do
  requireSigned (← acc arr 0)
  requireWritable (← acc arr 0)
  requireWritable (← acc arr 1)
  requireWritable (← acc arr 3)
  requireWritable (← acc arr 4)
  requireWritable (← acc arr 5)

/-! ### 12 RequestDeposit: [0 user S W, 1 pool W, 2 market, 3 deposit escrow W, 4 request W, 5 user's
    quote account W, 6 user's share account, 7 share mint, 8 quote mint, 9 token program, 10 system];
    data 29: amount @1, minOut @9, nonce @17, fund @21. -/

@[noinline] def checkDeposit (arr data p : Ptr) : SolanaM Unit := do
  let market ← acc arr 2
  let user ← keyAt arr 0
  requireKey market (p + Pool.market) errPosition
  requireKey (← acc arr 3) (p + Pool.depositEscrow) errPosition
  requireKey (← acc arr 7) (p + Pool.shareMint) errPosition
  requireQuoteMint (← acc arr 8)
  requireTokenProgram (← acc arr 9)
  requireSystem (← acc arr 10)
  SolanaM.require ((← loadU64 data 1) != 0) errZeroAmount
  SolanaM.require ((← marketStatus market) == 0) errNotActive
  SolanaM.require (← tokensOf (← acc arr 5) (← acc arr 8) user) errTokenAccount
  SolanaM.require (← tokensOf (← acc arr 6) (← acc arr 7) user) errTokenAccount
  SolanaM.require (← undelegated (← acc arr 6)) errDelegated

@[noinline] def requestDeposit (arr data program : Ptr) : SolanaM Unit := do
  checkAsker arr
  let p ← lpPool (← acc arr 1) program
  checkDeposit arr data p
  let ask ← stackAlloc Ask.block
  startAsk ask arr data program
  storeU64 ask Ask.quoteAcc (← acc arr 5)
  storeU64 ask Ask.shareAcc (← acc arr 6)
  storeU64 ask Ask.system (← acc arr 10)
  storeU64 ask Ask.nonce (← loadU32 data 17).toUInt64
  storeU64 ask Ask.kind kindDeposit
  storeU64 ask Ask.flags 0
  storeU64 ask Ask.lot 0
  storeU64 ask Ask.maxForfeit 0
  storeU64 ask Ask.fund (← loadU64 data 21)
  checkNewRequest ask
  let amount ← loadU64 data 1
  raise (p + Pool.pendingDepositQuote) amount
  requireFunded (← acc arr 4) (← loadU64 data 21)
  createRequest ask
  tokenTransferChecked (← acc arr 9) (← acc arr 5) (← acc arr 8) (← acc arr 3) (← acc arr 0) amount 6
  writeRequest ask

/-! ### 16 RequestRedeem: [0 user S W, 1 pool W, 2 market, 3 share escrow W, 4 request W, 5 user's share
    account W, 6 user's quote account, 7 share mint, 8 token program, 9 system, 10 lot W]; data 50:
    shares @1, minOut @9, flags @17, lot number @18, nonce @22, maxForfeit @26, rentBase @34,
    rentPerByte @42. With flag bit 2 there is no position 10. -/

@[noinline] def checkRedeem (arr data p : Ptr) : SolanaM Unit := do
  let market ← acc arr 2
  let user ← keyAt arr 0
  requireKey market (p + Pool.market) errPosition
  requireKey (← acc arr 3) (p + Pool.shareEscrow) errPosition
  requireKey (← acc arr 7) (p + Pool.shareMint) errPosition
  requireTokenProgram (← acc arr 8)
  requireSystem (← acc arr 9)
  SolanaM.require ((← loadU64 data 1) != 0) errZeroAmount
  SolanaM.require ((← marketStatus market) == 0) errNotActive
  SolanaM.require (← tokensOf (← acc arr 5) (← acc arr 7) user) errTokenAccount
  SolanaM.require (← undelegated (← acc arr 5)) errDelegated
  SolanaM.require (← quoteAccountOf (← acc arr 6) user) errTokenAccount

/-- The canonical address of the lot of this number, which nothing occupies (1436). -/
@[noinline] def checkNewLot (ask : Ptr) (lot : AccountView) : SolanaM UInt8 := do
  let s ← stackAlloc recordBlock
  lotSeeds s (AccountView.keyPtr (← loadU64 ask Ask.pool)) (AccountView.keyPtr (← loadU64 ask Ask.user)) (← loadU32 ask Ask.lot)
  let bump ← canonicalBump s 4 (← loadU64 ask Ask.program) lot errLotAddress
  SolanaM.require (← absent lot) errLotAddress
  return bump

/-- A lot that is reserved for this request: no shares yet, and the nonce in the place of `start`. -/
@[noinline] def reserveLot (ask p : Ptr) (lot : AccountView) (fund : UInt64) (bump : UInt8) : SolanaM Unit := do
  let s ← stackAlloc recordBlock
  let user ← loadU64 ask Ask.user
  let system ← loadU64 ask Ask.system
  let program ← loadU64 ask Ask.program
  -- Provisional: nothing reads it while `lock` is zero, and `lockShares` writes it again.
  let epoch ← loadU64 p Pool.lockEpoch
  let pool := AccountView.keyPtr (← loadU64 ask Ask.pool)
  lotSeeds s pool (AccountView.keyPtr user) (← loadU32 ask Ask.lot)
  let seeds ← recordSigner s 4 bump
  createRecord user system lot program fund lotSize seeds
  let d := AccountView.dataPtr lot
  storeU64 d 0 lotMagic
  storeU8 d Lot.bump bump
  storeU32 d Lot.number (← loadU32 ask Ask.lot)
  storeU64 d Lot.epoch epoch
  pubkeyCopy (d + Lot.pool) pool
  pubkeyCopy (d + Lot.holder) (AccountView.keyPtr user)
  storeU64 d Lot.start (← loadU64 ask Ask.nonce)

@[noinline] def redeemFund (data : Ptr) : SolanaM UInt64 := do
  fundTarget (← loadU64 data 34) (← loadU64 data 42) requestSize

@[noinline] def lotFund (data : Ptr) : SolanaM UInt64 := do
  fundTarget (← loadU64 data 34) (← loadU64 data 42) lotSize

/-- The lot's address, the counter, then funding targets, then funding, for the request and the lot;
    then both exist. -/
@[noinline] def openWithLot (ask p data : Ptr) (lot : AccountView) : SolanaM Unit := do
  let bump ← checkNewLot ask lot
  raise (p + Pool.pendingRedeemShares) (← loadU64 ask Ask.amount)
  let fund ← redeemFund data
  let lotTarget ← lotFund data
  requireFunded (← loadU64 ask Ask.request) fund
  requireFunded lot lotTarget
  storeU64 ask Ask.fund fund
  createRequest ask
  reserveLot ask p lot lotTarget bump

@[noinline] def openWithoutLot (ask p data : Ptr) : SolanaM Unit := do
  raise (p + Pool.pendingRedeemShares) (← loadU64 ask Ask.amount)
  let fund ← redeemFund data
  requireFunded (← loadU64 ask Ask.request) fund
  storeU64 ask Ask.fund fund
  createRequest ask

@[noinline] def requestRedeem (arr data program : Ptr) : SolanaM Unit := do
  let flags := (← loadU8 data 17).toUInt64
  checkAsker arr
  if flags &&& flagNoLock == 0 then requireWritable (← acc arr 10)
  let p ← lpPool (← acc arr 1) program
  checkRedeem arr data p
  let ask ← stackAlloc Ask.block
  startAsk ask arr data program
  storeU64 ask Ask.quoteAcc (← acc arr 6)
  storeU64 ask Ask.shareAcc (← acc arr 5)
  storeU64 ask Ask.system (← acc arr 9)
  storeU64 ask Ask.nonce (← loadU32 data 22).toUInt64
  storeU64 ask Ask.kind kindRedemption
  storeU64 ask Ask.flags flags
  storeU64 ask Ask.lot (← loadU32 data 18).toUInt64
  storeU64 ask Ask.maxForfeit (← loadU64 data 26)
  checkNewRequest ask
  if flags &&& flagNoLock == 0 then openWithLot ask p data (← acc arr 10)
  else openWithoutLot ask p data
  let shares ← loadU64 data 1
  tokenTransferChecked (← acc arr 8) (← acc arr 5) (← acc arr 7) (← acc arr 3) (← acc arr 0) shares 6
  writeRequest ask

end PerpUpG0003.Wrapper
