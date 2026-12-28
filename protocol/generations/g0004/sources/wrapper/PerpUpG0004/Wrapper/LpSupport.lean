/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the LP instructions share: permitted aliases, the
  pool and its bindings, the clock, token accounts, counters, payments from escrows and closures.
-/
import PerpUpG0004.Wrapper.Support
import PerpUpG0004.Wrapper.LpMath

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

/-! ### Account list. `aliases` names at most two permitted pairs, sixteen bits each: the
    later position in the low byte, the earlier one in the high byte. Zero is no pair. -/

/-- The earlier position that position `i > 0` may repeat, or 255. -/
@[inline] def twin (aliases i : UInt64) : UInt64 :=
  if aliases &&& 0xff == i then (aliases >>> 8) &&& 0xf
  else if (aliases >>> 16) &&& 0xff == i then (aliases >>> 24) &&& 0xf
  else 0xff

/-- `arr` holds at least sixteen words, so that the compiler sees a repeated position inside it. The
    position is taken from the constant and not from the input: the certificate follows only those. -/
@[noinline] def collectPairedLoop (cur arr : Ptr) (i count aliases : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    if marker == ABI.nonDupMarker then storeU64 arr (8 * i) next
    else
      let earlier := twin aliases i
      SolanaM.require (marker.toUInt64 == earlier) errAccounts
      storeU64 arr (8 * i) (← loadU64 arr (8 * (earlier &&& 0xf)))
    collectPairedLoop next arr (i + 1) count aliases
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

@[noinline] def collectPaired (a0 arr : Ptr) (count aliases : UInt64) : SolanaM Unit := do
  storeU64 arr 0 a0
  collectPairedLoop a0 arr 1 count aliases

@[noinline] def requireSigned (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner a) Err.missingRequiredSignature

/-! ### The pool and the accounts it binds -/

/-- PoolV1 at its own address (1404). Another stored bump would give another address. -/
@[noinline] def lpPool (pool : AccountView) (program : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) program) errPool
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) errPool
  let p := AccountView.dataPtr pool
  SolanaM.require ((← loadU64 p 0) == poolMagic) errPool
  let s ← stackAlloc seedBlock
  seedStart s poolTag (← loadU8 p Pool.bump) (p + Pool.curve)
  part (s + 32) 2 (p + Pool.epoch) 2
  SolanaM.require ((← seedsDiff s 3 program (AccountView.keyPtr pool)) == 0) errPool
  return p

@[noinline] def requireQuoteMint (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr a) QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3) errPosition

@[noinline] def requireTokenProgram (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr a) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3) errPosition

@[noinline] def requireSystem (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← systemKey (AccountView.keyPtr a)) errPosition

@[noinline] def requireCore (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr a) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3) errPosition

@[noinline] def ownedByCore (a : AccountView) : SolanaM Bool :=
  keyIs (AccountView.ownerPtr a) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3

/-- The status Core stores for the pool's market, `marketGone` or `marketMalformed`. The pool's market is
    one instance: the DEX and the number in `p`. Its account can be closed and reserved again at the same
    address, so another instance there is gone like a closed account. An instruction that needs an Active market
    compares the result with 0; every other one goes through `knownMarket`. -/
@[noinline] def marketStatus (market : AccountView) (p : Ptr) : SolanaM UInt64 := do
  if !(← ownedByCore market) then return marketGone
  let len ← AccountView.dataLen market
  if len < 4 then return marketMalformed
  let m := AccountView.dataPtr market
  let magic ← loadU32 m 0
  if magic == closedMagic then return marketGone
  if magic != marketMagic || len != marketSize then return marketMalformed
  if !(← keyIs (m + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3) then return marketGone
  if (← loadU64 m Mkt.marketId) != (← loadU64 p Pool.marketId) then return marketGone
  let status := (← loadU8 m Mkt.status).toUInt64
  return if status > 2 then marketMalformed else status

/-- 0 Active, 1 winding down, 2 resolved, 3 gone. Malformed data is refused (1407). -/
@[noinline] def knownMarket (market : AccountView) (p : Ptr) : SolanaM UInt64 := do
  let status ← marketStatus market p
  SolanaM.require (status != marketMalformed) errNotResolved
  return status

/-- Slot @0 and time @32 of the clock (40 bytes); no comparison is made on a negative time (1470). -/
@[noinline] def readClock (clock : Ptr) : SolanaM Unit := do
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  SolanaM.require ((← loadU64 clock 32) < 0x8000000000000000) errClock

/-! ### Token accounts of users -/

/-- A classic token account that names `mint`. -/
@[noinline] def holdsMint (a mint : AccountView) : SolanaM Bool := do
  if !(← keyIs (AccountView.ownerPtr a) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3) then return false
  if (← AccountView.dataLen a) != tokenSize then return false
  pubkeyEq (AccountView.dataPtr a) (AccountView.keyPtr mint)

/-- Initialised is state 1 or, when frozen, 2. -/
@[noinline] def initialised (a : AccountView) : SolanaM Bool := do
  let state ← loadU8 (AccountView.dataPtr a) Tok.state
  return state == 1 || state == 2

@[noinline] def tokensOf (a mint : AccountView) (owner : Ptr) : SolanaM Bool := do
  if !(← holdsMint a mint) then return false
  if !(← initialised a) then return false
  pubkeyEq (AccountView.dataPtr a + Tok.owner) owner

/-- The same for the quote mint, where the mint is no account of the instruction. -/
@[noinline] def quoteAccountOf (a : AccountView) (owner : Ptr) : SolanaM Bool := do
  if !(← keyIs (AccountView.ownerPtr a) TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3) then return false
  if (← AccountView.dataLen a) != tokenSize then return false
  let d := AccountView.dataPtr a
  if !(← keyIs d QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3) then return false
  if !(← initialised a) then return false
  pubkeyEq (d + Tok.owner) owner

/-- Usable as a destination: also not frozen. -/
@[noinline] def usable (a mint : AccountView) (owner : Ptr) : SolanaM Bool := do
  if !(← tokensOf a mint owner) then return false
  return (← loadU8 (AccountView.dataPtr a) Tok.state) == 1

/-- Neither a delegate nor a close authority. -/
@[noinline] def undelegated (a : AccountView) : SolanaM Bool := do
  let d := AccountView.dataPtr a
  return (← loadU32 d Tok.delegate) == 0 && (← loadU32 d Tok.closeAuthority) == 0

/-! ### Counters, payments and closures -/

/-- Raises a counter of the pool (1448). -/
@[noinline] def raise (field : Ptr) (amount : UInt64) : SolanaM Unit := do
  let held ← loadU64 field 0
  SolanaM.require (heldFits held amount) errOverflow
  storeU64 field 0 (held + amount)

/-- Lowers a counter of the pool (1448). It covers the amount while the invariants of 5.4 hold. -/
@[noinline] def lower (field : Ptr) (amount : UInt64) : SolanaM Unit := do
  let held ← loadU64 field 0
  SolanaM.require (amount <= held) errOverflow
  storeU64 field 0 (held - amount)

/-- TransferChecked out of an escrow, signed by the pool; `args` as in `payFromEscrow`. -/
@[noinline] def transferSigned (token source dest pool : AccountView) (args : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 512
  let amount ← loadU64 args 8
  let mint : AccountView ← loadU64 args 0
  let p := AccountView.dataPtr pool
  writeMeta (buf + 40) source 1 0
  writeAccountInfo (buf + 104) source
  writeMeta (buf + 56) mint 0 0
  writeAccountInfo (buf + 160) mint
  writeMeta (buf + 72) dest 1 0
  writeAccountInfo (buf + 216) dest
  writeMeta (buf + 88) pool 0 1
  writeAccountInfo (buf + 272) pool
  storeU8 buf 328 12
  storeU64 buf 329 amount
  storeU8 buf 337 6
  writeInstruction buf (AccountView.keyPtr token) (buf + 40) 4 (buf + 328) 10
  let s := buf + 344 -- the first 144 bytes of a seed block: no address is hashed here
  seedStart s poolTag (← loadU8 p Pool.bump) (p + Pool.curve)
  part (s + 32) 2 (p + Pool.epoch) 2
  let seeds ← signerFor s 3
  let rc ← sysInvokeSignedC buf (buf + 104) 4 seeds 1
  SolanaM.require (rc == 0) rc

/-- A payment out of an escrow; `args` holds the mint account @0 and the amount @8. An amount of zero
    makes no call. -/
@[noinline] def payFromEscrow (token source dest pool : AccountView) (args : Ptr) : SolanaM Unit := do
  if (← loadU64 args 8) != 0 then transferSigned token source dest pool args

@[noinline] def clearKey (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0
  storeU64 p 8 0
  storeU64 p 16 0
  storeU64 p 24 0

/-- Hands an emptied record back to the system program, without data, and then its whole balance to
    `dest`: lamports that arrive later in the transaction revive nothing. Must come after the last
    call, because the runtime compares lamports before each call. -/
@[noinline] def giveBack (a dest : AccountView) : SolanaM Unit := do
  storeU64 (a + ABI.accDataLenOffset) 0 0
  clearKey (AccountView.ownerPtr a)
  let held ← AccountView.lamports a
  let has ← AccountView.lamports dest
  SolanaM.require (held <= 0xffffffffffffffff - has) errOverflow
  AccountView.setLamports a 0
  AccountView.setLamports dest (has + held)

@[noinline] def closeRequest (a dest : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr a
  clearKey d
  clearKey (d + 32)
  clearKey (d + 64)
  clearKey (d + 96)
  clearKey (d + 128)
  clearKey (d + 160)
  storeU64 d 192 0
  storeU64 d 200 0
  giveBack a dest

@[noinline] def closeLot (a dest : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr a
  clearKey d
  clearKey (d + 32)
  clearKey (d + 64)
  storeU64 d 96 0
  giveBack a dest

end PerpUpG0004.Wrapper
