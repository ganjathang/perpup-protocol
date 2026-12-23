/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program in the place of the Wrapper. It creates no market and checks nothing.
  Identity (opcode 1, no accounts) succeeds: the Register's own cases cover that call.
  Graduate (opcode 0) creates both receivers with the supplied bumps, calls Curve.HandoverV1 with
  the pool's signature, sends both receivers to the vault and closes the reserve receiver. Flags
  leave steps out or add a fault after the handover. Prepare (opcode 2) only creates the receivers.

  Accounts: 0 curve, 1 config, 2 release, 3 pool, 4 escrow, 5 feeEscrow, 6 shareMint,
  7 reserveReceiver, 8 bufferReceiver, 9 quote mint, 10 token program, 11 instructions sysvar,
  12 vault, 13 evidence, 14 preState, 15 Curve program, 16 payer S W, 17 system, and for a
  fault after the handover 18 to 21, which depend on the flag.
  Data 73: opcode, headVersion @1, the twelve bumps in the order of section 9.1 @9, flags u16 @21,
  rentBase @23, rentPerByte @31, mint @39, epoch @71.
-/
import PerpUpG0003.CurveTest.Shared

open LeanSVM LeanSVM.CPI PerpUpG0003.Curve

namespace PerpUpG0003.CurveTest.Wrapper

abbrev skipCreation   : UInt64 := 1
abbrev unsignedPool   : UInt64 := 2
abbrev mintShare      : UInt64 := 4    -- 18 share account
abbrev moveAuthority  : UInt64 := 8
abbrev donateEscrow   : UInt64 := 16
abbrev shortDeposit   : UInt64 := 32
abbrev keepReceiver   : UInt64 := 64
abbrev touchEvidence  : UInt64 := 128  -- 18 feed program
abbrev activate       : UInt64 := 256  -- 18 operator, 19 release, 20 Register program
abbrev nestedFinalize : UInt64 := 512  -- 18 Verifier, 19 Register program, 20 mint slot, 21 instance

@[inline] def has (data : Ptr) (flag : UInt64) : SolanaM Bool := do
  return (← loadU16 data 21).toUInt64 &&& flag != 0

@[inline] def poolSeeds (s data : Ptr) : SolanaM Ptr := do
  seedKey s curveTag (data + 39)
  part (s + 16) 2 (data + 71) 2
  signerFor s 3 (← loadU8 data 9)

/-- Token account at `[tag, pool, bump]` under this program, with the pool as token authority. -/
@[noinline] def createReceiver (arr data : Ptr) (receiver : AccountView) (packed : UInt64) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  let system ← acc arr 17
  let token ← acc arr 10
  let poolKey ← keyAt arr 3
  let fund ← fundTarget (← loadU64 data 23) (← loadU64 data 31) tokenSize
  fundAddress (← acc arr 16) receiver system fund
  seedKey s packed.toUInt32 poolKey
  let seeds ← signerFor s 2 (packed >>> 32).toUInt8
  allocateSigned system receiver tokenSize seeds
  assignSigned system receiver (AccountView.keyPtr token) seeds
  tokenInitializeAccount3 token receiver (← acc arr 9) poolKey

@[noinline] def createReceivers (arr data : Ptr) : SolanaM Unit := do
  createReceiver arr data (← acc arr 7) (packTag escrowTag (← loadU8 data 10))
  createReceiver arr data (← acc arr 8) (packTag feeEscrowTag (← loadU8 data 20))

/-! Calls signed by the pool -/

@[noinline] def callHandover (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 1320
  forwarded (arr + 0) (buf + 40) (buf + 280)
  forwarded (arr + 8) (buf + 56) (buf + 336)
  forwarded (arr + 16) (buf + 72) (buf + 392)
  forwarded (arr + 24) (buf + 88) (buf + 448)
  forwarded (arr + 32) (buf + 104) (buf + 504)
  forwarded (arr + 40) (buf + 120) (buf + 560)
  forwarded (arr + 48) (buf + 136) (buf + 616)
  forwarded (arr + 56) (buf + 152) (buf + 672)
  forwarded (arr + 64) (buf + 168) (buf + 728)
  forwarded (arr + 72) (buf + 184) (buf + 784)
  forwarded (arr + 80) (buf + 200) (buf + 840)
  forwarded (arr + 88) (buf + 216) (buf + 896)
  forwarded (arr + 96) (buf + 232) (buf + 952)
  forwarded (arr + 104) (buf + 248) (buf + 1008)
  forwarded (arr + 112) (buf + 264) (buf + 1064)
  if !(← has data unsignedPool) then storeU8 buf 97 1
  storeU8 buf 1120 30
  storeU64 buf 1121 (← loadU64 data 1)
  storeU8 buf 1129 (← loadU8 data 9)
  writeInstruction buf (← keyAt arr 15) (buf + 40) 15 (buf + 1120) 10
  let seeds ← poolSeeds (buf + 1136) data
  let rc ← sysInvokeSignedC buf (buf + 280) 15 seeds 1
  SolanaM.require (rc == 0) rc

/-- Token instruction with the pool as authority; `from_` and `to` are list entries of two writable
    accounts. -/
@[inline] def tokenStep (arr data from_ to amount : UInt64) (op : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 456
  let first ← acc from_ 0
  let second ← acc to 0
  let pool ← acc arr 3
  writeMeta (buf + 40) first 1 0
  writeAccountInfo (buf + 88) first
  writeMeta (buf + 56) second 1 0
  writeAccountInfo (buf + 144) second
  writeMeta (buf + 72) pool 0 1
  writeAccountInfo (buf + 200) pool
  storeU8 buf 256 op
  storeU64 buf 257 amount
  writeInstruction buf (← keyAt arr 10) (buf + 40) 3 (buf + 256) 9
  let seeds ← poolSeeds (buf + 272) data
  let rc ← sysInvokeSignedC buf (buf + 88) 3 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def transfer (arr data from_ to amount : UInt64) : SolanaM Unit :=
  tokenStep arr data from_ to amount 3

@[noinline] def mintTo (arr data mint to amount : UInt64) : SolanaM Unit :=
  tokenStep arr data mint to amount 7

/-- CloseAccount ignores the bytes after the opcode. -/
@[noinline] def close (arr data account to : UInt64) : SolanaM Unit :=
  tokenStep arr data account to 0 9

@[noinline] def giveAway (arr data : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 424
  let mint ← acc arr 6
  let pool ← acc arr 3
  writeMeta (buf + 40) mint 1 0
  writeAccountInfo (buf + 72) mint
  writeMeta (buf + 56) pool 0 1
  writeAccountInfo (buf + 128) pool
  storeU8 buf 184 6
  storeU8 buf 185 0
  storeU8 buf 186 1
  pubkeyCopy (buf + 187) (← keyAt arr 16)
  writeInstruction buf (← keyAt arr 10) (buf + 40) 2 (buf + 184) 35
  let seeds ← poolSeeds (buf + 240) data
  let rc ← sysInvokeSignedC buf (buf + 72) 2 seeds 1
  SolanaM.require (rc == 0) rc

/-! Calls without a signature of the pool -/

@[noinline] def changeEvidence (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 128
  forwarded (arr + 104) (buf + 40) (buf + 56)
  let d := AccountView.dataPtr (← acc arr 13)
  storeU16 buf 112 0
  storeU64 buf 114 ((← loadU64 d 0) + 1)
  writeInstruction buf (← keyAt arr 18) (buf + 40) 1 (buf + 112) 10
  let rc ← sysInvokeSignedC buf (buf + 56) 1 0 0
  SolanaM.require (rc == 0) rc

@[noinline] def activateNext (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 272
  forwarded (arr + 144) (buf + 40) (buf + 88)
  forwarded (arr + 8) (buf + 56) (buf + 144)
  forwarded (arr + 152) (buf + 72) (buf + 200)
  storeU8 buf 256 6
  writeInstruction buf (← keyAt arr 20) (buf + 40) 3 (buf + 256) 1
  let rc ← sysInvokeSignedC buf (buf + 88) 3 0 0
  SolanaM.require (rc == 0) rc

/-- FinalizeHandoverV1 as a call; its tail is quote mint and token program. -/
@[noinline] def finalizeInside (arr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 1432
  forwarded (arr + 0) (buf + 40) (buf + 344)
  forwarded (arr + 8) (buf + 56) (buf + 400)
  forwarded (arr + 16) (buf + 72) (buf + 456)
  forwarded (arr + 104) (buf + 88) (buf + 512)
  forwarded (arr + 48) (buf + 104) (buf + 568)
  forwarded (arr + 32) (buf + 120) (buf + 624)
  forwarded (arr + 96) (buf + 136) (buf + 680)
  forwarded (arr + 56) (buf + 152) (buf + 736)
  forwarded (arr + 88) (buf + 168) (buf + 792)
  forwarded (arr + 144) (buf + 184) (buf + 848)
  forwarded (arr + 152) (buf + 200) (buf + 904)
  forwarded (arr + 160) (buf + 216) (buf + 960)
  forwarded (arr + 168) (buf + 232) (buf + 1016)
  forwarded (arr + 128) (buf + 248) (buf + 1072)
  forwarded (arr + 136) (buf + 264) (buf + 1128)
  forwarded (arr + 24) (buf + 280) (buf + 1184)
  forwarded (arr + 112) (buf + 296) (buf + 1240)
  forwarded (arr + 72) (buf + 312) (buf + 1296)
  forwarded (arr + 80) (buf + 328) (buf + 1352)
  storeU8 buf 1408 31
  storeU64 buf 1409 0
  storeU64 buf 1417 0
  storeU8 buf 1425 0
  writeInstruction buf (← keyAt arr 15) (buf + 40) 19 (buf + 1408) 18
  let rc ← sysInvokeSignedC buf (buf + 344) 19 0 0
  SolanaM.require (rc == 0) rc

/-! Graduation -/

@[noinline] def faults (arr data : Ptr) : SolanaM Unit := do
  if ← has data mintShare then mintTo arr data (arr + 48) (arr + 144) 1
  if ← has data moveAuthority then giveAway arr data
  if ← has data donateEscrow then transfer arr data (arr + 64) (arr + 32) 1
  if ← has data touchEvidence then changeEvidence arr
  if ← has data activate then activateNext arr
  if ← has data nestedFinalize then finalizeInside arr

@[noinline] def deposit (arr data : Ptr) : SolanaM Unit := do
  let short : UInt64 := if ← has data shortDeposit then 1 else 0
  transfer arr data (arr + 56) (arr + 96) (← balance (← acc arr 7))
  transfer arr data (arr + 64) (arr + 96) ((← balance (← acc arr 8)) - short)
  if !(← has data keepReceiver) then close arr data (arr + 56) (arr + 128)

@[inline] def creations (arr data : Ptr) : SolanaM Unit := do
  if !(← has data skipCreation) then createReceivers arr data

/-- Two account counts, both literal: the compiler follows only entries that every path fills. -/
@[inline] def collectList (a0 arr count : UInt64) : SolanaM Unit := do
  storeU64 arr 0 a0
  collectDistinct a0 arr 1 count

def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) 1498
  let op ← loadU8 ix.ptr 0
  if op == 1 then
    SolanaM.require (n == 0 && ix.len == 33) 1498
  else
    SolanaM.require (op <= 2 && ix.len == 73) 1498
    let data := ix.ptr
    let arr ← stackAlloc 256
    if n == 18 then
      collectList a0 arr 18
      creations arr data
      if op == 0 then
        callHandover arr data
        deposit arr data
    else
      SolanaM.require (n == 22 && op == 0) 1498
      collectList a0 arr 22
      creations arr data
      callHandover arr data
      faults arr data
      deposit arr data

end PerpUpG0003.CurveTest.Wrapper
