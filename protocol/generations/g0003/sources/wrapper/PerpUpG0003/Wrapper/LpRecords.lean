/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Records at derived addresses: requests, lots and epoch ends (INTERFACE.md sections 4, 5.4, 11.2).
-/
import PerpUpG0003.Wrapper.LpSupport

open LeanSVM

namespace PerpUpG0003.Wrapper

/-! ### Requests, lots and epoch ends. A record block `s` (232 bytes) continues the seed block of
    Support.lean with room for five seeds: seed vector at 32 (eight entries), signer vector at 160, a
    hash or a found address at 176, an epoch at 208, a u32 at 216 and a found bump at 224. -/

abbrev recordBlock : UInt64 := 232

/-- Four seeds. -/
@[inline] def requestSeeds (s pool user : Ptr) (nonce : UInt32) : SolanaM Unit := do
  storeU32 s 216 nonce
  seedStart s requestTag 0 pool
  part (s + 32) 2 user 32
  part (s + 32) 3 (s + 216) 4

/-- Four seeds. The lock epoch is no part of a lot's address: a settlement moves no lot (11.5). -/
@[inline] def lotSeeds (s pool holder : Ptr) (number : UInt32) : SolanaM Unit := do
  storeU32 s 216 number
  seedStart s lotTag 0 pool
  part (s + 32) 2 holder 32
  part (s + 32) 3 (s + 216) 4

/-- Three seeds. -/
@[inline] def epochEndSeeds (s pool : Ptr) (epoch : UInt64) : SolanaM Unit := do
  storeU64 s 208 epoch
  seedStart s epochEndTag 0 pool
  part (s + 32) 2 (s + 208) 8

/-- The bump of `target` as the canonical address of the first `n` seeds; `n` is a literal. This is
    the only place that decides where a record without a stored bump stands: it searches. -/
@[inline] def canonicalBump (s n program : UInt64) (target : AccountView) (err : UInt64) : SolanaM UInt8 := do
  let rc ← sysTryFindProgramAddress (s + 32) n program (s + 176) (s + 224)
  SolanaM.require (rc == 0) err
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (s + 176)) err
  loadU8 s 224

/-- `target` stands at the first `n` seeds with the bump it stored when it was created. -/
@[inline] def requireStored (s n program : UInt64) (target : AccountView) (err : UInt64) : SolanaM Unit := do
  storeU8 s 4 (← loadU8 (AccountView.dataPtr target) Req.bump)
  storeU64 s 8 0x446d6172676f7250 -- "ProgramD"
  storeU64 s 16 0x6441646576697265 -- "erivedAd"
  storeU32 s 24 0x73657264 -- "dres"
  storeU8 s 28 0x73 -- "s"
  part (s + 32) n (s + 4) 1
  part (s + 32) (n + 1) program 32
  part (s + 32) (n + 2) (s + 8) 21
  let rc ← sysSha256 (s + 32) (n + 3) (s + 176)
  SolanaM.require (rc == 0) rc
  SolanaM.require (← pubkeyEq (s + 176) (AccountView.keyPtr target)) err

@[inline] def recordSigner (s n : UInt64) (bump : UInt8) : SolanaM Ptr := do
  storeU8 s 4 bump
  part (s + 32) n (s + 4) 1
  storeU64 s 160 (s + 32)
  storeU64 s 168 (n + 1)
  return s + 160

/-- Funds, allocates and assigns `target`; `size` is a literal. -/
@[inline] def createRecord (payer system target : AccountView) (program fund size seeds : UInt64) : SolanaM Unit := do
  fundAddress payer target system fund
  allocateSigned system target size seeds
  assignSigned system target program seeds

/-- The account will hold lamports after its funding step (1416). -/
@[noinline] def requireFunded (target : AccountView) (fund : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports target) != 0 || fund != 0) errUnfunded

/-- LpRequestV2 of this pool at its own address (1420), in either state. -/
@[noinline] def lpRequest (a pool : AccountView) (program : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a) program) errRequest
  SolanaM.require ((← AccountView.dataLen a) == requestSize) errRequest
  let r := AccountView.dataPtr a
  SolanaM.require ((← loadU64 r 0) == requestMagic) errRequest
  SolanaM.require (← pubkeyEq (r + Req.pool) (AccountView.keyPtr pool)) errRequest
  let s ← stackAlloc recordBlock
  requestSeeds s (AccountView.keyPtr pool) (r + Req.user) (← loadU32 r Req.nonce)
  requireStored s 4 program a errRequest
  SolanaM.require ((← loadU8 r Req.kind) <= 1) errRequest
  SolanaM.require ((← loadU8 r Req.kind) == 1 || (← loadU8 r Req.flags) == 0) errRequest
  SolanaM.require ((← loadU64 r Req.requestTime) < 0x8000000000000000) errRequest
  return r

/-- The lot that a redemption reserved, completely (1439): no shares yet, and the nonce in `start`. -/
@[noinline] def reservedLot (lot pool : AccountView) (r program : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lot) program) errLot
  SolanaM.require ((← AccountView.dataLen lot) == lotSize) errLot
  let d := AccountView.dataPtr lot
  SolanaM.require ((← loadU64 d 0) == lotMagic && (← loadU64 d Lot.lock) == 0) errLot
  SolanaM.require ((← loadU32 d Lot.number) == (← loadU32 r Req.lockLot)) errLot
  SolanaM.require ((← loadU64 d Lot.start) == (← loadU32 r Req.nonce).toUInt64) errLot
  requireKey pool (d + Lot.pool) errLot
  SolanaM.require (← pubkeyEq (d + Lot.holder) (r + Req.user)) errLot
  let s ← stackAlloc recordBlock
  lotSeeds s (d + Lot.pool) (d + Lot.holder) (← loadU32 d Lot.number)
  requireStored s 4 program lot errLot

end PerpUpG0003.Wrapper
