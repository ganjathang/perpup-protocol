/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Account collection, checked arithmetic, address checks with supplied bumps and funded creation.
  Outlined helpers keep at most five explicit arguments (lean-svm calling convention).
-/
import LeanSVM
import PerpUpG0004.Wrapper.Layout
import PerpUpG0004.Wrapper.Ids

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Wrapper

/-! ### Keys and accounts -/

@[inline] def acc (arr : Ptr) (i : UInt64) : SolanaM AccountView :=
  loadU64 arr (8 * i)

@[inline] def keyAt (arr : Ptr) (i : UInt64) : SolanaM Ptr := do
  return AccountView.keyPtr (← acc arr i)

@[inline] def dataAt (arr : Ptr) (i : UInt64) : SolanaM Ptr := do
  return AccountView.dataPtr (← acc arr i)

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

/-- The zero key is the id of the system program. -/
@[inline] def systemKey (p : Ptr) : SolanaM Bool :=
  keyIs p 0 0 0 0

@[noinline] def requireKey (a : AccountView) (key : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a) key) err

@[noinline] def requireWritable (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable a) errAccounts

/-- Unallocated and owned by the system program. -/
@[noinline] def absent (a : AccountView) : SolanaM Bool := do
  return (← AccountView.dataLen a) == 0 && (← systemKey (AccountView.ownerPtr a))

@[inline] def balance (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) tokenAmount

theorem loop_step {i count : UInt64} (h : i < count) : (count - (i + 1)).toNat < (count - i).toNat := by
  have hlt : i.toNat < count.toNat := h
  have hcb : count.toNat < 2 ^ 64 := count.toBitVec.isLt
  have hmax : i.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt hcb
  have hi1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hmax]
  have hle1 : i ≤ count := UInt64.le_of_lt h
  have hle2 : i + 1 ≤ count := by
    change (i + 1).toNat ≤ count.toNat
    omega
  rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hi1]
  omega

/-- Accounts `i` to `count - 1`; a repeated account is refused. -/
@[noinline] def collectLoop (cur arr : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    SolanaM.require ((← rawLoadU8 next) == ABI.nonDupMarker) errAccounts
    storeU64 arr (8 * i) next
    collectLoop next arr (i + 1) count
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

@[noinline] def collect (a0 arr : Ptr) (count : UInt64) : SolanaM Unit := do
  storeU64 arr 0 a0
  collectLoop a0 arr 1 count

/-! ### Seeds. A seed block `s` (184 bytes) holds the tag at 0, the bump at 4, the marker of the
    address hash at 8, the seed vector at 32 (six entries), the signer vector at 128, a hash at 144
    and an index at 176. One sha256 replaces `sol_create_program_address`, which the pinned
    compiler cannot certify. The off-curve test is not repeated: the runtime repeats the
    derivation for every address that signs, and the Verifier searches all of them. -/

abbrev seedBlock : UInt64 := 184

@[inline] def part (vec : Ptr) (i p len : UInt64) : SolanaM Unit := do
  storeU64 vec (16 * i) p
  storeU64 vec (16 * i + 8) len

@[inline] def seedStart (s : Ptr) (tag : UInt32) (bump : UInt8) (key : Ptr) : SolanaM Unit := do
  storeU32 s 0 tag
  storeU8 s 4 bump
  part (s + 32) 0 s 4
  part (s + 32) 1 key 32

/-- 0 iff `target` is the address of the first `n` seeds and the bump under `program`; `n` is a
    literal. -/
@[inline] def seedsDiff (s n program target : UInt64) : SolanaM UInt64 := do
  storeU64 s 8 0x446d6172676f7250 -- "ProgramD"
  storeU64 s 16 0x6441646576697265 -- "erivedAd"
  storeU32 s 24 0x73657264 -- "dres"
  storeU8 s 28 0x73 -- "s"
  part (s + 32) n (s + 4) 1
  part (s + 32) (n + 1) program 32
  part (s + 32) (n + 2) (s + 8) 21
  let rc ← sysSha256 (s + 32) (n + 3) (s + 144)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (s + 144) target) then return 0 else return 1

@[inline] def signerFor (s n : UInt64) : SolanaM Ptr := do
  part (s + 32) n (s + 4) 1
  storeU64 s 128 (s + 32)
  storeU64 s 136 (n + 1)
  return s + 128

@[inline] def packTag (tag : UInt32) (bump : UInt8) : UInt64 :=
  tag.toUInt64 ||| (bump.toUInt64 <<< 32)

/-- 0 iff `target` is the address of `[tag, key, bump]` under `program`. -/
@[noinline] def addressDiff (packed key program target : UInt64) : SolanaM UInt64 := do
  let s ← stackAlloc seedBlock
  seedStart s packed.toUInt32 (packed >>> 32).toUInt8 key
  seedsDiff s 2 program target

/-! What a graduation needs again and again, as words: account list @0, instruction data @8,
    program @16, curve record @24; and the reward recipient's address @32. -/
namespace Ctx
  abbrev list    : UInt64 := 0
  abbrev data    : UInt64 := 8
  abbrev program : UInt64 := 16
  abbrev curve   : UInt64 := 24
  abbrev reward  : UInt64 := 32
  abbrev block   : UInt64 := 64
end Ctx

/-! Positions of the reservation number and of the supplied bumps in the data of a graduation. -/
abbrev reservationAt : UInt64 := 25
namespace Bump
  abbrev pool          : UInt64 := 33
  abbrev reserve       : UInt64 := 34
  abbrev market        : UInt64 := 35
  abbrev adapter       : UInt64 := 36
  abbrev oracle        : UInt64 := 37
  abbrev reward        : UInt64 := 38
  abbrev portfolio     : UInt64 := 39
  abbrev matcher       : UInt64 := 40
  abbrev depositEscrow : UInt64 := 41
  abbrev shareEscrow   : UInt64 := 42
  abbrev releaseEscrow : UInt64 := 43
  abbrev feeEscrow     : UInt64 := 44
end Bump

/-- Seeds `["curv", curve, epoch]` of the pool. -/
@[inline] def poolSeeds (s ctx : Ptr) : SolanaM Unit := do
  let c ← loadU64 ctx Ctx.curve
  seedStart s poolTag (← loadU8 (← loadU64 ctx Ctx.data) Bump.pool)
    (← keyAt (← loadU64 ctx Ctx.list) 24)
  part (s + 32) 2 (c + Crv.epoch) 2

@[inline] def poolSigner (s ctx : Ptr) : SolanaM Ptr := do
  poolSeeds s ctx
  signerFor s 3

/-- Seeds `["mctx", pool, version 0]`. -/
@[inline] def matcherSeeds (s ctx : Ptr) : SolanaM Unit := do
  storeU32 s 176 0
  seedStart s matcherTag (← loadU8 (← loadU64 ctx Ctx.data) Bump.matcher) (← keyAt (← loadU64 ctx Ctx.list) 1)
  part (s + 32) 2 (s + 176) 4

/-- Seeds `[tag, pool, number]` of the reserved market and of its adapter; `number` points at eight
    bytes of the instruction data. -/
@[inline] def numberedSeeds (s ctx : Ptr) (tag : UInt32) (bump : UInt64) : SolanaM Unit := do
  let data ← loadU64 ctx Ctx.data
  seedStart s tag (← loadU8 (data + bump) 0) (← keyAt (← loadU64 ctx Ctx.list) 1)
  part (s + 32) 2 (data + reservationAt) 8

/-! ### Funding rule: the client passes the rent terms -/

@[inline] def fundTarget (rentBase rentPerByte size : UInt64) : SolanaM UInt64 := do
  SolanaM.require (rentPerByte <= 0xffffffffffffffff / size) errOverflow
  let sum := rentBase + rentPerByte * size
  SolanaM.require (sum >= rentBase) errOverflow
  return sum

/-- The target fits, and the address will hold something: the runtime deletes an account without
    lamports instead of rejecting it for rent. -/
@[inline] def checkFunding (data : Ptr) (target : AccountView) (size : UInt64) : SolanaM Unit := do
  let fund ← fundTarget (← loadU64 data 9) (← loadU64 data 17) size
  SolanaM.require ((← AccountView.lamports target) != 0 || fund != 0) errUnfunded

@[noinline] def fundAddress (payer target system : AccountView) (fund : UInt64) : SolanaM Unit := do
  let held ← AccountView.lamports target
  if held < fund then systemTransfer system payer target (fund - held)

@[noinline] def allocateSigned (system target : AccountView) (size : UInt64) (seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 128
  writeMeta (buf + 40) target 1 1
  writeAccountInfo (buf + 56) target
  storeU32 buf 112 8
  storeU64 buf 116 size
  writeInstruction buf (AccountView.keyPtr system) (buf + 40) 1 (buf + 112) 12
  let rc ← sysInvokeSignedC buf (buf + 56) 1 seeds 1
  SolanaM.require (rc == 0) rc

@[noinline] def assignSigned (system target : AccountView) (owner seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 152
  writeMeta (buf + 40) target 1 1
  writeAccountInfo (buf + 56) target
  storeU32 buf 112 1
  pubkeyCopy (buf + 116) owner
  writeInstruction buf (AccountView.keyPtr system) (buf + 40) 1 (buf + 112) 36
  let rc ← sysInvokeSignedC buf (buf + 56) 1 seeds 1
  SolanaM.require (rc == 0) rc

/-- Needs `checkFunding` for the same `size`, a literal; so the sum below cannot overflow. -/
@[inline] def createSigned (ctx : Ptr) (target : AccountView) (size owner seeds : UInt64) : SolanaM Unit := do
  let arr ← loadU64 ctx Ctx.list
  let data ← loadU64 ctx Ctx.data
  let system ← acc arr 2
  fundAddress (← acc arr 0) target system ((← loadU64 data 9) + (← loadU64 data 17) * size)
  allocateSigned system target size seeds
  assignSigned system target owner seeds

end PerpUpG0004.Wrapper
