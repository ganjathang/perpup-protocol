/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Account collection, clock, address derivation, funded creation and record validation.
  Outlined helpers keep at most five explicit arguments (lean-svm calling convention).
-/
import LeanSVM
import PerpUpG0003.Feed.Layout
import PerpUpG0003.Feed.Ids
import PerpUpG0003.Feed.Math

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Feed

/-! ### Keys, digests and accounts -/

@[inline] def acc (arr : Ptr) (i : UInt64) : SolanaM AccountView :=
  loadU64 arr (8 * i)

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

/-- The zero key is the id of the system program. -/
@[inline] def zeroKey (p : Ptr) : SolanaM Bool :=
  keyIs p 0 0 0 0

@[inline] def wsolKey (p : Ptr) : SolanaM Bool :=
  keyIs p WSOL_MINT_0 WSOL_MINT_1 WSOL_MINT_2 WSOL_MINT_3

@[noinline] def storeKeyWords (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Unit := do
  storeU64 p 0 w0
  storeU64 p 8 w1
  storeU64 p 16 w2
  storeU64 p 24 w3

@[noinline] def digestEq (a b : Ptr) : SolanaM Bool := do
  let a0 ← loadU64 a 0
  let b0 ← loadU64 b 0
  let a1 ← loadU64 a 8
  let b1 ← loadU64 b 8
  let a2 ← loadU64 a 16
  let b2 ← loadU64 b 16
  return a0 == b0 && a1 == b1 && a2 == b2

@[noinline] def digestCopy (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0 (← loadU64 src 0)
  storeU64 dst 8 (← loadU64 src 8)
  storeU64 dst 16 (← loadU64 src 16)

@[noinline] def requireWritable (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable a) errAccounts

@[noinline] def requirePayer (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner a) Err.missingRequiredSignature
  requireWritable a

@[noinline] def requireSystem (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← zeroKey (AccountView.keyPtr a)) errAccounts

@[noinline] def absent (a : AccountView) : SolanaM Bool := do
  return (← AccountView.dataLen a) == 0 && (← zeroKey (AccountView.ownerPtr a))

/-! ### Account collection. `alias` is `position * 256 + earlier position` of the one permitted
    alias (section 0), or 0; it is permitted for the system program only. -/

@[noinline] def collectLoop (cur arr : Ptr) (i count alias : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    if marker == ABI.nonDupMarker then
      storeU64 arr (8 * i) next
    else
      SolanaM.require (i * 256 + marker.toUInt64 == alias) errAccounts
      let earlier : AccountView ← loadU64 arr (8 * (alias &&& 7))
      SolanaM.require (← zeroKey (AccountView.keyPtr earlier)) errAccounts
      storeU64 arr (8 * i) earlier
    collectLoop next arr (i + 1) count alias
  else return ()
termination_by (count - i).toNat
decreasing_by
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

@[noinline] def collect (a0 arr : Ptr) (count alias : UInt64) : SolanaM Unit := do
  storeU64 arr 0 a0
  collectLoop a0 arr 1 count alias

/-! ### Clock and freshness (3.1). Times before 1970 are refused, so times compare as unsigned. -/

/-- Writes the local slot at 0 and the local time at 8. -/
@[noinline] def readClock (out : Ptr) : SolanaM Unit := do
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  storeU64 out 0 (← loadU64 clock 0)
  storeU64 out 8 (← loadU64 clock 32)

@[noinline] def requireFresh (signedSlot obsTime clock : UInt64) : SolanaM Unit := do
  let slot ← loadU64 clock 0
  let now ← loadU64 clock 8
  SolanaM.require (signedSlot <= slot && slot - signedSlot <= MAX_AGE_SLOTS) errStale
  SolanaM.require ((now >>> 63) == 0 && (obsTime >>> 63) == 0) errStale
  if obsTime > now then SolanaM.require (obsTime - now <= MAX_AHEAD_SECONDS) errStale
  else SolanaM.require (now - obsTime <= MAX_AGE_SECONDS) errStale

/-! ### Address checks with the stored bump. One sha256 replaces `sol_create_program_address`, which
    the pinned compiler cannot certify. The off-curve test is not repeated: the bump was found
    canonically by the program that created the account. -/

@[inline] def part (vec : Ptr) (i p len : UInt64) : SolanaM Unit := do
  storeU64 vec (16 * i) p
  storeU64 vec (16 * i + 8) len

@[inline] def addressTail (s : Ptr) (tag : UInt32) (bump : UInt8) : SolanaM Unit := do
  storeU32 s 0 tag
  storeU8 s 4 bump
  storeU64 s 16 0x446d6172676f7250 -- "ProgramD"
  storeU64 s 24 0x6441646576697265 -- "erivedAd"
  storeU32 s 32 0x73657264 -- "dres"
  storeU8 s 36 0x73 -- "s"

@[inline] def packTag (tag : UInt32) (bump : UInt8) : UInt64 :=
  tag.toUInt64 ||| (bump.toUInt64 <<< 32)

/-- 0 iff `target` is the address of `[tag, seed, bump]` under `program`. -/
@[noinline] def seedDiff (packed seed len program target : UInt64) : SolanaM UInt64 := do
  let s ← stackAlloc 168
  addressTail s packed.toUInt32 (packed >>> 32).toUInt8
  part (s + 40) 0 s 4
  part (s + 40) 1 seed len
  part (s + 40) 2 (s + 4) 1
  part (s + 40) 3 program 32
  part (s + 40) 4 (s + 16) 21
  let rc ← sysSha256 (s + 40) 5 (s + 136)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (s + 136) target) then return 0 else return 1

/-- 0 iff `target` is the address of `[tag, mint, unit, bump]` under `program`; `unit` is a byte. -/
@[noinline] def unitSeedDiff (packed mint unit program target : UInt64) : SolanaM UInt64 := do
  let s ← stackAlloc 168
  addressTail s packed.toUInt32 (packed >>> 32).toUInt8
  part (s + 40) 0 s 4
  part (s + 40) 1 mint 32
  part (s + 40) 2 unit 1
  part (s + 40) 3 (s + 4) 1
  part (s + 40) 4 program 32
  part (s + 40) 5 (s + 16) 21
  let rc ← sysSha256 (s + 40) 6 (s + 136)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (s + 136) target) then return 0 else return 1

/-- 0 iff `target` is the address of the record `d`: its tag, mint, pool and signer. -/
@[noinline] def recordDiff (packed d program target : UInt64) : SolanaM UInt64 := do
  let s ← stackAlloc 168
  addressTail s packed.toUInt32 (packed >>> 32).toUInt8
  part (s + 40) 0 s 4
  part (s + 40) 1 (d + Rec.mint) 64
  part (s + 40) 2 (d + Rec.signerMask) 1
  part (s + 40) 3 (s + 4) 1
  part (s + 40) 4 program 32
  part (s + 40) 5 (s + 16) 21
  let rc ← sysSha256 (s + 40) 6 (s + 136)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (s + 136) target) then return 0 else return 1

/-! ### Canonical address search and creation.
    A seed block `s` (176 bytes) holds the tag at 0, the bump at 4, the seed vector at 16, the
    signer vector at 112, the found address at 128 and its bump at 160. -/

abbrev seedBlock : UInt64 := 176

@[inline] def seedTag (s : Ptr) (tag : UInt32) : SolanaM Unit := do
  storeU32 s 0 tag
  part (s + 16) 0 s 4

/-- Searches the canonical address of the first `n` seeds (a literal); `err` if none exists. -/
@[inline] def findSeeds (s n program err : UInt64) : SolanaM Unit := do
  let rc ← sysTryFindProgramAddress (s + 16) n program (s + 128) (s + 160)
  SolanaM.require (rc == 0) err

/-- Signer vector for the first `n` seeds and `bump`. -/
@[inline] def signerFor (s n : UInt64) (bump : UInt8) : SolanaM Ptr := do
  storeU8 s 4 bump
  part (s + 16) n (s + 4) 1
  storeU64 s 112 (s + 16)
  storeU64 s 120 (n + 1)
  return s + 112

/-- The payer adds what is missing up to `fund`. An address that would still hold nothing is
    refused: the runtime deletes an account without lamports instead of rejecting it for rent. -/
@[noinline] def fundAddress (payer target system : AccountView) (fund : UInt64) : SolanaM Unit := do
  let held ← AccountView.lamports target
  SolanaM.require (held != 0 || fund != 0) errUnfunded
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

/-- `list` = [payer, target, system, program, seeds] as five words. -/
@[noinline] def create (list fund size : UInt64) : SolanaM Unit := do
  let target ← loadU64 list 8
  let system ← loadU64 list 16
  let seeds ← loadU64 list 32
  fundAddress (← loadU64 list 0) target system fund
  allocateSigned system target size seeds
  assignSigned system target (← loadU64 list 24) seeds

/-- Creates `target` at the canonical address of the `n` seeds in `s` and returns its bump.
    `list` = [payer, target, system, program]; the fifth word is filled here. -/
@[inline] def createAt (list s n fund size : UInt64) : SolanaM UInt8 := do
  let bump ← loadU8 s 160
  let seeds ← signerFor s n bump
  storeU64 list 32 seeds
  create list fund size
  return bump

/-! ### Accounts of this program -/

/-- Owner, exact size and magic. -/
@[noinline] def owned (a : AccountView) (program : Ptr) (size magic err : UInt64) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a) program) err
  SolanaM.require ((← AccountView.dataLen a) == size) err
  let d := AccountView.dataPtr a
  SolanaM.require ((← loadU64 d 0) == magic) err
  return d

/-- An observation record at the address of its own venue, mint, pool and signer. -/
@[noinline] def recordOf (a : AccountView) (program : Ptr) : SolanaM Ptr := do
  let d ← owned a program recordSize recordMagic errRecord
  let venue ← loadU16 d Rec.venue
  let packed := packTag (recordTag + venue.toUInt32 * 65536) (← loadU8 d Rec.bump)
  let diff ← recordDiff packed d program (AccountView.keyPtr a)
  SolanaM.require (diff == 0) errAddress
  let tail ← loadU64 d Rec.signerMask
  SolanaM.require (tail >>> 8 <= 1) errReserved
  return d

@[noinline] def requireCleanRef (d : Ptr) : SolanaM Unit := do
  let a ← loadU64 d Ref.reserved
  let b ← loadU32 d (Ref.reserved + 8)
  SolanaM.require (a == 0 && b == 0) errReserved
  SolanaM.require ((← loadU8 d Ref.flags) <= FLAG_TWO_HOP) errReserved

/-- A mint reference at the address of its own mint. `errors` = owner error + 2^32 * address error. -/
@[noinline] def mintRefOf (a : AccountView) (program : Ptr) (errors : UInt64) : SolanaM Ptr := do
  let d ← owned a program mintRefSize mintRefMagic (errors &&& 0xffffffff)
  let packed := packTag mintRefTag (← loadU8 d Ref.bump)
  let diff ← seedDiff packed (d + Ref.mint) 32 program (AccountView.keyPtr a)
  SolanaM.require (diff == 0) (errors >>> 32)
  requireCleanRef d
  return d

abbrev ownReference : UInt64 := 1025 + 1024 * 4294967296
abbrev wsolReference : UInt64 := 1023 + 1023 * 4294967296
abbrev predecessorReference : UInt64 := 1036 + 1036 * 4294967296

end PerpUpG0003.Feed
