/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Account collection, record validation, address derivation and funded creation.
  Outlined helpers keep at most five explicit arguments (lean-svm calling convention).
-/
import LeanSVM
import PerpUpG0003.Register.Layout
import PerpUpG0003.Register.Ids

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Register

/-! ### Keys and accounts -/

@[inline] def acc (arr : Ptr) (i : UInt64) : SolanaM AccountView :=
  loadU64 arr (8 * i)

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

/-- The zero key marks an absent entry; it is also the id of the system program. -/
@[inline] def zeroKey (p : Ptr) : SolanaM Bool :=
  keyIs p 0 0 0 0

@[inline] def tokenProgramKey (p : Ptr) : SolanaM Bool :=
  keyIs p TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

@[inline] def quoteMintKey (p : Ptr) : SolanaM Bool :=
  keyIs p QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3

@[inline] def loaderKey (p : Ptr) : SolanaM Bool :=
  keyIs p LOADER_V3_0 LOADER_V3_1 LOADER_V3_2 LOADER_V3_3

@[noinline] def clearKey (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0
  storeU64 p 8 0
  storeU64 p 16 0
  storeU64 p 24 0

@[noinline] def storeKeyWords (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Unit := do
  storeU64 p 0 w0
  storeU64 p 8 w1
  storeU64 p 16 w2
  storeU64 p 24 w3

@[noinline] def requireSignature (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner a) Err.missingRequiredSignature

@[noinline] def requireWritable (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable a) errMalformed

@[noinline] def requirePayer (a : AccountView) : SolanaM Unit := do
  requireSignature a
  requireWritable a

@[noinline] def requireSystem (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← zeroKey (AccountView.keyPtr a)) errMalformed

@[noinline] def absent (a : AccountView) : SolanaM Bool := do
  return (← AccountView.dataLen a) == 0 && (← zeroKey (AccountView.ownerPtr a))

/-! ### Account collection. `alias` is `position * 256 + earlier position` of the one permitted
    alias (section 0), or 0. Every other repeated account is refused. -/

@[noinline] def collectLoop (cur arr : Ptr) (i count alias : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    if marker == ABI.nonDupMarker then
      storeU64 arr (8 * i) next
    else
      SolanaM.require (i * 256 + marker.toUInt64 == alias) errMalformed
      -- The mask gives the compiler a bound; the earlier positions are 0 and 4.
      storeU64 arr (8 * i) (← loadU64 arr (8 * (alias &&& 15)))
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

/-! ### Clock. Signed timestamps are compared after flipping the sign bit; in that order an
    addition of a non-negative number overflows i64 exactly when it overflows u64. -/

abbrev signBit : UInt64 := 0x8000000000000000

@[inline] def readClock (clock : Ptr) : SolanaM Unit := do
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc

@[noinline] def currentSlot : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  readClock clock
  loadU64 clock 0

/-- `Clock.unix_timestamp` with the sign bit flipped. -/
@[noinline] def nowOrdered : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  readClock clock
  return (← loadU64 clock 32) ^^^ signBit

@[inline] def addTime (t delta : UInt64) : SolanaM UInt64 := do
  SolanaM.require (t <= 0xffffffffffffffff - delta) errTimeOverflow
  return t + delta

/-! ### Address checks with a known bump. One sha256 replaces `sol_create_program_address`, which
    the pinned compiler cannot certify. The off-curve test is not repeated: every bump used here
    was found canonically by the program that created the address, or belongs to an account that
    signs, which an on-curve hash value could do only with its discrete logarithm. -/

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

/-- 0 iff `target` is the address of `[tag, key, epoch, bump]` under `program`. -/
@[noinline] def epochSeedDiff (packed key : UInt64) (epoch : UInt16) (program target : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc 168
  addressTail s packed.toUInt32 (packed >>> 32).toUInt8
  storeU16 s 8 epoch
  part (s + 40) 0 s 4
  part (s + 40) 1 key 32
  part (s + 40) 2 (s + 8) 2
  part (s + 40) 3 (s + 4) 1
  part (s + 40) 4 program 32
  part (s + 40) 5 (s + 16) 21
  let rc ← sysSha256 (s + 40) 6 (s + 136)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (s + 136) target) then return 0 else return 1

/-! ### Canonical address search and creation.
    A seed block `s` (184 bytes) holds the tag at 0, the bump at 4, the seed vector at 16, the
    signer vector at 112, the found address at 128, its bump at 160 and an epoch at 168. -/

abbrev seedBlock : UInt64 := 184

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

/-! ### Records -/

/-- Owner, exact size and magic of a Register account. -/
@[noinline] def record (a : AccountView) (program : Ptr) (size magic err : UInt64) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a) program) err
  SolanaM.require ((← AccountView.dataLen a) == size) err
  let d := AccountView.dataPtr a
  SolanaM.require ((← loadU64 d 0) == magic) err
  return d

@[noinline] def configRecord (a : AccountView) (program : Ptr) : SolanaM Ptr := do
  let d ← record a program configSize configMagic errConfig
  let packed := packTag configTag (← loadU8 d Cfg.bump)
  let diff ← seedDiff packed d 0 program (AccountView.keyPtr a)
  SolanaM.require (diff == 0) errConfig
  return d

@[noinline] def operatorConfig (operator config : AccountView) (program : Ptr) : SolanaM Ptr := do
  requireSignature operator
  let d ← configRecord config program
  SolanaM.require (← pubkeyEq (AccountView.keyPtr operator) (d + Cfg.operator)) errNotOperator
  return d

@[noinline] def releaseRecord (a : AccountView) (program : Ptr) : SolanaM Ptr := do
  let r ← record a program releaseSize releaseMagic errReleaseRecord
  let packed := packTag releaseTag (← loadU8 r Rel.bump)
  let diff ← seedDiff packed (r + Rel.sequence) 8 program (AccountView.keyPtr a)
  SolanaM.require (diff == 0) errReleaseRecord
  return r

/-- An existing mint slot: its stored mint gives the address together with the stored bump. -/
@[noinline] def slotRecord (a : AccountView) (program : Ptr) : SolanaM Ptr := do
  let s ← record a program slotSize slotMagic errSlot
  let packed := packTag slotTag (← loadU8 s Slot.bump)
  let diff ← seedDiff packed (s + Slot.mint) 32 program (AccountView.keyPtr a)
  SolanaM.require (diff == 0) errSlot
  return s

@[noinline] def slotOfMint (a : AccountView) (mint program : Ptr) : SolanaM Ptr := do
  let s ← slotRecord a program
  SolanaM.require (← pubkeyEq (s + Slot.mint) mint) errSlot
  return s

end PerpUpG0003.Register
