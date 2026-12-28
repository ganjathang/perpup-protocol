/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Account collection, records, checked arithmetic, clock order, address derivation and funded
  creation. Outlined helpers keep at most five explicit arguments (lean-svm calling convention).
-/
import LeanSVM
import PerpUpG0004.Curve.Layout
import PerpUpG0004.Curve.Ids

open LeanSVM LeanSVM.CPI

namespace PerpUpG0004.Curve

/-! ### Keys and accounts -/

@[inline] def acc (arr : Ptr) (i : UInt64) : SolanaM AccountView :=
  loadU64 arr (8 * i)

@[inline] def keyAt (arr : Ptr) (i : UInt64) : SolanaM Ptr := do
  return AccountView.keyPtr (← acc arr i)

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

/-- The zero key is the id of the system program. -/
@[inline] def systemKey (p : Ptr) : SolanaM Bool :=
  keyIs p 0 0 0 0

@[inline] def tokenKey (p : Ptr) : SolanaM Bool :=
  keyIs p TOKEN_PROGRAM_0 TOKEN_PROGRAM_1 TOKEN_PROGRAM_2 TOKEN_PROGRAM_3

@[inline] def quoteKey (p : Ptr) : SolanaM Bool :=
  keyIs p QUOTE_MINT_0 QUOTE_MINT_1 QUOTE_MINT_2 QUOTE_MINT_3

@[inline] def registerKey (p : Ptr) : SolanaM Bool :=
  keyIs p REGISTER_PROGRAM_0 REGISTER_PROGRAM_1 REGISTER_PROGRAM_2 REGISTER_PROGRAM_3

@[inline] def incineratorKey (p : Ptr) : SolanaM Bool :=
  keyIs p INCINERATOR_0 INCINERATOR_1 INCINERATOR_2 INCINERATOR_3

@[noinline] def requireSigner (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner a) Err.missingRequiredSignature

@[noinline] def requireWritable (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable a) errMalformed

@[noinline] def requireSystem (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← systemKey (AccountView.keyPtr a)) errMalformed

@[noinline] def requireToken (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← tokenKey (AccountView.keyPtr a)) errMalformed

@[noinline] def requireQuote (a : AccountView) : SolanaM Unit := do
  SolanaM.require (← quoteKey (AccountView.keyPtr a)) errMalformed

@[noinline] def requireKey (a : AccountView) (key : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr a) key) err

@[noinline] def absent (a : AccountView) : SolanaM Bool := do
  return (← AccountView.dataLen a) == 0 && (← systemKey (AccountView.ownerPtr a))

/-! ### Account collection. `alias` is `position * 256 + earlier position` of the one permitted
    alias (section 0), or 0. Every other repeated account is refused. -/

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

@[noinline] def collectLoop (cur arr : Ptr) (i count alias : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    if marker == ABI.nonDupMarker then
      storeU64 arr (8 * i) next
    else
      SolanaM.require (i * 256 + marker.toUInt64 == alias) errMalformed
      -- The mask gives the compiler a bound; the earlier position is 7.
      storeU64 arr (8 * i) (← loadU64 arr (8 * (alias &&& 15)))
    collectLoop next arr (i + 1) count alias
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

@[noinline] def collect (a0 arr : Ptr) (count alias : UInt64) : SolanaM Unit := do
  storeU64 arr 0 a0
  collectLoop a0 arr 1 count alias

@[noinline] def clearKey (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0
  storeU64 p 8 0
  storeU64 p 16 0
  storeU64 p 24 0

/-! ### Arithmetic and clock. Signed timestamps are compared after flipping the sign bit. -/

@[noinline] def add (a b : UInt64) : SolanaM UInt64 := do
  let sum := a + b
  SolanaM.require (sum >= a) errOverflow
  return sum

abbrev signBit : UInt64 := 0x8000000000000000

@[inline] def readClock (clock : Ptr) : SolanaM Unit := do
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc

@[noinline] def currentTime : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  readClock clock
  loadU64 clock 32

/-- Requires `now - since >= delay` as signed 64-bit times. -/
@[noinline] def requireElapsed (now since delay err : UInt64) : SolanaM Unit := do
  let n := now ^^^ signBit
  let s := since ^^^ signBit
  SolanaM.require (n >= s && n - s >= delay) err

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

/-- 0 iff `target` is the address of `[tag, key, index, bump]` under `program`. -/
@[noinline] def indexedDiff (packed key : UInt64) (index : UInt16) (program target : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc 168
  addressTail s packed.toUInt32 (packed >>> 32).toUInt8
  storeU16 s 8 index
  part (s + 40) 0 s 4
  part (s + 40) 1 key 32
  part (s + 40) 2 (s + 8) 2
  part (s + 40) 3 (s + 4) 1
  part (s + 40) 4 program 32
  part (s + 40) 5 (s + 16) 21
  let rc ← sysSha256 (s + 40) 6 (s + 136)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (s + 136) target) then return 0 else return 1

/-- 0 iff `target` is the address of `["rcfg", bump]` under `program`. -/
@[noinline] def configDiff (bump : UInt8) (program target : Ptr) : SolanaM UInt64 := do
  let s ← stackAlloc 136
  addressTail s configTag bump
  part (s + 40) 0 s 5
  part (s + 40) 1 program 32
  part (s + 40) 2 (s + 16) 21
  let rc ← sysSha256 (s + 40) 3 (s + 104)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (s + 104) target) then return 0 else return 1

/-! ### Records -/

/-- Owner, exact size and magic of a program account. -/
@[noinline] def record (a : AccountView) (owner : Ptr) (size magic err : UInt64) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a) owner) err
  SolanaM.require ((← AccountView.dataLen a) == size) err
  let d := AccountView.dataPtr a
  SolanaM.require ((← loadU64 d 0) == magic) err
  return d

@[noinline] def curveRecord (a : AccountView) (program : Ptr) : SolanaM Ptr := do
  let c ← record a program curveSize curveMagic errCurve
  let packed := packTag curveTag (← loadU8 c Crv.bump)
  SolanaM.require ((← indexedDiff packed (c + Crv.offer) (← loadU16 c Crv.epoch) program (AccountView.keyPtr a)) == 0) errCurve
  return c

@[noinline] def configRecord (a : AccountView) (err : UInt64) : SolanaM Ptr := do
  let owner := AccountView.ownerPtr a
  SolanaM.require (← registerKey owner) err
  let g ← record a owner configSize configMagic err
  SolanaM.require ((← configDiff (← loadU8 g Cfg.bump) owner (AccountView.keyPtr a)) == 0) err
  return g

@[noinline] def releaseRecord (a : AccountView) : SolanaM Ptr := do
  let owner := AccountView.ownerPtr a
  SolanaM.require (← registerKey owner) errRelease
  record a owner releaseSize releaseMagic errRelease

/-! ### Token accounts -/

@[inline] def balance (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) Tok.amount

@[inline] def supply (a : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr a) Mint.supply

@[noinline] def isTokenAccount (a : AccountView) : SolanaM Bool := do
  return (← tokenKey (AccountView.ownerPtr a)) && (← AccountView.dataLen a) == tokenSize

/-- An initialised, unfrozen classic token account of `mint`. -/
@[noinline] def tokenAccount (a : AccountView) (mint : Ptr) (err : UInt64) : SolanaM Ptr := do
  SolanaM.require (← isTokenAccount a) err
  let d := AccountView.dataPtr a
  SolanaM.require (← pubkeyEq d mint) err
  SolanaM.require ((← loadU8 d Tok.state) == 1) err
  return d

/-- As `tokenAccount`, without delegate and close authority. -/
@[noinline] def plainAccount (a : AccountView) (mint : Ptr) (err : UInt64) : SolanaM Ptr := do
  let d ← tokenAccount a mint err
  SolanaM.require ((← loadU32 d Tok.delegate) == 0) err
  SolanaM.require ((← loadU32 d Tok.closeAuthority) == 0) err
  return d

/-- Destination of a trade: nobody could use what arrives under one of the refused authorities. -/
@[noinline] def userAccount (a : AccountView) (mint curve program : Ptr) : SolanaM Unit := do
  let owner := (← plainAccount a mint errUserToken) + Tok.owner
  SolanaM.require (!(← pubkeyEq owner curve)) errUserToken
  SolanaM.require (!(← pubkeyEq owner program)) errUserToken
  SolanaM.require (!(← systemKey owner)) errUserToken
  SolanaM.require (!(← incineratorKey owner)) errUserToken
  SolanaM.require (!(← pubkeyEq owner (AccountView.keyPtr a))) errUserToken

/-! ### Seeds, canonical search and funded creation.
    A seed block `s` (184 bytes) holds the tag at 0, the bump at 4, the seed vector at 16, the
    signer vector at 112, the found address at 128, its bump at 160 and an index at 168. -/

abbrev seedBlock : UInt64 := 184

@[inline] def seedKey (s : Ptr) (tag : UInt32) (key : Ptr) : SolanaM Unit := do
  storeU32 s 0 tag
  part (s + 16) 0 s 4
  part (s + 16) 1 key 32

@[inline] def seedIndex (s : Ptr) (index : UInt16) : SolanaM Unit := do
  storeU16 s 168 index
  part (s + 16) 2 (s + 168) 2

/-- Signer vector for the first `n` seeds (a literal) and `bump`. -/
@[inline] def signerFor (s n : UInt64) (bump : UInt8) : SolanaM Ptr := do
  storeU8 s 4 bump
  part (s + 16) n (s + 4) 1
  storeU64 s 112 (s + 16)
  storeU64 s 120 (n + 1)
  return s + 112

/-- Signer vector of the curve with record `c`. -/
@[inline] def curveSigner (s c : Ptr) : SolanaM Ptr := do
  seedKey s curveTag (c + Crv.offer)
  part (s + 16) 2 (c + Crv.epoch) 2
  signerFor s 3 (← loadU8 c Crv.bump)

/-- `rentBase + rentPerByte * size`; `size` is a nonzero literal at every use. -/
@[inline] def fundTarget (rentBase rentPerByte size : UInt64) : SolanaM UInt64 := do
  SolanaM.require (rentPerByte <= 0xffffffffffffffff / size) errOverflow
  add rentBase (rentPerByte * size)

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

/-! What a creation needs, as words: payer @0, system program @8, new owner @16, program @24,
    seed key of what belongs to the curve @32, `rentBase` @40, `rentPerByte` @48; one bump per account from @56 on; and the offer, the
    seed key of the curve itself, @64. The compiler follows an address into the block, not one stored in it.
    An instruction first checks every address, then every funding, and only then creates. -/
namespace New
  abbrev payer       : UInt64 := 0
  abbrev system      : UInt64 := 8
  abbrev owner       : UInt64 := 16
  abbrev program     : UInt64 := 24
  abbrev key         : UInt64 := 32
  abbrev rentBase    : UInt64 := 40
  abbrev rentPerByte : UInt64 := 48
  abbrev bumps       : UInt64 := 56
  abbrev offer       : UInt64 := 64
  abbrev block       : UInt64 := 96
end New

/-- `target` is unused and is the canonical address of the first `n` seeds; returns the bump. -/
@[inline] def findSeeds (s n program : UInt64) (target : AccountView) (err : UInt64) : SolanaM UInt8 := do
  let rc ← sysTryFindProgramAddress (s + 16) n program (s + 128) (s + 160)
  SolanaM.require (rc == 0) err
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (s + 128)) err
  loadU8 s 160

@[inline] def packIndex (tag : UInt32) (index : UInt16) : UInt64 :=
  tag.toUInt64 ||| (index.toUInt64 <<< 32)

/-- `target` is the unused canonical address of `[tag, key]`; returns the bump. -/
@[noinline] def checkEscrow (new : Ptr) (target : AccountView) (tag : UInt32) (err : UInt64) : SolanaM UInt8 := do
  let s ← stackAlloc seedBlock
  seedKey s tag (← loadU64 new New.key)
  let bump ← findSeeds s 2 (← loadU64 new New.program) target err
  SolanaM.require (← absent target) err
  return bump

/-- The same for `[tag, key, index]` with a key of its own, `packed` as in `packIndex`. -/
@[noinline] def checkIndexed (new key : Ptr) (target : AccountView) (packed err : UInt64) : SolanaM UInt8 := do
  let s ← stackAlloc seedBlock
  seedKey s packed.toUInt32 key
  seedIndex s (packed >>> 32).toUInt16
  let bump ← findSeeds s 3 (← loadU64 new New.program) target err
  SolanaM.require (← absent target) err
  return bump

/-- The funding target fits, and the address will hold something: the runtime deletes an account
    without lamports instead of rejecting it for rent. -/
@[inline] def checkFunding (new : Ptr) (target : AccountView) (size : UInt64) : SolanaM Unit := do
  let fund ← fundTarget (← loadU64 new New.rentBase) (← loadU64 new New.rentPerByte) size
  SolanaM.require ((← AccountView.lamports target) != 0 || fund != 0) errUnfunded

/-- The payer adds what is missing up to `fund`. -/
@[noinline] def fundAddress (payer target system : AccountView) (fund : UInt64) : SolanaM Unit := do
  let held ← AccountView.lamports target
  if held < fund then systemTransfer system payer target (fund - held)

/-- Needs `checkFunding` for the same `size`; so the sum below cannot overflow. -/
@[inline] def createSigned (new : Ptr) (target : AccountView) (size : UInt64) (seeds : Ptr) : SolanaM Unit := do
  let system ← loadU64 new New.system
  let fund := (← loadU64 new New.rentBase) + (← loadU64 new New.rentPerByte) * size
  fundAddress (← loadU64 new New.payer) target system fund
  allocateSigned system target size seeds
  assignSigned system target (← loadU64 new New.owner) seeds

/-- Token account at `[tag, key]`; `bump` as returned by `checkEscrow`. -/
@[noinline] def createEscrow (new : Ptr) (target : AccountView) (tag : UInt32) (bump : UInt8) : SolanaM Unit := do
  let s ← stackAlloc seedBlock
  seedKey s tag (← loadU64 new New.key)
  createSigned new target tokenSize (← signerFor s 2 bump)

/-! Accounts at `[tag, key, index]`, one function per size: the certified creation needs a
    literal. `bump` as returned by `checkIndexed`. -/

@[inline] def createIndexed (new key : Ptr) (target : AccountView) (packed : UInt64) (bump : UInt8) (size : UInt64) :
    SolanaM Unit := do
  let s ← stackAlloc seedBlock
  seedKey s packed.toUInt32 key
  seedIndex s (packed >>> 32).toUInt16
  createSigned new target size (← signerFor s 3 bump)

@[noinline] def createCurve (new : Ptr) (target : AccountView) (packed : UInt64) (bump : UInt8) : SolanaM Unit :=
  createIndexed new (new + New.offer) target packed bump curveSize

@[noinline] def createMint (new : Ptr) (target : AccountView) (packed : UInt64) (bump : UInt8) : SolanaM Unit := do
  createIndexed new (← loadU64 new New.key) target packed bump mintSize

end PerpUpG0004.Curve
