/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Reading accounts, word loops and the search of canonical addresses.
  Outlined helpers keep at most five explicit arguments (lean-svm calling convention).
-/
import LeanSVM
import PerpUpG0003.Verifier.Layout
import PerpUpG0003.Verifier.Ids

open LeanSVM LeanSVM.CPI

namespace PerpUpG0003.Verifier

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

@[noinline] def requireSame (a b : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq a b) err

/-- Byte `at_` of `p` as a word: the pinned compiler cannot certify a comparison of two bytes. -/
@[inline] def byteAt (p at_ : UInt64) : SolanaM UInt64 := do
  return (← loadU8 (p + at_) 0).toUInt64

@[noinline] def requireWord (p at_ value err : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 (p + at_) 0) == value) err

/-- Owned by `owner`, exactly `size` bytes long and starting with this four-byte magic. -/
@[noinline] def requireForm (a : AccountView) (owner size : UInt64) (magic : UInt32) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr a) owner) err
  SolanaM.require ((← AccountView.dataLen a) == size) err
  SolanaM.require ((← loadU32 (AccountView.dataPtr a) 0) == magic) err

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

@[noinline] def requireReadOnly (a : AccountView) : SolanaM Unit := do
  SolanaM.require (!(← AccountView.isWritable a)) errPrivilege
  SolanaM.require (!(← AccountView.isSigner a)) errPrivilege

@[noinline] def collectLoop (cur arr : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    SolanaM.require ((← rawLoadU8 next) == ABI.nonDupMarker) errMalformed
    requireReadOnly next
    storeU64 arr (8 * i) next
    collectLoop next arr (i + 1) count
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

/-- Distinct accounts, every one read-only and not signing (9). -/
@[noinline] def collect (a0 arr : Ptr) (count : UInt64) : SolanaM Unit := do
  requireReadOnly a0
  storeU64 arr 0 a0
  collectLoop a0 arr 1 count

/-- Bitwise or of `acc` and the words `i` to `n - 1` from `p` on. -/
@[noinline] def orLoop (p i n acc : UInt64) : SolanaM UInt64 := do
  if _h : i < n then
    let word ← loadU64 p (8 * i)
    orLoop p (i + 1) n (acc ||| word)
  else return acc
termination_by (n - i).toNat
decreasing_by exact loop_step _h

@[noinline] def requireZero (p n err : UInt64) : SolanaM Unit := do
  SolanaM.require ((← orLoop p 0 n 0) == 0) err

/-- Slot @0 and unix time @32 of the clock. -/
@[noinline] def readClock (out : Ptr) : SolanaM Unit := do
  let rc ← sysGetClock out
  SolanaM.require (rc == 0) rc

/-! ### Addresses. A seed block `s` (120 bytes) holds the tag at 0, an index at 8, the seed vector
    at 16 (four entries), the address found at 80 and its bump at 112. -/

abbrev seedBlock : UInt64 := 120

@[inline] def part (vec : Ptr) (i p len : UInt64) : SolanaM Unit := do
  storeU64 vec (16 * i) p
  storeU64 vec (16 * i + 8) len

@[inline] def seedStart (s : Ptr) (tag : UInt32) (key : Ptr) : SolanaM Unit := do
  storeU32 s 0 tag
  part (s + 16) 0 s 4
  part (s + 16) 1 key 32

/-- Searches the canonical address of the first `n` seeds (a literal), as a client does. -/
@[inline] def search (s n program err : UInt64) : SolanaM Unit := do
  let rc ← sysTryFindProgramAddress (s + 16) n program (s + 80) (s + 112)
  SolanaM.require (rc == 0) err

/-- `target` is the canonical address of `[tag, key]` under `program`. Returns its bump. -/
@[noinline] def canonical (tag : UInt32) (key program target err : UInt64) : SolanaM UInt64 := do
  let s ← stackAlloc seedBlock
  seedStart s tag key
  search s 2 program err
  requireSame (s + 80) target err
  byteAt s 112

/-! ### Addresses with a bump stored by the FEED, which searched it: one sha256 -/

@[inline] def seedsDiff (vec n bump program target : UInt64) : SolanaM UInt64 := do
  let m ← stackAlloc 56
  storeU64 m 0 0x446d6172676f7250 -- "ProgramD"
  storeU64 m 8 0x6441646576697265 -- "erivedAd"
  storeU32 m 16 0x73657264 -- "dres"
  storeU8 m 20 0x73 -- "s"
  part vec n bump 1
  part vec (n + 1) program 32
  part vec (n + 2) m 21
  let rc ← sysSha256 vec (n + 3) (m + 24)
  SolanaM.require (rc == 0) rc
  if (← pubkeyEq (m + 24) target) then return 0 else return 1

end PerpUpG0003.Verifier
