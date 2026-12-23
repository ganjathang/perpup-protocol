/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Test program. Forwards one instruction and signs for its first account, which must be the
  program-derived address `[tag, key, index u16, bump]` of the program this binary runs as. At the
  Curve id it stands in for the Curve, at another id for a program that holds the operator role.
  Accounts: [derived signer, forwarded accounts, target program]. Every forwarded account keeps the
  privileges it arrived with. Data: [tag 4, key 32, index 2, bump 1, forwarded data].
-/
import PerpUpG0003.Register.Support

open LeanSVM LeanSVM.CPI PerpUpG0003.Register

namespace PerpUpG0003.RegisterTest.Proxy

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

/-! The list holds 25 accounts and, from byte 200, the accounts whose infos are passed on. For a
    repeated account the second half names account 0: the runtime finds infos by key, so a repeated
    one is not needed, and the compiler can follow an entry only if it does not depend on input. -/

@[noinline] def collectAny (cur arr infos : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    if marker == ABI.nonDupMarker then
      storeU64 arr (8 * i) next
      storeU64 infos (8 * i) next
    else
      storeU64 arr (8 * i) (← loadU64 arr (8 * (marker.toUInt64 &&& 15)))
      storeU64 infos (8 * i) (← acc arr 0)
    collectAny next arr infos (i + 1) count
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

/-- Entry `i` of the forwarded call, if there is one; `slot` is its place in the list. -/
@[noinline] def forwardEntry (slot entry info i count : UInt64) : SolanaM Unit := do
  if i < count then
    let a ← acc slot 0
    let w ← AccountView.isWritable a
    let s ← AccountView.isSigner a
    writeMeta entry a (if w then 1 else 0) (if s then 1 else 0)
    writeAccountInfo info (← loadU64 slot 200)

/-- Metas at `buf + 40`, infos at `buf + 440`. -/
@[noinline] def forwardEntries (arr buf count : UInt64) : SolanaM Unit := do
  forwardEntry (arr + 0) (buf + 40) (buf + 440) 0 count
  forwardEntry (arr + 8) (buf + 56) (buf + 496) 1 count
  forwardEntry (arr + 16) (buf + 72) (buf + 552) 2 count
  forwardEntry (arr + 24) (buf + 88) (buf + 608) 3 count
  forwardEntry (arr + 32) (buf + 104) (buf + 664) 4 count
  forwardEntry (arr + 40) (buf + 120) (buf + 720) 5 count
  forwardEntry (arr + 48) (buf + 136) (buf + 776) 6 count
  forwardEntry (arr + 56) (buf + 152) (buf + 832) 7 count
  forwardEntry (arr + 64) (buf + 168) (buf + 888) 8 count
  forwardEntry (arr + 72) (buf + 184) (buf + 944) 9 count
  forwardEntry (arr + 80) (buf + 200) (buf + 1000) 10 count
  forwardEntry (arr + 88) (buf + 216) (buf + 1056) 11 count
  forwardEntry (arr + 96) (buf + 232) (buf + 1112) 12 count
  forwardEntry (arr + 104) (buf + 248) (buf + 1168) 13 count
  forwardEntry (arr + 112) (buf + 264) (buf + 1224) 14 count
  forwardEntry (arr + 120) (buf + 280) (buf + 1280) 15 count
  forwardEntry (arr + 128) (buf + 296) (buf + 1336) 16 count
  forwardEntry (arr + 136) (buf + 312) (buf + 1392) 17 count
  forwardEntry (arr + 144) (buf + 328) (buf + 1448) 18 count
  forwardEntry (arr + 152) (buf + 344) (buf + 1504) 19 count
  forwardEntry (arr + 160) (buf + 360) (buf + 1560) 20 count

/-- `count` must be a literal at every use: the compiler bounds the buffer by it. -/
@[inline] def forwardWith (arr data len count : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 1880
  let seeds := buf + 1784
  forwardEntries arr buf count
  storeU8 buf 49 1
  part seeds 0 data 4
  part seeds 1 (data + 4) 32
  part seeds 2 (data + 36) 2
  part seeds 3 (data + 38) 1
  storeU64 seeds 64 seeds
  storeU64 seeds 72 4
  writeInstruction buf (AccountView.keyPtr (← acc arr count)) (buf + 40) count (data + 39) (len - 39)
  let rc ← sysInvokeSignedC buf (buf + 440) count (buf + 1848) 1
  SolanaM.require (rc == 0) rc

@[noinline] def forward2 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 2
@[noinline] def forward3 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 3
@[noinline] def forward5 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 5
@[noinline] def forward6 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 6
@[noinline] def forward7 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 7
@[noinline] def forward8 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 8
@[noinline] def forward13 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 13
@[noinline] def forward21 (arr data len : UInt64) : SolanaM Unit := forwardWith arr data len 21

/-- Account counts of the forwarded instructions and, for the shape cases, one more or less: 2, 3,
    5 to 8, 13, and 21 for a proposal with three components. -/
def entrypoint (raw : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 40) 1998
  let arr ← stackAlloc 400
  storeU64 arr 0 a0
  storeU64 arr 200 a0
  if n == 3 then
    collectAny a0 arr (arr + 200) 1 3
    forward2 arr ix.ptr ix.len
  else if n == 4 then
    collectAny a0 arr (arr + 200) 1 4
    forward3 arr ix.ptr ix.len
  else if n == 6 then
    collectAny a0 arr (arr + 200) 1 6
    forward5 arr ix.ptr ix.len
  else if n == 7 then
    collectAny a0 arr (arr + 200) 1 7
    forward6 arr ix.ptr ix.len
  else if n == 8 then
    collectAny a0 arr (arr + 200) 1 8
    forward7 arr ix.ptr ix.len
  else if n == 9 then
    collectAny a0 arr (arr + 200) 1 9
    forward8 arr ix.ptr ix.len
  else if n == 14 then
    collectAny a0 arr (arr + 200) 1 14
    forward13 arr ix.ptr ix.len
  else if n == 22 then
    collectAny a0 arr (arr + 200) 1 22
    forward21 arr ix.ptr ix.len
  else SolanaM.fail 1998

end PerpUpG0003.RegisterTest.Proxy
