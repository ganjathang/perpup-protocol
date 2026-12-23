/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Account lists of the test programs.
-/
import PerpUpG0003.Curve.Support

open LeanSVM LeanSVM.CPI PerpUpG0003.Curve

namespace PerpUpG0003.CurveTest

/-! The list holds 24 accounts and, from byte 512, the accounts whose infos are passed on. For a
    repeated account the second half names account 0: the runtime finds infos by key, and the
    compiler can follow an entry only if it does not depend on input. -/

abbrev listSize : UInt64 := 1024

@[noinline] def collectAny (cur arr : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    let position := 8 * (i &&& 63)
    if marker == ABI.nonDupMarker then
      storeU64 arr position next
      storeU64 arr (512 + position) next
    else
      storeU64 arr position (← loadU64 arr (8 * (marker.toUInt64 &&& 63)))
      storeU64 arr (512 + position) (← acc arr 0)
    collectAny next arr (i + 1) count
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

@[inline] def collectAll (a0 arr : Ptr) (count : UInt64) : SolanaM Unit := do
  storeU64 arr 0 a0
  storeU64 arr 512 a0
  collectAny a0 arr 1 count

/-! The Wrapper's list has no repeated account, so one half is enough. -/

@[noinline] def collectDistinct (cur arr : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    SolanaM.require (marker == ABI.nonDupMarker) 1497
    storeU64 arr (8 * (i &&& 31)) next
    collectDistinct next arr (i + 1) count
  else return ()
termination_by (count - i).toNat
decreasing_by exact loop_step h

/-- Meta and info of the account at `slot` with the privileges it arrived with. -/
@[noinline] def forwarded (slot entry info : UInt64) : SolanaM Unit := do
  let a ← acc slot 0
  let w ← AccountView.isWritable a
  let s ← AccountView.isSigner a
  writeMeta entry a (if w then 1 else 0) (if s then 1 else 0)
  writeAccountInfo info a

end PerpUpG0003.CurveTest
