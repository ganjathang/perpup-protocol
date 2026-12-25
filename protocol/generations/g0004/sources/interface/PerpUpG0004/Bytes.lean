-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.MemBytes
import LeanSVM.Verify.World

/-!
Reading back little-endian numbers and keys from instruction data that a list of bytes describes.
-/
set_option autoImplicit false

namespace PerpUpG0004.Bytes
open LeanSVM LeanSVM.Verify

def data (bytes : List UInt8) : ByteArray := ⟨bytes.toArray⟩

theorem read (l : List UInt8) (i : Nat) : byteArrayRead (data l) i = l.getD i 0 := by
  unfold byteArrayRead data
  have size : (⟨l.toArray⟩ : ByteArray).size = l.length := by simp [ByteArray.size]
  rw [List.getD_eq_getElem?_getD]
  split
  · next h =>
    rw [List.getElem?_eq_getElem (size ▸ h)]
    exact List.getElem_toArray _
  · next h =>
    rw [List.getElem?_eq_none (Nat.le_of_not_lt (size ▸ h))]
    rfl

theorem read_skip (pre l : List UInt8) (i n : Nat) (h : pre.length = n) :
    byteArrayRead (data (pre ++ l)) (n + i) = byteArrayRead (data l) i := by
  subst h
  simp [read, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem readU64_skip (pre l : List UInt8) (i n : Nat) (h : pre.length = n) :
    byteArrayReadU64 (data (pre ++ l)) (n + i) = byteArrayReadU64 (data l) i := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, read_skip pre l _ n h]

theorem readU64_head (v : UInt64) (post : List UInt8) :
    byteArrayReadU64 (data (u64ToLeBytes v ++ post)) 0 = v := by
  refine MemBytes.byteArrayReadU64_of_word fun k hk => ?_
  rw [Nat.zero_add, read]
  match k, hk with
  | 0, _ => simp [u64ToLeBytes, u64Byte]
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- A number that follows `n` bytes. -/
theorem readU64_at (pre post : List UInt8) (v : UInt64) (n : Nat) (h : pre.length = n) :
    byteArrayReadU64 (data (pre ++ (u64ToLeBytes v ++ post))) n = v := by
  have := readU64_skip pre (u64ToLeBytes v ++ post) 0 n h
  rw [Nat.add_zero] at this
  rw [this, readU64_head]

/-- A key that follows `n` bytes. -/
theorem readPubkey_at (pre post : List UInt8) (k : Pubkey) (n : Nat) (h : pre.length = n) :
    byteArrayReadPubkey (data (pre ++ (pubkeyToBytes k ++ post))) n = k := by
  have word : ∀ (a b : List UInt8) (v : UInt64) (m : Nat), a.length = m →
      pre ++ (pubkeyToBytes k ++ post) = a ++ (u64ToLeBytes v ++ b) →
      byteArrayReadU64 (data (pre ++ (pubkeyToBytes k ++ post))) m = v := by
    intro a b v m len same
    rw [same, readU64_at a b v m len]
  unfold byteArrayReadPubkey
  rw [word pre (u64ToLeBytes k.w1 ++ u64ToLeBytes k.w2 ++ u64ToLeBytes k.w3 ++ post) k.w0 n h,
    word (pre ++ u64ToLeBytes k.w0) (u64ToLeBytes k.w2 ++ u64ToLeBytes k.w3 ++ post) k.w1 (n + 8),
    word (pre ++ u64ToLeBytes k.w0 ++ u64ToLeBytes k.w1) (u64ToLeBytes k.w3 ++ post) k.w2 (n + 16),
    word (pre ++ u64ToLeBytes k.w0 ++ u64ToLeBytes k.w1 ++ u64ToLeBytes k.w2) post k.w3 (n + 24)]
  all_goals simp [pubkeyToBytes, u64ToLeBytes, h]

end PerpUpG0004.Bytes
