/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Instructions written out in full, for the theorems that an instruction is accepted: a chain with a handful of accounts, their data
  given field by field, and how a field reads once the loader has laid the account out.
-/
import PerpUpG0004.LoaderListed
import PerpUpG0004.LpSteps
import LeanSVM.Verify.ConstructiveTokenOpsAuto
import LeanSVM.Verify.CryptoPda

set_option autoImplicit false

namespace PerpUpG0004.Loader.Example

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Payment PerpUpG0004.Loader
open LeanSVM.Verify.ConstructiveTokenOpsAuto (CanonicalBump)
open PerpUpG0004.LpSteps (tokenProgram)

/-! ### Accounts with given fields -/

/-- The fields in the order of their offsets, with zeros between them and up to the length `n`. -/
def fill (n : Nat) : Nat → List (Nat × List UInt8) → List UInt8
  | p, [] => List.replicate (n - p) 0
  | p, (o, b) :: r => List.replicate (o - p) 0 ++ (b ++ fill n (o + b.length) r)

def record (n : Nat) (fields : List (Nat × List UInt8)) : ByteArray := ⟨⟨fill n 0 fields⟩⟩

/-- A token account with a balance, and a mint with six decimals and a supply. -/
def tokens (key mint owner : Pubkey) (amount : UInt64) : ChainAcct :=
  ⟨key, tokenProgram, 2039280, record 165 [(0, pubkeyToBytes mint), (32, pubkeyToBytes owner), (64, u64ToLeBytes amount), (108, [1])], false⟩
def coin (key : Pubkey) (supply : UInt64) : ChainAcct :=
  ⟨key, tokenProgram, 1461600, record 82 [(36, u64ToLeBytes supply), (44, [6, 1])], false⟩

/-- The chain that stores these accounts and no others. -/
def chainOf (l : List ChainAcct) (slot time : UInt64) : Chain where
  accts k := l.find? fun a => decide (a.key = k)
  slot := slot
  unixTimestamp := time
  keysConsistent _ _ h := of_decide_eq_true (List.find?_some (p := fun a : ChainAcct => decide (a.key = _)) h)

/-! ### Reading them -/

variable {x : Instr} {s : SvmState} {a : UInt64} {i : Nat}

theorem quad_is (h : Shows x s a i) {o v : UInt64} (g : o.toNat + 8 ≤ (x.account i).data.size ∧ byteArrayReadU64 (x.account i).data o.toNat = v) :
    s.readU64 (a + 88 + o) = v := (h.word g.1).trans g.2
theorem name_is (h : Shows x s a i) {o : UInt64} {v : Pubkey}
    (g : o.toNat + 32 ≤ (x.account i).data.size ∧ byteArrayReadPubkey (x.account i).data o.toNat = v) : readPubkey s (a + 88 + o) = v :=
  (h.name g.1).trans g.2
theorem byte_is (h : Shows x s a i) {o : UInt64} {v : UInt8} (g : o.toNat < (x.account i).data.size ∧ byteArrayRead (x.account i).data o.toNat = v) :
    s.readU8 (a + 88 + o) = v := (h.byte g.1).trans g.2
theorem half_is (h : Shows x s a i) {o : UInt64} {v : UInt32} (g : o.toNat + 4 ≤ (x.account i).data.size ∧ byteArrayReadU32 (x.account i).data o.toNat = v) :
    s.readU32 (a + 88 + o) = v := (MemBytes.readU32_byteArray_at_of_mem g.1 h.bytes).trans g.2

/-- The same at the beginning of the data. -/
theorem word_first (h : Shows x s a i) {v : UInt64} (g : 8 ≤ (x.account i).data.size ∧ byteArrayReadU64 (x.account i).data 0 = v) : s.readU64 (a + 88) = v := by
  rw [← UInt64.add_zero (a + 88)]; exact quad_is h (o := 0) ⟨by have : (0 : UInt64).toNat = 0 := rfl; omega, g.2⟩
theorem name_first (h : Shows x s a i) {v : Pubkey} (g : 32 ≤ (x.account i).data.size ∧ byteArrayReadPubkey (x.account i).data 0 = v) :
    readPubkey s (a + 88) = v := by
  rw [← UInt64.add_zero (a + 88)]; exact name_is h (o := 0) ⟨by have : (0 : UInt64).toNat = 0 := rfl; omega, g.2⟩
theorem half_first (h : Shows x s a i) {v : UInt32} (g : 4 ≤ (x.account i).data.size ∧ byteArrayReadU32 (x.account i).data 0 = v) : s.readU32 (a + 88) = v := by
  rw [← UInt64.add_zero (a + 88)]; exact half_is h (o := 0) ⟨by have : (0 : UInt64).toNat = 0 := rfl; omega, g.2⟩

/-- Two bytes of an epoch. -/
theorem pair_is (h : Shows x s a i) {o : UInt64} {v w : UInt8} (g : (o.toNat < (x.account i).data.size ∧ byteArrayRead (x.account i).data o.toNat = v) ∧
    (o + 1).toNat < (x.account i).data.size ∧ byteArrayRead (x.account i).data (o + 1).toNat = w) : s.readBytes (a + 88 + o) 2 = [v, w] := by
  have h1 := byte_is h g.1
  have h2 := byte_is h g.2
  rw [← UInt64.add_assoc] at h2
  simp only [SvmState.readBytes, h1, h2]

theorem size_is (h : Shows x s a i) {v : UInt64} (g : (x.account i).data.size = v.toNat) : s.readU64 (a + 80) = v := UInt64.toNat_inj.mp (h.size.trans g)
theorem owner_is (h : Shows x s a i) {v : Pubkey} (g : (x.account i).owner = v) : readPubkey s (a + 40) = v := h.owner.trans g
theorem key_is (h : Shows x s a i) {v : Pubkey} (g : x.key i = v) : readPubkey s (a + 8) = v := h.key.trans g

/-! ### Addresses -/

/-- An address of the program, computed. -/
theorem lies_at {seed : List UInt8} {program key : Pubkey} (h : createProgramAddress seed program = key) :
    pdaDerive seed (pubkeyToBytes program) = pubkeyToBytes key := pdaDerive_eq_of_createProgramAddress _ _ _ h

/-- Bump 255 is the canonical one if no key exists for its address. -/
theorem found_first {seed : List UInt8} {program key : Pubkey} (h : createProgramAddress (seed ++ [255]) program = key)
    (off : Ed25519.isOffCurveBytes (pubkeyToBytes key) = true) : CanonicalBump seed (pubkeyToBytes program) (pubkeyToBytes key) 255 where
  positive := by decide
  derived := (lies_at h).symm
  offCurve := off
  highest b l l' := absurd l (by have : (255 : UInt8).toNat = 255 := rfl; omega)

end PerpUpG0004.Loader.Example
