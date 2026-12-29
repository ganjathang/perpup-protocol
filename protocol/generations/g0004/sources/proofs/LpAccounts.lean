/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The accounts of an instruction, by their position in the list on the stack, and what of an account stays when its bytes
  stay: a word, a key, a recorded length, and that it is a usable token account.
-/
import PerpUpG0004.LpSteps

set_option autoImplicit false

namespace PerpUpG0004.LpAccounts

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.CallFrame (Same)

/-- The account at position `i` of the list at `arr`. -/
abbrev role (s : SvmState) (arr i : UInt64) : UInt64 := s.readU64 (arr + 8 * i)

/-- The key of the account at position `i`. -/
def nameOf (s : SvmState) (arr i : UInt64) : Pubkey := readPubkey s (role s arr i + 8)

/-- The balance of a token account. -/
def held (s : SvmState) (account : UInt64) : UInt64 := s.readU64 (account + 88 + tokenAmount)

theorem write_same {s t : SvmState} {p v y : UInt64} (e : t.mem y = s.mem y) : (t.writeU64 p v).mem y = (s.writeU64 p v).mem y := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, e]

theorem byte_at {s t : SvmState} {x o : UInt64} (h : Same x s t) (a : Account x) (l : o.toNat ≤ 4096) : t.readU8 (x + 88 + o) = s.readU8 (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact h _ ⟨by omega, by omega, by omega⟩

theorem name_at {s t : SvmState} {x o : UInt64} (h : Same x s t) (a : Account x) (l : o.toNat ≤ 4000) : readPubkey t (x + 88 + o) = readPubkey s (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact key_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

theorem length_at {s t : SvmState} {x : UInt64} (h : Same x s t) (a : Account x) : t.readU64 (x + 80) = s.readU64 (x + 80) := by
  have big := a.2
  have e : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  exact read64_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

/-- A usable token account stays one while its bytes stay. -/
theorem usable_moved {s t : SvmState} {x : UInt64} {m o : Pubkey} (h : Usable s x m o) (e : Same x s t) (a : Account x) : Usable t x m o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have z := name_at (o := 0) e a (by decide)
  rw [UInt64.add_zero] at z
  exact ⟨(e.key a (by decide)).trans h1, (length_at e a).trans h2, z.trans h3, (name_at e a (by decide)).trans h4, (byte_at e a (by decide)).trans h5⟩

end PerpUpG0004.LpAccounts
