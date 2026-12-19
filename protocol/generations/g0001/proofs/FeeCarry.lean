-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Std

/-! G-012, arithmetic only. For a sequence of pre-resolution settlements,
the carried 80% share depends only on the sum and the initial carry.
The theorem assumes exact natural-number arithmetic. It does not establish
transaction ordering, overflow checks, or settlement before resolution. -/
namespace PerpUp.Gen1.FeeCarry

def pool (reward carry : Nat) := (reward * 8000 + carry) / 10000
def nextCarry (reward carry : Nat) := (reward * 8000 + carry) % 10000

theorem bounded (reward carry : Nat) (h : carry < 10000) :
    pool reward carry ≤ reward ∧ nextCarry reward carry < 10000 := by
  unfold pool nextCarry
  omega

def settle : List Nat → Nat → Nat × Nat × Nat
  | [], carry => (0, 0, carry)
  | r :: rs, carry =>
    let tail := settle rs (nextCarry r carry)
    (pool r carry + tail.1, r - pool r carry + tail.2.1, tail.2.2)

theorem partition (rs : List Nat) (carry : Nat) (h : carry < 10000) :
    settle rs carry =
      (pool rs.sum carry, rs.sum - pool rs.sum carry, nextCarry rs.sum carry) := by
  induction rs generalizing carry with
  | nil =>
    simp [settle, pool, nextCarry, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  | cons r rs ih =>
    obtain ⟨le, small⟩ := bounded r carry h
    have tail := (bounded rs.sum (nextCarry r carry) small).1
    rw [settle, ih _ small, List.sum_cons]
    simp only [Prod.mk.injEq]
    unfold pool nextCarry at *
    omega

theorem conservation (rs : List Nat) (carry : Nat) (h : carry < 10000) :
    (settle rs carry).1 + (settle rs carry).2.1 = rs.sum := by
  rw [partition rs carry h]
  exact Nat.add_sub_of_le (bounded rs.sum carry h).1

#print axioms partition
#print axioms conservation
end PerpUp.Gen1.FeeCarry
