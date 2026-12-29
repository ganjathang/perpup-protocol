/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The address of a pool as the compiled Lean of the program derives it, for the concrete states of the check files.
-/
import PerpUpG0004.CurveChecks
import PerpUpG0004.LpAccounts

set_option autoImplicit false

namespace PerpUpG0004.LpAddressChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.CurveChecks (Words prog)

def read (p : UInt64) : SolanaM Words := do
  return (← loadU64 p 0, ← loadU64 p 8, ← loadU64 p 16, ← loadU64 p 24)

/-- An accepted `read` gives the 32 bytes at `p` as four words, and changes nothing. -/
theorem read_is {p : UInt64} {w : Words} {s t : SvmState} (h : read p s = .ok w t) :
    t = s ∧ w = (s.readU64 p, s.readU64 (p + 8), s.readU64 (p + 16), s.readU64 (p + 24)) := by
  unfold read at h
  obtain ⟨_, _, l0, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l0
  obtain ⟨_, _, l1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l1
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l2
  obtain ⟨_, _, l3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l3
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨rfl, by rw [UInt64.add_zero]⟩

/-- The hash of the first `n` seeds of a block, the bump and the program, as `seedsDiff` takes it. -/
def hashed (s n : UInt64) : SolanaM Words := do
  storeU64 s 8 0x446d6172676f7250
  storeU64 s 16 0x6441646576697265
  storeU32 s 24 0x73657264
  storeU8 s 28 0x73
  part (s + 32) n (s + 4) 1
  part (s + 32) (n + 1) prog 32
  part (s + 32) (n + 2) (s + 8) 21
  let _ ← sysSha256 (s + 32) (n + 3) (s + 176)
  read (s + 176)

def bump : UInt8 := 254

def poolAddress (p : UInt64) : SolanaM Words := do
  let s ← stackAlloc recordBlock
  seedStart s poolTag bump (p + Pool.curve)
  part (s + 32) 2 (p + Pool.epoch) 2
  hashed s 3

/-- The first word of the address of the pool whose curve has the key `CurveChecks.mintKey`, as computed with `poolAddress`. The
    check files compare it. -/
def poolWord : UInt64 := 10004732527894595278

end PerpUpG0004.LpAddressChecks
