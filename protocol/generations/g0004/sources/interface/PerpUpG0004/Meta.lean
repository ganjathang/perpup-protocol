-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
/-! One account of a call: the name upstream gives it, and what the instruction has to be granted for it. -/
set_option autoImplicit false

namespace PerpUpG0004

structure Meta where
  (name : String) (signer writable : Bool)

namespace Meta

def read (name : String) : Meta := ⟨name, false, false⟩
def write (name : String) : Meta := ⟨name, false, true⟩
def sign (name : String) : Meta := ⟨name, true, false⟩
def signWrite (name : String) : Meta := ⟨name, true, true⟩

/-- The markets that a call takes after its fixed accounts. -/
def markets (count : Nat) (writable : Bool) : List Meta :=
  (List.range count).map fun i => ⟨s!"market{i}", false, writable⟩

end Meta
end PerpUpG0004
