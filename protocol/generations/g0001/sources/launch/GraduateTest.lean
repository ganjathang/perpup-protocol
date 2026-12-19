/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors
-/
import PerpUpGen1.Launch.Graduate

open LeanSVM PerpUpGen1.Launch

namespace PerpUpGen1.Launch.GraduateTest

private def require (description : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError description)

private def runCaps (t d p : UInt64) : SvmStep (UInt64 × UInt64 × UInt64) :=
  let work : SolanaM (UInt64 × UInt64 × UInt64) := do
    let caps ← stackAlloc 24
    deriveGraduateCaps t d p caps
    return (← loadU64 caps 0, ← loadU64 caps 8, ← loadU64 caps 16)
  work { SvmState.empty with stackSp := 0x200001000 }

private def checkCaps (t d p : UInt64) : Bool :=
  let risk := min t.toNat (d.toNat * 15 / 100)
  let inventory := risk / 15 * 1000000 / p.toNat
  let oi := risk * 4 / 45 * 1000000 / p.toNat
  let fill := risk / 90 * 1000000 / p.toNat
  let oiQuote := (oi * p.toNat + 999999) / 1000000
  let valid := fill > 0 && oi <= 10000000000000 && oiQuote <= 100000000000000
  match runCaps t d p with
  | .ok (a, b, c) _ => valid && a.toNat == inventory && b.toNat == oi && c.toNat == fill
  | .err code _ => !valid && code == 915

def main : IO Unit := do
  require "publish delay at limit" (graduateFreshTime 100 40)
  require "publish delay above limit" (!graduateFreshTime 100 39)
  require "future skew at limit" (graduateFreshTime 100 130)
  require "future skew above limit" (!graduateFreshTime 100 131)
  require "negative cluster clock" (!graduateFreshTime 0xffffffffffffffff 100)
  require "negative signed publication time" (!graduateFreshTime 100 0xffffffffffffffff)
  require "fill just below one atom" (checkCaps 500000000 5999 10000000)
  require "fill exactly one atom" (checkCaps 500000000 6000 10000000)
  require "OI cap is refused" (checkCaps 2000000000000000 200000000000000000 10000000)
  require "OI notional cap is refused" (checkCaps 2000000000000000 200000000000000000 999999999)
  for t in [500000000, 2250000000, 10000000000, 15000000000] do
    for d in [0, 5999, 6000, 15000000000, 200000000000000000] do
      for p in [10000000, 10000001, 123456789, 999999999] do
        require s!"cap vector t={t} d={d} p={p}" (checkCaps t d p)
  IO.println "Graduate boundaries and 80 differential quantity vectors passed."

end PerpUpGen1.Launch.GraduateTest

def main := PerpUpGen1.Launch.GraduateTest.main
