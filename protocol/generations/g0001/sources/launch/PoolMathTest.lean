/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors
-/
import PerpUpGen1.Launch.PoolMath

open LeanSVM PerpUpGen1.Launch

namespace PerpUpGen1.Launch.Test

private def machine : SvmState := { SvmState.empty with stackSp := 0x200001000 }

private def checkRedemption (shares ordinary locked equity available : UInt64) : Bool :=
  let s := shares.toNat
  let a := ordinary.toNat
  let l := locked.toNat
  let t := a + l
  let e := equity.toNat
  let q := available.toNat
  -- Independent specification formula computes the ceiling against the locked numerator.
  let num := (e - q) * t - l * e
  let den := a * e
  let lock := if num == 0 then 0 else if num >= den then s else (s * num + den - 1) / den
  match redeemShares shares ordinary (ordinary + locked) equity available machine with
  | .ok payShares _ => payShares.toNat == s - lock
  | _ => false

private def checkLot (start shares total quote : UInt64) : Bool :=
  match lotPayment start shares total quote machine with
  | .ok due _ =>
    let a := start.toNat
    let u := total.toNat
    let p := quote.toNat
    due.toNat == p * (a + shares.toNat) / u - p * a / u
  | _ => false

private def checkFee (accrued carry : UInt64) : Bool :=
  let (lp, remainder) := feeSplit accrued carry
  let total := accrued.toNat * 8000 + carry.toNat
  lp.toNat == total / 10000 && remainder.toNat == total % 10000

private def checkProduct (a b : UInt64) : Bool :=
  (productHigh a b).toNat == (a.toNat * b.toNat) / (2 ^ 64)

private def nextWord (x : UInt64) : UInt64 :=
  x * 6364136223846793005 + 1442695040888963407

private def require (description : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError description)

def main : IO Unit := do
  let maxWord : UInt64 := 0xffffffffffffffff
  require "all liquid" (checkRedemption 3 6 0 149999 149999)
  require "rounding regression: first holder must leave one share" (checkRedemption 3 6 0 149999 99999)
  require "rounding regression: remaining locks cover the full reserve" (checkRedemption 3 3 2 125000 75000)
  require "everything reserved" (checkRedemption 3 6 0 149999 0)
  require "zero equity, ordinary shares leave" (checkRedemption 3 6 0 0 0)
  require "full 64-bit operands and full-width quotient" (checkRedemption maxWord maxWord 0 maxWord (maxWord - 1))
  require "settlement includes final rounding atom" (checkLot 2 1 3 50002)
  require "settlement at full width" (checkLot (maxWord - 1) 1 maxWord maxWord)
  require "fee amount at full width" (checkFee maxWord 9999)
  require "product at full width" (checkProduct maxWord maxWord)
  match lotPayment maxWord 1 maxWord 1 machine with
  | .err code _ => require "overflow precedes interval check" (code == Err.arithmeticOverflow)
  | _ => throw (IO.userError "overflowing interval payment was accepted")
  match lotPayment 2 2 3 50002 machine with
  | .err code _ => require "out-of-range interval error" (code == 904)
  | _ => throw (IO.userError "out-of-range interval payment was accepted")
  let mut state : UInt64 := 0x12f3a596b7c8d901
  for i in [0:500] do
    let a := nextWord state ||| 1
    let l := nextWord a % (maxWord - a + 1)
    let e := nextWord l ||| 1
    let q := nextWord e % e
    let s := nextWord q % a + 1
    let start := nextWord s % a
    let length := nextWord start % (a - start) + 1
    require s!"rounding vector {i}" (checkRedemption s a l e q)
    require s!"interval vector {i}" (checkLot start length a q)
    require s!"fee vector {i}" (checkFee a (e % 10000))
    require s!"multiplication vector {i}" (checkProduct a e)
    state := nextWord length
  IO.println "Launch pool arithmetic: 12 boundary cases and 2,000 deterministic differential cases passed."

end PerpUpGen1.Launch.Test

def main := PerpUpGen1.Launch.Test.main
