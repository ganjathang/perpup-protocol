/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Random and extreme prices of the exchanges with concentrated liquidity, and recorded pools, through the functions of
  `Price/Concentrated.lean` themselves. Each result is held to the exact fraction in unbounded integers.

  `lean --run ConcentratedCases.lean <cases> <seed> <harness/fixtures/concentrated_pools.json>` with the compiled price
  modules in LEAN_PATH. It is not part of the build. It ends with status 1 at the first case that does not hold.
-/
import Lean.Data.Json
import PerpUpG0004.Price.Concentrated

open PerpUpG0004.Price PerpUpG0004.Price.Concentrated

namespace ConcentratedCases

/-- The range that an exchange allows, and whether it stores a square root. -/
structure Venue where
  name : String
  root : Bool
  (low high : Nat)

def venues : Array Venue := #[
  ⟨"Orca Whirlpool", true, 4295048016, 79226673515401279992447579055⟩,
  ⟨"Raydium CLMM", true, 4295048016, 79226673521066979257578248091⟩,
  ⟨"Meteora DAMM v2", true, 4295048016, 79226673521066979257578248091⟩,
  ⟨"Meteora DLMM", false, 2, 2 ^ 128 - 1⟩]

def ratio (root : Bool) (hi lo : UInt64) : Option Ratio :=
  match (if root then ratioOfRoot hi lo else ratioOfBin hi lo).eval with
  | .ok r => some r
  | .error _ => none

def split (x : Nat) : UInt64 × UInt64 := (UInt64.ofNat (x >>> 64), UInt64.ofNat x)

/-- `q / p` is at most `num / den`, and below it by less than `2^-51` of it. -/
def down (q p num den : Nat) : Bool := q * den ≤ p * num && p * num * (2 ^ 51 - 1) < q * den * 2 ^ 51

/-- The price of the base per `10^exp`, as `lookPool` takes it from the ratio, against the exact fraction. -/
def spotHolds (base quote num den exp : Nat) : Bool :=
  let spot := quote * 10 ^ exp / base
  let exact := num * 10 ^ exp
  spot * den * (2 ^ 51 - 1) ≤ exact * 2 ^ 51 && exact * (2 ^ 51 - 1) < (spot + 1) * den * 2 ^ 51

/-- Everything that is claimed about one stored price. -/
def holds (root : Bool) (x exp : Nat) : Bool :=
  let (hi, lo) := split x
  match ratio root hi lo with
  | none => if root then x < 2 ^ 32 || 2 ^ 96 ≤ x else x < 2
  | some r =>
    let num := if root then x * x else x
    let den := if root then 2 ^ 128 else 2 ^ 64
    let first := r.first.toNat
    let second := r.second.toNat
    let above := den ≤ num
    let power := if above then r.first else r.second
    let room := num < den * 2 ^ 52 && den < num * 2 ^ 52
    (if root then 2 ^ 32 ≤ x && x < 2 ^ 96 else 2 ≤ x)
      && power != 0 && power &&& (power - 1) == 0
      && (if above then down second first num den else down first second den num)
      && (!room || (first < 2 ^ 54 && second < 2 ^ 54))
      && spotHolds first second num den exp && spotHolds second first den num exp

/-- xorshift64. -/
def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- A value of the range: mostly of a random length in bits, every eighth at a power of two, every 64th at an end. -/
def pickValue (v : Venue) (a b c : UInt64) : Nat :=
  let x := a.toNat <<< 64 ||| b.toNat
  let near := (c >>> 32).toNat % 5
  let value :=
    if c &&& 63 == 0 then (if c &&& 64 == 0 then v.low + near else v.high - near)
    else if c &&& 7 == 1 then 2 ^ ((c >>> 8).toNat % 129) + near - 2
    else x >>> ((c >>> 8).toNat % 128)
  max v.low (min v.high value)

def random (v : Venue) (cases : Nat) (seed : UInt64) : IO UInt64 := do
  let mut s := seed
  for _ in [0:cases] do
    let a := next s
    let b := next a
    let c := next b
    s := c
    let x := pickValue v a b c
    let exp := (c >>> 48).toNat % 20
    unless holds v.root x exp do
      throw <| IO.userError s!"{v.name}: {x} with exponent {exp} does not hold"
  return s

/-- Served exactly within `2^32` to `2^96 - 1` and from 2. -/
def edges : List (Bool × Nat × Bool) :=
  [(true, 0, false), (true, 1, false), (true, 2 ^ 32 - 1, false), (true, 2 ^ 32, true), (true, 2 ^ 64 - 1, true),
    (true, 2 ^ 64, true), (true, 2 ^ 96 - 1, true), (true, 2 ^ 96, false), (true, 2 ^ 127, false), (true, 2 ^ 128 - 1, false),
    (false, 0, false), (false, 1, false), (false, 2, true), (false, 2 ^ 64 - 1, true), (false, 2 ^ 64, true),
    (false, 2 ^ 127, true), (false, 2 ^ 128 - 1, true)]

/-- A recorded pool: the price per whole token against a quote of another source, to within the pool's tolerance. -/
def recorded (j : Lean.Json) : Except String String := do
  let name ← j.getObjValAs? String "name"
  let stored ← j.getObjValAs? String "stored"
  let some x := stored.toNat? | throw s!"{name}: no number"
  let root ← j.getObjValAs? Bool "root"
  let baseFirst ← j.getObjValAs? Bool "baseFirst"
  let baseDecimals ← j.getObjValAs? Nat "baseDecimals"
  let quoteDecimals ← j.getObjValAs? Nat "quoteDecimals"
  let quotedE12 ← j.getObjValAs? Nat "quotedE12"
  let toleranceBps ← j.getObjValAs? Nat "toleranceBps"
  unless holds root x baseDecimals do throw s!"{name}: does not hold"
  let (hi, lo) := split x
  let some r := ratio root hi lo | throw s!"{name}: refused"
  let (base, quote) := if baseFirst then (r.first, r.second) else (r.second, r.first)
  let e12 := quote.toNat * 10 ^ (baseDecimals + 12) / (base.toNat * 10 ^ quoteDecimals)
  let apart := (max e12 quotedE12 - min e12 quotedE12) * 1000000 / quotedE12
  unless apart ≤ toleranceBps * 100 do throw s!"{name}: {e12} against {quotedE12}"
  return s!"{name}: {e12}e-12 quote per token, quoted {quotedE12}e-12, {apart} millionths apart"

def main (args : List String) : IO UInt32 := do
  let [cases, seed, file] := args | throw <| IO.userError "usage: <cases> <seed> <concentrated_pools.json>"
  let some cases := cases.toNat? | throw <| IO.userError "no number of cases"
  let some seed := seed.toNat? | throw <| IO.userError "no seed"
  for (root, x, served) in edges do
    let (hi, lo) := split x
    unless (ratio root hi lo).isSome == served && holds root x 0 do throw <| IO.userError s!"edge {x}"
  let each := cases / venues.size + 1
  let mut s := UInt64.ofNat (2 * seed + 1)
  for v in venues do
    s ← random v each s
    IO.println s!"{v.name}: {each} cases"
  let pools ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  for pool in ← IO.ofExcept pools.getArr? do
    IO.println (← IO.ofExcept (recorded pool))
  return 0

end ConcentratedCases

def main := ConcentratedCases.main
