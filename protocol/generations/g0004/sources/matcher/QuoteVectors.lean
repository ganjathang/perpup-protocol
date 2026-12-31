-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Lean.Data.Json
import PerpUpG0004.Matcher.Program

/-!
Writes the quotes that the matcher's `Quote` computes for one pool across the age and the price of the last look, for the
client's copy of the rule (`client/fixtures/quotes.json`). Every row runs the handler's own `compute`, so what a look of
some age counts as is the program's and not stated a second time here.
-/
set_option autoImplicit false

open Lean LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open PerpUpG0004.Matcher

private def one : UInt64 := 1000000
private def mark : UInt64 := 1000000
private def slot : UInt64 := 1000

private def pool : Policy.Pool :=
  ⟨1500 * one, 0xFFFFFFFFFFFFFFFF, 30, 3, 800, 200 * one, 100 * one⟩

private def number (v : UInt64) : Json := toString v.toNat

/-- One row: the taker's side, the pool's contracts on the side that the trade takes down (0: the fill adds), the
quantity, the price's age flag, the last look with the slot that recorded it, the recorded follower and the window. -/
private def row (buys old held qty look lookSlot follower : UInt64) (window : Policy.Window := ⟨0, 0, 0, 0⟩) : Json :=
  let side : UInt64 := if held == 0 then 0 else if buys != 0 then 1 else 2
  let ask : Policy.Ask := ⟨buys, old, side, qty, mark, 1667, held, 0, 0, look, 0, 0, follower, 0, 0⟩
  let seen : Seen := ⟨1, pool, ask, slot, mark, lookSlot, window⟩
  let answer := match (quoteHandler.compute seen slot).eval with
    | .ok q => Json.mkObj [("price", number q.price), ("qty", number q.qty)]
    | .error e => Json.mkObj [("error", number e)]
  Json.mkObj [("takerBuys", number buys), ("oldPrice", number old), ("makerSide", number side),
    ("makerContracts", number held), ("qty", number qty), ("lookPrice", number look), ("lookSlot", number lookSlot),
    ("follower", number follower), ("high", number window.high), ("low", number window.low),
    ("priorHigh", number window.priorHigh), ("priorLow", number window.priorLow), ("expect", answer)]

private def rows : List Json := Id.run do
  let mut out : List Json := []
  -- no look recorded, then looks of age 0, 1, 150 and 151
  let looked : List UInt64 := [0, slot, slot - 1, slot - 150, slot - 151]
  -- at the mark, worse and better for one side or the other, past Core's band on both sides, and no price
  let looks : List UInt64 := [mark, mark - 5000, mark + 5000, mark - 300000, mark + 300000, 0]
  for buys in [(0 : UInt64), 1] do
    for lookSlot in looked do
      for look in looks do
        for held in [40 * one, 0] do
          for qty in [one, 1000 * one] do
            out := row buys 0 held qty look lookSlot 0 :: out
    out := row buys 1 (40 * one) one (mark - 5000) (slot - 1) 0 :: row buys 1 0 one mark slot 0 :: out
    -- a fill that adds: the follower on either side of the mark, past the band and no price, with a look of this slot or
    -- the one before on either side
    let followers : List UInt64 := [mark, mark - 5000, mark + 5000, mark - 300000, mark + 300000, mark + 20000,
      1000000000001]
    for follower in followers do
      for look in [mark - 3000, mark + 3000] do
        for lookSlot in [slot, slot - 1] do
          out := row buys 0 0 one look lookSlot follower :: out
    -- a fill that adds and one that reduces, by the window: further on either side, past the band and in one bucket only,
    -- with a last look of this bucket, the one before, an older one or none
    let windows : List Policy.Window := [⟨mark + 8000, mark - 8000, 0, 0⟩, ⟨0, 0, mark + 8000, mark - 8000⟩,
      ⟨mark + 300000, mark - 300000, mark + 8000, mark - 8000⟩]
    for window in windows do
      for lookSlot in [slot, slot - 32, slot - 64, 0] do
        for held in [40 * one, 0] do
          out := row buys 0 held one mark lookSlot mark window :: out
  return out.reverse

#eval IO.println (Json.mkObj [
  ("money", number pool.money), ("depth", number pool.depth), ("halfSpread", number pool.halfSpread),
  ("skew", number pool.skew), ("slope", number pool.slope), ("maxOi", number pool.maxOi),
  ("baseCapacity", number pool.baseCapacity), ("mark", number mark), ("bandBps", number 1667), ("slot", number slot),
  ("rows", Json.arr rows.toArray)]).compress
