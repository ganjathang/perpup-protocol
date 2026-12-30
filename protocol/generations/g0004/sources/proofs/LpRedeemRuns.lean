/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Executions of a request to redeem from variants of the state of LpRedeemChecks.lean: a part of the shares, a payment and
  shares that stay owed, shares that go back, requests that cannot be filled, and runs that a wrong called program would make. The `#guard` lines execute the
  compiled Lean of `executePriced`; they are tests by evaluation, not proofs.
-/
import PerpUpG0004.LpRedeemChecks

set_option autoImplicit false

namespace PerpUpG0004.LpRedeemRuns

open LeanSVM PerpUpG0004.Wrapper PerpUpG0004.LpRedeemChecks
open PerpUpG0004.LpAccounts (held)
open PerpUpG0004.CurveChecks (arr base after refused)

/-- A pool without a position, no reward: the only orders are the burn and the withdrawal. The capital is 5,000 and the equity
    5,057. -/
def flat : SvmState := (world 0).writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0

/-- With an initial margin of 4,500, only 557 may leave the pool. -/
def tight : SvmState := flat.writeU64 (base 4 + 88 + Pfl.im) 4500

/-- The holder takes a part. -/
def part (s : SvmState) : SvmState := s.writeU8 (base 13 + 88 + Req.flags) 2

/-- The model's numbers for these states and for `loaded` below: the available quote, the shares burned of 200, their worth, and
    the exit fee. -/
theorem model_numbers : LpModel.available 5000 5057 4500 0 = 557 ∧ LpModel.burnable 200 900 5057 557 = 99 ∧ 99 * 5057 / 900 = 556 ∧
    LpModel.feeOf 556 99 900 = 2 ∧ LpModel.burnable 200 900 5057 5000 = 200 ∧ 200 * 5057 / 900 = 1123 ∧ LpModel.feeOf 1123 200 900 = 3 ∧
    LpModel.available 5803 5860 0 (LpModel.reserveOf 1600) = 532 ∧ LpModel.burnable 200 900 5860 532 = 81 ∧ 81 * 5860 / 900 = 527 ∧
    LpModel.feeOf 527 81 900 = 2 := by decide

/-- The run is refused with this code. -/
def refusedWith (code : UInt64) : SvmStep Unit → Bool
  | .ok _ _ => false
  | .err c _ => c == code

/-- Account 0, the caller, is the user of the request. -/
def byUser (s : SvmState) : SvmState := ([0, 8, 15, 24] : List UInt64).foldl (fun t o =>
  t.writeU64 (base 13 + 88 + Req.user + o) (t.readU64 (base 0 + 8 + o))) s

/- 99 shares are burned for 554, and 101 go back: more than 50 for these 99 were asked for. -/
#guard after (execute (part tight)) fun t => holds 5000 60 99 554 0 0 t && ended 0 0 t &&
  !holds 5000 60 99 554 0 0 (t.writeU64 (base 16 + 88 + tokenAmount) 105)

/-- The position is worth 1,600 at the mark, and the reserve is 5,328. The request allows 5 of the pending profit to be given up. -/
def loaded : SvmState :=
  part ((redeemWorld.writeU64 (base 4 + 88 + Pfl.legs + Leg.raw) 20779220).writeU64 (base 13 + 88 + Req.maxForfeit) 5)

/- The initial margin is 0 here, so that the reserve alone limits the redemption: 81 shares are burned for 525, and the equity that
   stays, 5,335, covers the reserve. -/
#guard after (execute loaded) fun t => holds 5803 260 81 525 0 0 t && ended 0 0 t

/- The 81 shares give up 2 of the profit. That is more than 4 for 200 in proportion, so with that limit the user gets all shares
   back. -/
#guard after (execute (byUser (loaded.writeU64 (base 13 + 88 + Req.maxForfeit) 4))) fun t =>
  t.readU64 (base 2 + 88 + mintSupply) == 900 && t.readU64 (base 4 + 88 + Pfl.capital) == 5803 && held t (base 16) == 205 &&
    held t (base 15) == 40 && ended 0 0 t

/-- The owner's quote account, or the share account, is frozen. -/
def frozen (s : SvmState) : SvmState := s.writeU8 (base 15 + 88 + Tok.state) 2
def shut (s : SvmState) : SvmState := s.writeU8 (base 16 + 88 + Tok.state) 2

/- The payment waits in the deposit escrow and the shares in the share escrow, and the request becomes the receipt. -/
#guard after (execute (frozen (part tight))) fun t => holds 5000 60 99 554 554 0 t && ended 554 0 t
#guard after (execute (shut (part tight))) fun t => holds 5000 60 99 554 0 101 t && ended 0 101 t
#guard after (execute (shut (frozen (part tight)))) fun t => holds 5000 60 99 554 554 101 t && ended 554 101 t

/-- The shares are in the owner's share account, and the pool is as before, but for the pending shares. -/
def back (t : SvmState) : Bool :=
  t.readU64 (base 2 + 88 + mintSupply) == 900 && t.readU64 (base 4 + 88 + Pfl.capital) == 5000 && held t (base 18) == 500 &&
    held t (base 16) == 205 && held t (base 15) == 40 && field t Pool.pendingRedeemShares == 100

/- Without the flag for a part, a request cannot be filled while not enough is free: it is refused to somebody else, and its user
   gets the shares back. -/
#guard after (execute flat) fun t => holds 5000 60 200 1120 0 0 t && ended 0 0 t
#guard refusedWith errNotFree (execute tight)
#guard after (execute (byUser tight)) fun t => back t && ended 0 0 t

/- One unit more than the payment is asked for, or one less than the forfeited gain is allowed: the same. -/
#guard after (execute (flat.writeU64 (base 13 + 88 + Req.minOut) 1120)) fun t => holds 5000 60 200 1120 0 0 t
#guard refusedWith errNotFree (execute (flat.writeU64 (base 13 + 88 + Req.minOut) 1121))
#guard after (execute (byUser (flat.writeU64 (base 13 + 88 + Req.minOut) 1121))) fun t => back t && ended 0 0 t
def quiet : SvmState := redeemWorld.writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0
#guard refusedWith errNotFree (execute (quiet.writeU64 (base 13 + 88 + Req.maxForfeit) 3))
#guard after (execute (byUser (quiet.writeU64 (base 13 + 88 + Req.maxForfeit) 3))) fun t => back t && ended 0 0 t

/- For a part the asked payment counts in proportion: 554 for 99 shares are the rate of 1,119 for 200, and not of 1,120. -/
#guard after (execute ((part tight).writeU64 (base 13 + 88 + Req.minOut) 1119)) fun t => holds 5000 60 99 554 0 0 t
#guard refusedWith errNotFree (execute ((part tight).writeU64 (base 13 + 88 + Req.minOut) 1120))
#guard after (execute (byUser ((part tight).writeU64 (base 13 + 88 + Req.minOut) 1120))) fun t => back t && ended 0 0 t

/- The last look shows 70 where the mark is 77: the long position loses 91 on the way, the pending profit of 20 bears its part, and
   the 200 shares are worth 1,286 of what is left, 5,789. That far away only the user executes the request: a loss of 71 is more
   than 0.2 percent of 5,860. At 75 the loss beyond the profit is 6, and anybody does; at 74 it is 19. A look above the mark changes nothing. Without a look of this slot, or
   with one that has no price, the request waits for one. A look that leaves nothing sends the shares back to their holder. -/
def seen (price : UInt64) : SvmState := redeemWorld.writeU64 (base 5 + 88 + Price.lookPrice) price
#guard after (execute (byUser (seen 70))) fun t => holds 5803 260 200 1283 0 0 t && ended 0 0 t
#guard refusedWith errNotFree (execute (seen 70))
#guard after (execute (seen 75)) fun t => holds 5803 260 200 1297 0 0 t && ended 0 0 t
#guard refusedWith errNotFree (execute (seen 74))
#guard after (execute (seen 90)) fun t => holds 5803 260 200 1299 0 0 t && ended 0 0 t
#guard refusedWith errLook (execute (seen 0))
#guard refusedWith errLook (execute (redeemWorld.writeU64 (base 5 + 88 + Price.look) 65536000))
def sunk : SvmState := (seen 1).writeU64 (base 4 + 88 + Pfl.legs + Leg.raw) 100000000
#guard refusedWith errNotFree (execute sunk)
#guard after (execute (byUser sunk)) fun t => held t (base 16) == 205 && held t (base 15) == 40 && ended 0 0 t

/- Called programs that accept and move nothing are refused by the looks at the balances. -/
#guard refused (execute { flat with cpiHandler := fun m _ => (0, m) })

/- Why the theorems about numbers ask of a pool without equity that it has the shares: this stand-in, unlike the Token program,
   burns 200 of 150 shares. The supply passes below zero, the comparison of words agrees, and the run is accepted. The holder
   accepts to be paid nothing. -/
def empty : SvmState := ((((flat.writeU64 (base 4 + 88 + Pfl.capital) 0).writeU64 (base 4 + 88 + Pfl.lockedMm) 0).writeU64
  (base 13 + 88 + Req.minOut) 0).writeU8 (base 13 + 88 + Req.flags) 1).writeU64 (base 2 + 88 + mintSupply) 150
#guard after (execute empty) fun t => t.readU64 (base 2 + 88 + mintSupply) == 0 - 50

end PerpUpG0004.LpRedeemRuns
