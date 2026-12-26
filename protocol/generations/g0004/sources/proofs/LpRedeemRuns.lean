/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Executions of a request to redeem from variants of the state of LpRedeemChecks.lean: shares that are locked, a payment that
  stays owed, shares that go back, and runs that a wrong called program would make. The `#guard` lines execute the compiled
  Lean of `executePriced`; they are tests by evaluation, not proofs.
-/
import PerpUpG0004.LpRedeemChecks

set_option autoImplicit false

namespace PerpUpG0004.LpRedeemRuns

open LeanSVM PerpUpG0004.Wrapper PerpUpG0004.LpRedeemChecks
open PerpUpG0004.LpCollected (held)
open PerpUpG0004.CurveChecks (arr base after refused)

def lotIs (epoch start lock : UInt64) (t : SvmState) : Bool :=
  t.readU64 (base 20 + 88 + Lot.epoch) == epoch && t.readU64 (base 20 + 88 + Lot.start) == start && t.readU64
    (base 20 + 88 + Lot.lock) == lock

/-- A pool without a position, no reward: the only orders are the burn and the withdrawal. The capital is 5,000 and the equity
    5,057. -/
def flat : SvmState := (world 0).writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0

/-- With an initial margin of 900, only 557 may leave the pool. -/
def tight : SvmState := flat.writeU64 (base 4 + 88 + Pfl.im) 900

/-- The model's numbers for these two states: the available quote, the shares paid of 200, and the payment. -/
theorem model_numbers : LpModel.available 5000 5057 900 = 557 ∧ LpModel.payable 200 900 1000 5057 557 = 24 ∧ 24 * 5057 / 1000 = 121 ∧
    LpModel.available 5000 5057 0 = 5000 ∧ LpModel.payable 200 900 1000 5057 5000 = 200 ∧ 200 * 5057 / 1000 = 1011 := by decide

/- 24 shares are paid with 121, and 176 are locked behind the 100 before them. A run that does not count them contradicts the
   conclusions. -/
#guard after (execute tight) fun t => holds 5000 60 121 176 0 t && ended 0 t && lotIs 7 100 176 t &&
  !holds 5000 60 121 176 0 (t.writeU64 (base 1 + 88 + Pool.lockedShares) 100)

/-- The owner's quote account is frozen. -/
def frozen (s : SvmState) : SvmState := s.writeU8 (base 16 + 88 + Tok.state) 2

/- The payment waits in the deposit escrow, and the request becomes its receipt. -/
#guard after (execute (frozen tight)) fun t => holds 5000 60 121 176 121 t && ended 121 t && lotIs 7 100 176 t

/-- The shares are in the owner's share account, and the pool is as before, but for the pending shares. -/
def back (t : SvmState) : Bool :=
  t.readU64 (base 2 + 88 + mintSupply) == 900 && t.readU64 (base 4 + 88 + Pfl.capital) == 5000 && held t (base 19) == 500 &&
    held t (base 17) == 205 && held t (base 16) == 40 && field t Pool.lockedShares == 100 && field t Pool.pendingRedeemShares == 100

/- One unit more than the payment is asked for, or one less than the forfeited gain is allowed: the shares go back. -/
#guard after (execute (flat.writeU64 (base 14 + 88 + Req.minOut) 1012)) fun t => back t && ended 0 t
def quiet : SvmState := redeemWorld.writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0
#guard after (execute (quiet.writeU64 (base 14 + 88 + Req.maxForfeit) 3)) fun t => back t && ended 0 t

/-- Without a lot, slot 20 names the request again, and the request forbids to lock shares. -/
def noLot (s : SvmState) : SvmState :=
  ((s.writeU64 (arr + 8 * 20) (base 14)).writeU64 (way + Way.lot) (base 14)).writeU8 (base 14 + 88 + Req.flags) 4

/- It is paid in full, or goes back as a whole. -/
#guard after (execute (noLot flat)) fun t => holds 5000 60 1011 0 0 t && ended 0 t
#guard after (execute (noLot tight)) fun t => back t && ended 0 t

/- Called programs that accept and move nothing are refused by the looks at the balances. -/
#guard refused (execute { flat with cpiHandler := fun m _ => (0, m) })

/- Why the theorems about numbers ask for no more shares than the supply: this stand-in, unlike the Token program, burns 200 of
   150 shares. The supply passes below zero, the comparison of words agrees, and the run is accepted. -/
#guard after (execute (flat.writeU64 (base 2 + 88 + mintSupply) 150)) fun t => t.readU64 (base 2 + 88 + mintSupply) == 0 - 50

end PerpUpG0004.LpRedeemRuns
