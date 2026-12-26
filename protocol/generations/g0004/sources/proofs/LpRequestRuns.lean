/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Executions of `executeLpRequest` for a request to redeem, from variants of the state of LpRequestChecks.lean: priced with a
  redemption, priced with a return, returned without a price, and refused by the checks. The `#guard` lines execute the compiled
  Lean; they are tests by evaluation, not proofs.
-/
import PerpUpG0004.LpRequestChecks

set_option autoImplicit false

namespace PerpUpG0004.LpRequestRuns

open LeanSVM PerpUpG0004.Wrapper PerpUpG0004.LpRedeemChecks PerpUpG0004.LpRequestChecks
open PerpUpG0004.LpCollected (held)
open PerpUpG0004.CurveChecks (arr base after refused)

/-- The three ages at the borders of the expiry: the last one that is priced, the first that is not, and a late one. -/
theorem priced_until : executesPriced true (Policy.LP_EXPIRY_SLOTS - 1) = true ∧ executesPriced true Policy.LP_EXPIRY_SLOTS =
    false ∧
    executesPriced true 1000000 = false := by decide

/-- What a return leaves that sends the shares: the pool is as before, but for the pending shares. -/
def back (t : SvmState) : Bool :=
  t.readU64 (base 2 + 88 + mintSupply) == 900 && t.readU64 (base 4 + 88 + Pfl.capital) == 5000 && held t (base 19) == 500 &&
    held t (base 17) == 205 && held t (base 16) == 40 && field t Pool.lockedShares == 100 && field t Pool.pendingRedeemShares ==
      100 && field t Pool.owedShares == 0 && ended 0 t && t.readU64 (base 20 + 88) == 0

/-- No reward and no position. -/
def still : SvmState := (asking 0).writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0

/- Priced and returned: one unit more than the payment of 1,011 is asked for. -/
#guard after (ask 21 (still.writeU64 (base 14 + 88 + Req.minOut) 1012)) back

/- Not priced, because the request is too old or the market is resolved. -/
def late : SvmState := { still with slot := 1000000 }
def resolved : SvmState := still.writeU8 (base 3 + 88 + Mkt.status) 2
#guard after (ask 21 late) back
#guard after (ask 21 resolved) back

/- The owner's share account is frozen: the shares stay in the escrow, and the request is their receipt. -/
#guard after (ask 21 (late.writeU8 (base 17 + 88 + Tok.state) 2)) fun t =>
  held t (base 19) == 700 && held t (base 17) == 5 && field t Pool.owedShares == 200 && field t Pool.pendingRedeemShares == 100 &&
    t.readU8 (base 14 + 88 + Req.state) == 3 && t.readU64 (base 14 + 88 + Req.owedShares) == 200 && t.readU64 (base 20 + 88) == 0

/- Without a lot the instruction has 20 accounts, and slot 20 names the request again. -/
def single (s : SvmState) : SvmState := (s.writeU64 (arr + 8 * 20) (base 14)).writeU8 (base 14 + 88 + Req.flags) 4
#guard after (ask 20 (single still)) fun t => holds 5000 60 1011 0 0 t && ended 0 t
#guard after (ask 20 (single late)) fun t => held t (base 17) == 205 && ended 0 t

/- The checks refuse a wrong count, a request that is not pending, an owner's account that the request does not record, and a lot
   that is not reserved for the request. -/
#guard refused (ask 20 (asking 1)) && refused (ask 21 (single still))
#guard refused (ask 21 ((asking 1).writeU8 (base 14 + 88 + Req.state) 3))
#guard [15, 16, 17, 18, 19].all fun i => refused (ask 21 ((asking 1).writeU64 (base i + 16) 77))
#guard refused (ask 21 ((asking 1).writeU64 (base 20 + 88 + Lot.start) 6)) &&
  refused (ask 21 ((asking 1).writeU64 (base 20 + 88 + Lot.lock) 1))

end PerpUpG0004.LpRequestRuns
