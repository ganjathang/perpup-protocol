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
open PerpUpG0004.LpAccounts (held)
open PerpUpG0004.CurveChecks (arr base after refused)

/-- Three ages of a request to redeem: the last one that is priced, 1,499 slots, the first that is not, and a late one. -/
theorem priced_until : executesPriced true 1499 = true ∧ executesPriced true 1500 = false ∧ executesPriced true 1000000 = false := by
  decide

/-- What a return leaves that sends the shares: the pool is as before, but for the pending shares. -/
def back (t : SvmState) : Bool :=
  t.readU64 (base 2 + 88 + mintSupply) == 900 && t.readU64 (base 4 + 88 + Pfl.capital) == 5000 && held t (base 19) == 500 &&
    held t (base 17) == 205 && held t (base 16) == 40 && field t Pool.pendingRedeemShares == 100 && field t Pool.owedShares == 0 &&
    ended 0 0 t

/-- No reward and no position. -/
def still : SvmState := (asking 0).writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0

/-- The caller, account 0, is the user: one account, which signs, stands in both places. -/
def byUser (s : SvmState) : SvmState := (s.writeU64 (arr + 8 * 0) (base 15)).writeU8 (base 15 + 1) 1

/- Priced: one unit more than the payment of 1,120 is asked for. Somebody else is refused, and the user gets the shares back. -/
#guard after (ask still) fun t => holds 5000 60 200 1120 0 0 t && ended 0 0 t
#guard refused (ask (still.writeU64 (base 14 + 88 + Req.minOut) 1121))
#guard after (ask (byUser (still.writeU64 (base 14 + 88 + Req.minOut) 1121))) back

/- Not priced, because the request is too old or the market is resolved: the shares go back, whoever executes. -/
def late : SvmState := { still with slot := 1000000 }
def resolved : SvmState := still.writeU8 (base 3 + 88 + Mkt.status) 2
#guard after (ask late) back
#guard after (ask resolved) back

/- The owner's share account is frozen: the shares stay in the escrow, and the request is their receipt. -/
#guard after (ask (late.writeU8 (base 17 + 88 + Tok.state) 2)) fun t =>
  held t (base 19) == 700 && held t (base 17) == 5 && field t Pool.owedShares == 200 && field t Pool.pendingRedeemShares == 100 &&
    t.readU8 (base 14 + 88 + Req.state) == 3 && t.readU64 (base 14 + 88 + Req.owedShares) == 200

/- The checks refuse a request that is not pending and an account that neither the pool nor the request records. -/
#guard refused (ask ((asking 1).writeU8 (base 14 + 88 + Req.state) 3))
#guard [15, 16, 17, 18, 19].all fun i => refused (ask ((asking 1).writeU64 (base i + 16) 77))

end PerpUpG0004.LpRequestRuns
