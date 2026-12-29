/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Runs of `RefreshIfStale` in states built from bytes, evaluated by `#guard`: tests, not proofs, except the theorem at the end. With a mark of an earlier slot it
  calls the adapter once and the market has a new mark; with a mark of this slot it calls nobody. Every other account stays as it
  is. A market or an adapter that is none is refused.
-/
import PerpUpG0004.LpLeavingChecks
import PerpUpG0004.LpRefreshed

set_option autoImplicit false

namespace PerpUpG0004.LpRefreshedChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Wrapper
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpFeeChecks (adding)
open PerpUpG0004.LpHistoryChecks PerpUpG0004.LpLeavingChecks
open PerpUpG0004.CurveChecks (arr base putKey)

/-- The adapter's stand-in moves the mark of the second account, the market, on by one slot. -/
def round (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  if m inv.dataPtr == 1 && inv.metasLen == 4 then [(CurveChecks.word m (inv.metasPtr + 16) - 8 + 88 + Mkt.lastOracleSlot, 1)] else []

/-- As the accounts 0 to 4: market, Core, adapter state, adapter and price account, in slot 1001, with a mark of the slot `last`. -/
def asked (last : UInt64) : SvmState :=
  let s := start.writeU64 (base 3 + 88 + Mkt.lastOracleSlot) last
  let s := putKey s (base 11 + 8) (ADAPTER_PROGRAM_0, ADAPTER_PROGRAM_1, ADAPTER_PROGRAM_2, ADAPTER_PROGRAM_3)
  -- linked, so that what the adapter has Core write reaches the market
  { list s [3, 12, 10, 11, 5] with
    slot := 1001, cpiHandler := adding round, linkedCalleeProgs := [pubkeyToBytes LpRefreshed.adapterProgram] }

/-- Accepted, with this mark at the end and `calls` calls, and every account but the market as it was. -/
def ends (s : SvmState) (mark : UInt64) (calls : Nat) : Bool :=
  let r := refreshIfStale arr s
  let t := exit r s
  accepted r && t.readU64 (base 0 + 88 + Mkt.lastOracleSlot) == mark && t.cpiTrace.length == s.cpiTrace.length + calls &&
    decide (nameOf s arr 3 = LpRefreshed.adapterProgram) && [(1 : UInt64), 2, 3, 4].all fun i => kept s t (role s arr i)

#guard ends (asked 1000) 1001 1
#guard ends (asked 1001) 1001 0

/- The market belongs to another program, or has the length of a portfolio; the adapter is another account. -/
#guard !accepted (refreshIfStale arr ((asked 1000).writeU64 (base 0 + 40) 1))
#guard !accepted (refreshIfStale arr ((asked 1000).writeU64 (base 0 + 80) portfolioSize))
#guard !accepted (refreshIfStale arr ((asked 1000).writeU64 (arr + 8 * 3) (base 1)))

/-! ### The premises can be met (proved) -/

/-- The premises of `refresh_spares` and `refresh_calls` about the entry hold together in a state of bytes. That a run is accepted
    is evaluated above, in another state. -/
theorem refreshing_met : PerpUpG0003.Payment.Input listed arr 5 ∧ 1000 ≤ listed.stackSp.toNat ∧
    CallFrame.Spaced CurveChecks.room listed arr 5 ∧ CallFrame.Lengths CurveChecks.room listed arr 5 := by
  have m : LpRequested.Entry CurveChecks.room listed arr CurveChecks.prog := (LpRequestChecks.request_met 0).1
  generalize listed = s at m ⊢
  have i := m.input
  refine ⟨⟨i.low, by have := i.high; omega, fun j l => i.acc j (by omega), fun j k l l' => i.apart j k (by omega) (by omega)⟩,
    by have := m.stack; omega, fun j k l l' => m.spaced j k (by omega) (by omega), fun j l => m.lens j (by omega)⟩

end PerpUpG0004.LpRefreshedChecks
