/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on whom the payouts of LpPayees.lean go to. The `#guard` lines execute the three instructions in states built from bytes,
  and evaluate that the run is accepted, that the account that is paid is a usable account of the user or of the signer, and what
  it receives, or that the receipt names the user: tests by evaluation, not proofs. That the premises of the three theorems hold
  together is proved for one state (`payees_met`).
-/
import PerpUpG0004.LpLeavingChecks
import PerpUpG0004.LpPayees

set_option autoImplicit false

namespace PerpUpG0004.LpPayeesChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpBank PerpUpG0004.LpHistoryChecks
open PerpUpG0004.LpLeavingChecks PerpUpG0004.LpPayees
open PerpUpG0004.LpCollected (role held)
open PerpUpG0004.LpSteps (Usable)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Beside Spaced Lengths)
open PerpUpG0004.CurveChecks (Words arr prog base putKey putWords)

/-- The account at position `x` is a usable token account of the mint at `m` for this person. -/
def payable (s : SvmState) (x m : UInt64) (person : Pubkey) : Bool :=
  decide (Usable s (role s arr x) (nameOf s arr m) person)

/-- What the account at position `x` has more at the end. -/
def gained (r : SvmStep Unit) (s : SvmState) (x : UInt64) : UInt64 := held (exit r s) (role s arr x) - held s (role s arr x)

/-- The user of the request at position `x`. -/
def userOf (s : SvmState) (x : UInt64) : Pubkey := readPubkey s (role s arr x + 88 + Req.user)

/-! ### CollectLpRequest -/

/-- The receipt is for 60 of quote and for 5 shares. -/
def both : SvmState := putWords collect [(base 2 + 88 + Req.owedShares, 5), (base 1 + 88 + Pool.owedShares, 5)]
def afterBoth := collectRequest arr prog both

#guard accepted afterBoth && decide (nameOf both arr 0 = userOf both 2) && payable both 5 7 (userOf both 2) &&
  payable both 6 8 (userOf both 2) && gained afterBoth both 5 == 60 && gained afterBoth both 6 == 5

/- With another key of the signer, and the receipt as it was, the run is refused because the signer is not the owner. -/
#guard (match collectRequest arr prog (both.writeU8 (base 0 + 8) 0xee) with | .err code _ => code == errNotOwner | .ok _ _ => false)

/-! ### CancelLpRequest -/

/- By the user: all 200 shares go to an account of the user. -/
#guard accepted afterCancel && decide (nameOf cancel arr 0 = userOf cancel 5) && payable cancel 8 9 (userOf cancel 5) &&
  gained afterCancel cancel 8 == 200

/-- By somebody else: the market is active, there is no round for the request, and its time is over. Accounts 3 and 4 are records
    of the Feed, the second for the coin of the pool. -/
def foreign : SvmState :=
  let s := list start [0, 1, 3, 5, 13, 14, 15, 19, 17, 2, 11, 20]
  let feed : Words := (FEED_PROGRAM_0, FEED_PROGRAM_1, FEED_PROGRAM_2, FEED_PROGRAM_3)
  let s := putWords (putKey (putKey s (base 3 + 40) feed) (base 4 + 40) feed)
    ([(base 3 + 88, priceMagic), (base 4 + 88, referenceMagic), (base 5 + 88 + Req.requestTime, 1000000)] ++
      [0, 8, 16, 24].map fun o => (base 4 + 88 + Ref.mint + o, s.readU64 (base 1 + 88 + Pool.mint + o)))
  { s with slot := 9000 }
def afterForeign := cancelLpRequest arr prog 12 foreign

#guard accepted afterForeign && decide (nameOf foreign arr 0 ≠ userOf foreign 5) && payable foreign 8 9 (userOf foreign 5) &&
  gained afterForeign foreign 8 == 200

/-- The same with a frozen account of the user. -/
def frozen : SvmState := foreign.writeU8 (base 8 + 88 + Tok.state) 2
def afterFrozen := cancelLpRequest arr prog 12 frozen

/- Nothing is sent, and the receipt names the user and all 200 shares. -/
#guard accepted afterFrozen && !payable frozen 8 9 (userOf frozen 5) && gained afterFrozen frozen 8 == 0 &&
  let t := exit afterFrozen frozen
  t.readU8 (base 5 + 88 + Req.state) == 3 && decide (userOf t 5 = userOf frozen 5) &&
    t.readU64 (base 5 + 88 + Req.owedQuote) == 0 && t.readU64 (base 5 + 88 + Req.owedShares) == 200

/-! ### RedeemResolved -/

/- The signer burns 300 shares and receives 1,953 in an account of their own. -/
#guard accepted afterTerminal && payable terminal 15 10 (nameOf terminal arr 0) && payable terminal 14 2 (nameOf terminal arr 0) &&
  gained afterTerminal terminal 14 == 0 - 300 && gained afterTerminal terminal 15 == 1953

/-! ### The premises can be met (proved) -/

/-- The premises of `receipt_orders`, `cancel_orders` and `resolved_orders` hold together in a state of bytes. The list is that of
    the checks of the redemption, whose first accounts are taken; that a run of each instruction is accepted is what the
    `#guard` lines evaluate, in other states. -/
theorem payees_met : PerpUpG0003.Payment.Input listed arr 10 ∧ PerpUpG0003.Payment.Input listed arr 12 ∧
    PerpUpG0003.Payment.Input listed arr 16 ∧ PerpUpG0003.Steps.Near listed prog ∧ 8192 ≤ listed.stackSp.toNat ∧
    Spaced CurveChecks.room listed arr 16 ∧ Lengths CurveChecks.room listed arr 16 ∧ KeyApart listed arr 1 [3, 4, 7, 9] ∧
    KeyApart listed arr 3 [4, 7, 9] ∧ KeyApart listed arr 4 [3, 7, 9] ∧
    PerpUpG0003.Payment.Account data ∧
    ∀ j : UInt64, j.toNat < 16 → Beside CurveChecks.room (role listed arr j) data ∧ data ≠ role listed arr j := by
  have lists := LpRequestChecks.asking_lists 0
  change ∀ i ∈ _, role listed arr i = base i at lists
  have m : LpRequested.Entry CurveChecks.room listed arr prog 21 := (LpRequestChecks.request_met 0).1
  generalize listed = s at m lists ⊢
  have fewer {n : Nat} (l : n ≤ 21) : PerpUpG0003.Payment.Input s arr n :=
    ⟨m.input.low, by have := m.input.high; omega, fun j k => m.input.acc j (by omega),
      fun j k lj lk => m.input.apart j k (by omega) (by omega)⟩
  refine ⟨fewer (by decide), fewer (by decide), fewer (by decide), m.own, by have := m.stack; omega,
    fun j k lj lk => m.spaced j k (by omega) (by omega), fun j l => m.lens j (by omega), fun j n => m.keys.pool j ?_,
    m.keys.market, fun j n => ?_, ⟨by decide, by decide⟩, fun j l => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at n ⊢
    rcases n with rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at n
    rcases n with rfl | rfl | rfl
    · exact (m.keys.market 4 (by simp)).symm
    · exact m.keys.portfolio 7 (by simp)
    · exact m.keys.portfolio 9 (by simp)
  · have all : ∀ k < 16, UInt64.ofNat k ∈ LpRedeemChecks.all21 := by decide
    have k := all j.toNat l
    rw [UInt64.ofNat_toNat] at k
    rw [lists j k]
    refine ⟨LpRedeemChecks.apart j 28 (by omega) (by decide), fun e => ?_⟩
    have := congrArg UInt64.toNat e
    rw [show data = base 28 from rfl, LpRedeemChecks.base_at 28 (by decide), LpRedeemChecks.base_at j (by omega)] at this
    have : (28 : UInt64).toNat = 28 := rfl
    omega

end PerpUpG0004.LpPayeesChecks
