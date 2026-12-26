/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the step of the history for the instructions that pass by the locked shares (LpLeaving.lean, `Step.passed`). The seven
  that create nothing are executed here, and the two requests in LpAskedChecks.lean. Each run begins in a state built from bytes,
  with a pool that has locked shares or an unpaid amount, or both. The `#guard` lines evaluate that the run is
  accepted, the premises of the step about marks, keys and the release escrow, and what the step concludes: tests by evaluation,
  not proofs. That the premises about the accounts hold together is proved for `RecoverOrphan` (`leaving_met`). The stand-ins for
  the called programs are those of the checks of the redemption and of the settlement, and the mint of the Token program.
-/
import PerpUpG0004.LpHistoryChecks

set_option autoImplicit false

namespace PerpUpG0004.LpLeavingChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpBank PerpUpG0004.LpHistoryChecks
open PerpUpG0004.LpCollected (role held)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Beside Sized)
open PerpUpG0004.CurveChecks (Words arr prog base putKey putWords holding quoteMint programId escrowKey)

/-! ### What each run is asked -/

/-- The key at position `x` is none of those at `js`. -/
def apart (s : SvmState) (x : UInt64) (js : List UInt64) : Bool := js.all fun j => !sameKey s (role s arr x) (role s arr j)

/-- Owner, length and data of the account at `x` are the same in both states. -/
def kept (s t : SvmState) (x : UInt64) : Bool :=
  let n := 80 + (s.readU64 (x + 80)).toNat + 8
  (List.range n).all fun i => i < 40 || (72 ≤ i && i < 80) || s.mem (x + UInt64.ofNat i) == t.mem (x + UInt64.ofNat i)

/-- The account has no data and belongs to the System program. -/
def unused (p : Place) : Bool := p.1.readU64 (p.2 + 80) == 0 && ownedBy (0, 0, 0, 0) p

/-- The word of a lot's shares. -/
def lockOf (p : Place) : UInt64 := (image p.1 p.2).word Lot.lock

/-- No epoch record, and no lot with shares. -/
def idle (p : Place) : Bool := !marked p || (image p.1 p.2).word 0 == lotMagic && lockOf p == 0

/-- The premises of `Passing` and its conclusions, for a run of `n` accounts with the pool at `p`: every account is at one of the
    places `base i`, which are 32,768 bytes apart, with its length recorded and small enough; two positions with one key hold one
    account; the pool records the key of the release escrow, and for none of its other accounts, before and after; the pool is
    none of the accounts `js`; `Mute` and `Distinct`; `Elsewhere` for another pool, for which the run is a step too; and, which
    follows, the release escrow is none of the accounts `js`; those at `bound` have no mark before, those at `js` none after; the
    three words of the pool stay, and so does every account that is none of the listed ones; and what the run creates, closes or
    leaves as a receipt, `own`, was the Wrapper's or unused and is no epoch record and no lot with shares, before and after. -/
def passes (r : SvmStep Unit) (s : SvmState) (n : Nat) (p : UInt64) (own bound js : List UInt64) : Bool :=
  let t := exit r s
  let all := (List.range n).map UInt64.ofNat
  let at' (u : SvmState) (j : UInt64) : Place := (u, role s arr j)
  accepted r && s.stackSp.toNat ≥ 8192 &&
  (all.all fun i => (all.any fun j => role s arr i == base j) && decide ((s.readU64 (role s arr i + 80)).toNat ≤ 10240) &&
    s.callerSlotOrigDataLens (role s arr i) == some (s.readU64 (role s arr i + 80))) &&
  (all.all fun i => all.all fun j => role s arr i == role s arr j || !sameKey s (role s arr i) (role s arr j)) &&
  apart s p js && namesTill s (role s arr p) escrowKey && namesTill t (role s arr p) escrowKey &&
    namesOthers s (role s arr p) escrowKey && namesOthers t (role s arr p) escrowKey &&
    mute s n (role s arr p) escrowKey && distinct s (role s arr p) escrowKey && elsewhere s n (role s arr p) &&
    (js.all fun j => !nameIs s (role s arr j) escrowKey) &&
  (bound.all fun j => !marked (at' s j)) && (js.all fun j => !marked (at' t j)) &&
  books (at' t p) == books (at' s p) &&
  (all.all fun i => i == p || ((own ++ js).any fun j => role s arr j == role s arr i) || kept s t (role s arr i)) &&
  own.all fun j => (ownedBy programId (at' s j) || unused (at' s j)) && idle (at' s j) && idle (at' t j)

/-! ### The states. The accounts are those of the checks of the redemption, by their place there. -/

/-- 100 shares are locked in the epoch 7, and 500 are unpaid. The pool records the key of its release escrow. -/
def start : SvmState := putKey (LpRequestChecks.asking 1) (base 1 + 88 + Pool.releaseEscrow) escrowKey

/-- The accounts at these places, in this order. -/
def list (s : SvmState) (l : List UInt64) : SvmState := putKey (lay (l.map fun i => (s, base i)) s) prog programId

/-- The same with the pool in front, which does not sign; `lay` lets the first account sign. -/
def unsigned (s : SvmState) (l : List UInt64) : SvmState := (list s l).writeU8 (base 0 + 1) 0

/-! ### SettleFees and ClaimFees -/

def fees : SvmState := unsigned start [1, 3, 4, 6, 7, 8, 9, 10, 11, 12]
def afterFees := settleFeesAlone arr prog fees

/- The market's reward of 1,003 arrives, and the capital grows by the pool's part of it. -/
#guard passes afterFees fees 10 0 [] [1, 2, 4, 6] [1, 2, 4, 6] && apart fees 1 [2, 4, 6] && apart fees 2 [1, 4, 6] &&
  books (fees, base 0) == (100, 7, 500) && (exit afterFees fees).readU64 (base 1 + 88 + Mkt.rewardAccrued) == 0 &&
  (exit afterFees fees).readU64 (base 2 + 88 + Pfl.capital) == 5803

/-- The treasury has an account for quote. -/
def treasury : SvmState :=
  holding start 22 (0x2222, 9, 9, 9) quoteMint
    (Policy.LP_TREASURY_OWNER_0, Policy.LP_TREASURY_OWNER_1, Policy.LP_TREASURY_OWNER_2, Policy.LP_TREASURY_OWNER_3) 3
def claim : SvmState := unsigned treasury [1, 7, 10, 22, 11]
def afterClaim := claimFees arr prog claim

/- The 50 that are held for the treasury. -/
#guard passes afterClaim claim 5 0 [] [1] [1, 3] && held (exit afterClaim claim) (base 3) == 53 &&
  books (claim, base 0) == (100, 7, 500)

/-! ### CollectLpRequest and CancelLpRequest -/

/-- The request is a receipt for 60. -/
def receipt : SvmState := (start.writeU8 (base 14 + 88 + Req.state) 3).writeU64 (base 14 + 88 + Req.owedQuote) 60
def collect : SvmState := list receipt [15, 1, 14, 18, 19, 16, 17, 10, 2, 11]
def afterCollect := collectRequest arr prog collect

#guard passes afterCollect collect 10 1 [2] [3, 4] [3, 5] && held (exit afterCollect collect) (base 5) == 100 &&
  LpPassing.sentTo collect arr == [3, 5] && books (collect, base 1) == (100, 7, 500) &&
  (exit afterCollect collect).readU64 (base 2 + 80) == 0

/-- The market is resolved and the owner cancels: the signer, account 0, is the owner of the request, account 6. -/
def cancel : SvmState :=
  putWords (list (start.writeU8 (base 3 + 88 + Mkt.status) 2) [15, 1, 3, 5, 13, 14, 15, 19, 17, 2, 11, 20]) [(arr + 8 * 6, base 0)]
def afterCancel := cancelLpRequest arr prog 12 cancel

/- The 200 shares come back, and request and reserved lot are closed. -/
#guard passes afterCancel cancel 12 1 [5, 11] [7] [7, 8] && apart cancel 5 [7, 8] && held (exit afterCancel cancel)
    (base 8) == 205 &&
  books (cancel, base 1) == (100, 7, 500) && (exit afterCancel cancel).readU64 (base 5 + 80) == 0 &&
  (exit afterCancel cancel).readU64 (base 11 + 80) == 0

/-! ### RedeemResolved and RecoverOrphan -/

/-- The market is resolved and no share is locked. The 500 of an earlier epoch are still unpaid. -/
def resolved : SvmState :=
  let s := putWords (LpRequestChecks.asking 0) [(base 1 + 88 + Pool.lockedShares, 0), (base 17 + 88 + tokenAmount, 300)]
  (putKey s (base 1 + 88 + Pool.releaseEscrow) escrowKey).writeU8 (base 3 + 88 + Mkt.status) 2

/-- The instruction asks for 300 shares and at least 1. -/
def data : UInt64 := 0x2ffffd000
def terminal : SvmState :=
  putWords (list resolved [15, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 16]) [(data + 1, 300), (data + 9, 1)]
def afterTerminal := redeemResolved arr data prog terminal

/- A third of the capital of 5,803 and the margin of 57. -/
#guard passes afterTerminal terminal 16 1 [] [2, 3, 4, 7, 9] [2, 3, 4, 7, 9, 14, 15] && apart terminal 3 [4, 7, 9] &&
  apart terminal 4 [3, 7, 9] && books (terminal, base 1) == (0, 7, 500) &&
  (exit afterTerminal terminal).readU64 (base 2 + 88 + mintSupply) == 600 && held (exit afterTerminal terminal)
      (base 15) == 40 + 1953

/-- Nobody holds a share, and no request is open. -/
def ownerless : SvmState :=
  putWords resolved [(base 2 + 88 + mintSupply, 0), (base 1 + 88 + Pool.pendingDepositQuote, 0),
    (base 1 + 88 + Pool.pendingRedeemShares, 0), (base 1 + 88 + Pool.owedQuote, 0), (base 1 + 88 + Pool.owedShares, 0)]
def orphan : SvmState := unsigned ownerless [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def afterOrphan := recoverOrphan arr prog orphan

#guard passes afterOrphan orphan 13 0 [] [2, 3, 6, 8] [2, 3, 6, 8] && apart orphan 2 [3, 6, 8] && apart orphan 3 [2, 6, 8] &&
  books (orphan, base 0) == (0, 7, 500) && (exit afterOrphan orphan).readU64 (base 0 + 88 + Pool.ownerlessAccrued) != 0

/-! ### ExecuteLpRequest for a request to deposit -/

/-- The stand-in of the redemption, and the mint of the Token program: op 7 with three accounts. Core's op 7 has more. -/
def minting (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  if m inv.dataPtr == 7 && inv.metasLen == 3 then
    let at' (i : UInt64) := CurveChecks.word m (inv.metasPtr + 16 * i) - 8 + 88
    let amount := CurveChecks.word m (inv.dataPtr + 1)
    [(at' 0 + mintSupply, amount), (at' 1 + tokenAmount, amount)]
  else LpRedeemChecks.acts m inv

/-- The request at account 14 deposits 540 for at least `least` shares. It stands in the place of the lot as well, as the dispatch
    lists it when the instruction has 20 accounts. The pool names its release escrow. -/
def deposit (least : UInt64) : SvmState :=
  let s := putWords start [(base 14 + 88 + Req.amount, 540), (base 14 + 88 + Req.minOut, least),
    (base 14 + 88 + Req.maxForfeit, 0), (base 3 + 88 + Mkt.lastOracleSlot, 1000), (base 3 + 88 + Mkt.maxStaleness, 100)]
  let s := list (s.writeU8 (base 14 + 88 + Req.kind) 0) ((List.range 20).map UInt64.ofNat ++ [14])
  { putWords s [(arr + 8 * 20, base 14)] with cpiHandler := LpFeeChecks.adding minting }
def executed (s : SvmState) := executeLpRequest arr prog 20 s

/-- Share supply, capital, deposit escrow, share escrow, the owner's quote and shares, the shares that the request says are owed,
    and the length of the request. -/
def moved (t : SvmState) : List UInt64 :=
  [t.readU64 (base 2 + 88 + mintSupply), t.readU64 (base 4 + 88 + Pfl.capital), held t (base 18), held t (base 19),
    held t (base 16), held t (base 17), t.readU64 (base 14 + 88 + Req.owedShares), t.readU64 (base 14 + 80)]

/-- The request is closed, or it has the mark of a request and can be collected. -/
def ended (t : SvmState) : Bool :=
  t.readU64 (base 14 + 80) == 0 ||
    t.readU64 (base 14 + 88) == requestMagic && t.readU8 (base 14 + 88 + Req.state) == stateCollectible.toUInt8

/-- The premises and conclusions of the step, the premises that `Accepted.execute` adds, how the request has `ended`, and what the
    run has `moved`. -/
def executes (s : SvmState) (after : List UInt64) : Bool :=
  let r := executed s
  passes r s 21 1 [14] [2, 3, 4, 7, 9, 18, 19] [2, 3, 4, 7, 9, 16, 17, 18, 19] && books (s, base 1) == (100, 7, 500) &&
    s.readU8 (role s arr 14 + 88 + Req.kind) == 0 && role s arr 20 == role s arr 14 && apart s 3 [4, 7, 9] && apart s 4 [3, 7, 9] &&
    apart s 14 [1, 2, 3, 4, 7, 9, 16, 17, 18, 19] && ended (exit r s) && moved (exit r s) == after

#guard moved (deposit 1) == [900, 5000, 600, 700, 40, 5, 0, requestSize]

/- 91 shares cost 536. They go to the owner with the rest of 4, and the request is closed. The capital also takes 803 of
   the fees. -/
#guard executes (deposit 1) [991, 6339, 60, 700, 44, 96, 0, 0]

/- The owner's share account is frozen: the shares go into the share escrow, and the request is a receipt for them that can
   be collected. -/
#guard executes ((deposit 1).writeU8 (base 17 + 88 + Tok.state) 2) [991, 6339, 60, 791, 44, 5, 91, requestSize]

/- The amount does not buy 100 shares: it goes back behind the fee settlement. -/
#guard executes (deposit 100) [900, 5803, 60, 700, 580, 5, 0, 0]

/- The market is resolved: the amount goes back without a price and without a fee settlement. -/
#guard executes ((deposit 1).writeU8 (base 3 + 88 + Mkt.status) 2) [900, 5000, 60, 700, 580, 5, 0, 0]

/-! ### The premises can be met (proved) -/

/-- The accounts of the checks of the redemption, with their bytes. -/
def listed : SvmState := LpRequestChecks.asking 0

/-- The premises of `accepted_leaves` for `RecoverOrphan` hold together in a state of bytes, except that the run is accepted, which
    the last `#guard` evaluates in another state. The list is that of the thirteen accounts from the second on. -/
theorem leaving_met : PerpUpG0003.Payment.Input listed (arr + 8) 13 ∧ PerpUpG0003.Steps.Near listed prog ∧
    8192 ≤ listed.stackSp.toNat ∧ Spaced CurveChecks.room listed (arr + 8) 13 ∧ Lengths CurveChecks.room listed (arr + 8) 13 ∧
    KeyApart listed (arr + 8) 0 [2, 3, 6, 8] ∧ KeyApart listed (arr + 8) 2 [3, 6, 8] ∧ KeyApart listed (arr + 8) 3 [2, 6, 8] := by
  have m : LpRequested.Entry CurveChecks.room listed arr prog 21 := (LpRequestChecks.request_met 0).1
  generalize listed = s at m ⊢
  obtain ⟨i, e⟩ := LpTerminal.behind m.input (by decide)
  have next (j : UInt64) (l : j.toNat < 13) : (j + 1).toNat < 21 := by
    rw [show (j + 1).toNat = j.toNat + 1 from PerpUpG0003.Steps.plus (n := 1) (by simp; omega)]; omega
  refine ⟨i, m.own, by have := m.stack; omega, fun j k lj lk => ?_, fun j l => ?_, LpTerminal.keys_behind m.input (by decide)
    (fun j n => m.keys.pool j ?_) m.keys.market fun j n => ?_⟩
  · have a : Beside CurveChecks.room (role s arr (j + 1)) (role s arr (k + 1)) := m.spaced (j + 1) (k + 1) (next j lj) (next k lk)
    rwa [show s.readU64 (arr + 8 + 8 * j) = _ from e j lj, show s.readU64 (arr + 8 + 8 * k) = _ from e k lk]
  · have a : Sized CurveChecks.room s (role s arr (j + 1)) := m.lens (j + 1) (next j l)
    rwa [show s.readU64 (arr + 8 + 8 * j) = _ from e j l]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at n ⊢
    rcases n with rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at n
    rcases n with rfl | rfl | rfl
    · exact (m.keys.market 4 (by simp)).symm
    · exact m.keys.portfolio 7 (by simp)
    · exact m.keys.portfolio 9 (by simp)

end PerpUpG0004.LpLeavingChecks
