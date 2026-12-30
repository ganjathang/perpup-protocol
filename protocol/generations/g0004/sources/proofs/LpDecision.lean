/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The execution decision of the program itself (TH-23, section 11.3 of the released line): `priceOrReturn` of
  `LpExecute.lean`, the function `ExecuteLpRequest` calls after it has checked the request, takes the row
  E1 to E5 that `decisions.json` gives, in the order of the table.

  What it takes for granted stands in `Reads`: the results of the functions that decode the market, the
  clock and the evidence, named by the state in which the program asks for each of them. Whether these
  functions read the right bytes is not shown here.
-/
import PerpUpG0004.Wrapper.LpExecute
import PerpUpG0004.Wrapper.LpTable

namespace PerpUpG0004.LpDecision
open LeanSVM PerpUpG0004.Wrapper

theorem load64 (p o : UInt64) (s : SvmState) : loadU64 p o s = .ok (s.readU64 (p + o)) s := rfl
theorem load8 (p o : UInt64) (s : SvmState) : loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl

/-- The age of the request at the clock's slot, and whether the price account has a round for it. -/
def ageAt (r clock : Ptr) (s : SvmState) : UInt64 := ageOf (s.readU64 (clock + 0)) (s.readU64 (r + Req.requestSlot))
def qualifiesAt (price r : UInt64) (s : SvmState) : Bool :=
  let e := AccountView.dataPtr price
  priceQualifies (s.readU64 (e + Price.postedSlot)) (s.readU64 (e + Price.publishTime)) (s.readU64 (r + Req.requestSlot))
    (s.readU64 (r + Req.requestTime))

/-- An account of the list, as `acc` reads it. -/
def at_ (arr i : UInt64) (s : SvmState) : UInt64 := s.readU64 (arr + 8 * i)

/-- One run up to the decision. `status` is what the market's account says, `usable` what the evidence is.
    The state after the market is `s1`, after the clock `s2`, after the block for the pool values `s3`. -/
structure Reads (arr r clock : Ptr) (s s1 s2 s3 s4 s5 : SvmState) (status : UInt64) (v : Ptr) (positioned : UInt64) (usable : Bool) : Prop where
  market : knownMarket (at_ arr 3 s) (AccountView.dataPtr (at_ arr 1 s)) s = .ok status s1
  time : readClock clock s1 = .ok () s2
  room : stackAlloc PoolVal.priced s2 = .ok v s3
  position : holdsPosition (arr + 8) s3 = .ok positioned s4
  evidence : evidenceUsable (at_ (arr + 8) Blk.price s3) clock s4 = .ok usable s5

/-- The mark, for a pool that holds a position. -/
def atMark (positioned : UInt64) (market price : UInt64) : SolanaM Unit := do
  if positioned != 0 then
    SolanaM.require ((← loadU64 (AccountView.dataPtr market) Mkt.markPrice) == (← loadU64 (AccountView.dataPtr price) Price.price)) errMark

/-- What is left of an execution at a price once the evidence has been accepted. A redemption also needs the mark while anything is open,
    and a deposit a settled price. -/
def afterEvidence (arr way r clock v positioned : Ptr) (kind : UInt8) (market price shown : UInt64) : SolanaM Unit := do
  atMark positioned market price
  if kind != 0 then checkOpenMark (arr + 8)
  if kind == 0 then SolanaM.require ((← loadU64 (AccountView.dataPtr shown) Price.settled) == 1) errEvidence
  if kind == 0 then SolanaM.require (!(← overdue (← acc arr 3) (← loadU64 clock 0))) errDepositStale
  refreshPool (arr + 8) 0
  settleFees (arr + 8) (← dataAt arr 1)
  readPriced (arr + 8) v clock
  checkNear arr r v kind
  if kind == 0 then executeDeposit arr way r v else executeRedemption arr way r v

/-- **TH-23, the program.** `priceOrReturn` returns the asset, refuses with the code of the table, or goes
    on past the evidence, exactly as rows E1 to E5 say. Outside an Active market it reads no clock. -/
theorem decision_is_table {arr way r clock v positioned status : UInt64} {s s1 s2 s3 s4 s5 : SvmState} {usable : Bool}
    (h : Reads arr r clock s s1 s2 s3 s4 s5 status v positioned usable) :
    match LpTable.execute (status == 0) (qualifiesAt (at_ arr 5 s3) r s3) usable (ageAt r clock s2).toNat with
    | .returned => priceOrReturn arr way r clock s = returnAsset arr way r (if status == 0 then s2 else s1)
    | .refused code => ∃ c t, c.toNat = code ∧ priceOrReturn arr way r clock s = .err c t
    | .priced => priceOrReturn arr way r clock s =
        afterEvidence arr way r clock v positioned (s3.readU8 (r + Req.kind)) (at_ (arr + 8) Blk.market s5)
          (at_ (arr + 8) Blk.price s3) (at_ arr 5 s3) s5 := by
  obtain ⟨m, c, a, p, e⟩ := h
  have start : priceOrReturn arr way r clock s =
      (if status != 0 then returnAsset arr way r s1
       else if executesPriced true (ageAt r clock s2) then executePriced arr way r clock s2 else returnAsset arr way r s2) := by
    unfold at_ at m
    simp only [priceOrReturn, pricesRequest, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, dataAt, acc, load64, m, ageAt]
    by_cases z : status = 0
    · simp only [z, bne_self_eq_false, Bool.false_eq_true, ite_false, c, load64, SolanaM.bind, SolanaM.pure]
      split <;> simp_all
    · simp [z, SolanaM.pure]
  have priced : executePriced arr way r clock s2 =
      (if qualifiesAt (at_ arr 5 s3) r s3 then
        if usable then afterEvidence arr way r clock v positioned (s3.readU8 (r + Req.kind)) (at_ (arr + 8) Blk.market s5)
          (at_ (arr + 8) Blk.price s3) (at_ arr 5 s3) s5 else .err errEvidence s5
       else .err errNoRound s3) := by
    unfold at_ at e
    unfold at_
    cases q : qualifiesAt (s3.readU64 (arr + 8 * 5)) r s3 <;> simp only [qualifiesAt] at q <;> cases usable <;>
      simp only [executePriced, afterEvidence, atMark, checkValuation, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, acc, dataAt,
        load64, load8, a, q, p, e, SolanaM.require, SolanaM.fail, Bool.false_eq_true, ite_false, ite_true, beq_self_eq_true,
        Bool.true_or, Bool.true_and]
    all_goals by_cases x : (positioned != 0) = true
    all_goals simp only [x, ite_true, ite_false, SolanaM.bind, load64, SolanaM.pure, Bool.false_eq_true]
  rw [start]
  have limit : executesPriced true (ageAt r clock s2) = !decide (1500 ≤ (ageAt r clock s2).toNat) := by
    have d : ageAt r clock s2 < 1500 ↔ (ageAt r clock s2).toNat < 1500 := UInt64.lt_iff_toNat_lt
    have n : Policy.LP_PRICE_WINDOW_SLOTS = 1500 := by decide
    simp only [executesPriced, n, d, Bool.true_and]
    by_cases x : (ageAt r clock s2).toNat < 1500 <;> simp [x, Nat.not_le.mpr, Nat.not_lt.mp]
  rw [limit, priced]
  unfold LpTable.execute
  by_cases z : status = 0
  · by_cases x : 1500 ≤ (ageAt r clock s2).toNat
    · simp [z, x]
    · cases qualifiesAt (at_ arr 5 s3) r s3 <;> cases usable <;> simp [z, x, errNoRound, errEvidence]
  · simp [z]

end PerpUpG0004.LpDecision
