/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted redemption is worth, in natural numbers and against the model: the payment is the share of the pool value
  that the model computes, it is at most the quote that was available, the shares that stay lose nothing by it, and the unpaid
  amount of settled epochs stays covered. All of it follows from `LpExecuted.execution_orders`.
-/
import PerpUpG0004.LpExecuted

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRedeemValue

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpExecuted PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpRedeemed (paidTo)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpCollected (role held unpaid Covered)
open PerpUpG0004.LpCohortSettled (lockedOf supplyOf marginOf initialOf epochOf Pending Figures)
open PerpUpG0004.CallFrame (Same Beside)
open PerpUpG0003.Payment (Account)

variable {room : UInt64 → Nat} {s t : SvmState} {arr way clock profit : UInt64} {g : Plan}

/-- An accepted execution of a request to redeem. Either account that can be paid is a `Payee`. -/
structure Accepted (room : UInt64 → Nat) (s t : SvmState) (arr way clock : UInt64) : Prop where
  start : Start room s arr way
  payees : Payee s arr 16 ∧ Payee s arr 18
  run : executePriced arr way (role s arr 14 + 88) clock s = .ok () t

/-- An accepted execution has sent the shares back, or redeemed them. Which of the two is the plan's `returned`. -/
theorem Accepted.outcome (h : Accepted room s t arr way clock) :
    ∃ g : Plan, g.out.returned = true ∨ g.out.returned = false ∧ (∃ profit, Worth s arr g profit) ∧ Executed room s t arr g := by
  obtain ⟨g, k⟩ := execution_orders (clock := clock) h.start
  refine ⟨g, ?_⟩
  rcases k.2 _ _ h.run with r | ⟨r, w, x⟩
  · exact .inl r.1
  · refine .inr ⟨r, w, x ?_⟩
    unfold paidTo
    split
    · exact h.payees.2
    · exact h.payees.1

/-! ### The numbers -/

/-- The payment in natural numbers. The premise is that no more shares are redeemed than there are ordinary ones; the program does
    not check it, it compares 64-bit words after the burn, and the Token program refuses to burn more than there are. -/
structure Numbers (s : SvmState) (arr : UInt64) (g : Plan) : Prop where
  total : (totalOf g.values (role s arr)).toNat = (supplyOf s (role s arr)).toNat + (lockedOf s (role s arr)).toNat
  equity : (equityOf g.values (role s arr)).toNat = (capitalOf g.values (role s arr 4)).toNat + (marginOf g.values
    (role s arr)).toNat
  /-- The number of shares paid is the model's. -/
  paid : g.out.paid.toNat = LpModel.payable (sharesOf s arr).toNat (supplyOf s (role s arr)).toNat (totalOf g.values
    (role s arr)).toNat
    (equityOf g.values (role s arr)).toNat (quoteOf g.values (role s arr)).toNat
  /-- The payment is their part of the equity, rounded down. -/
  pay : g.out.pay.toNat = g.out.paid.toNat * (equityOf g.values (role s arr)).toNat / (totalOf g.values (role s arr)).toNat
  /-- It is at most the quote that may leave the pool. -/
  most : g.out.pay.toNat ≤ (quoteOf g.values (role s arr)).toNat
  /-- Every share of the request is paid or locked. -/
  split : g.out.paid.toNat + (lockOf s arr g).toNat = (sharesOf s arr).toNat

theorem share_zero (v T : UInt64) : shareOf 0 v T = 0 := quotient_zero v T

theorem worth_numbers (w : Worth s arr g profit) (some' : sharesOf s arr ≤ supplyOf s (role s arr)) : Numbers s arr g := by
  have l := UInt64.le_iff_toNat_le.mp some'
  have tot : (totalOf g.values (role s arr)).toNat = (supplyOf s (role s arr)).toNat + (lockedOf s (role s arr)).toNat := by
    unfold totalOf
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt w.totalFits, w.shares.1, w.shares.2]
  have eq : (equityOf g.values (role s arr)).toNat = (capitalOf g.values (role s arr 4)).toNat + (marginOf g.values
    (role s arr)).toNat := by
    unfold equityOf
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt w.equityFits
  have paid := w.decided.calculated (by rw [w.shares.1]; exact some')
  rw [w.shares.1] at paid
  have le := LpModel.payable_le (sharesOf s arr).toNat (supplyOf s (role s arr)).toNat (totalOf g.values (role s arr)).toNat
    (equityOf g.values (role s arr)).toNat (quoteOf g.values (role s arr)).toNat
  rw [← paid] at le
  have pay : g.out.pay.toNat = g.out.paid.toNat * (equityOf g.values (role s arr)).toNat / (totalOf g.values (role s arr)).toNat :=
    by
    rw [w.decided.payment]
    rcases Nat.eq_zero_or_pos (totalOf g.values (role s arr)).toNat with z | pos
    · have p0 : g.out.paid = 0 := UInt64.toNat_inj.mp (by change _ = 0; omega)
      rw [p0, share_zero, z]; simp
    · exact LpModel.share_exact _ _ _ pos (by omega)
  refine ⟨tot, eq, paid, pay, ?_, ?_⟩
  · rw [pay, paid]; exact LpModel.payment_le_available _ _ _ _ _ l
  · unfold lockOf
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]; omega

/-- The supply and the total after the redemption: the shares that are paid leave the total, those that are locked stay in it. -/
theorem redeemed_totals (x : Executed room s t arr g) (n : Numbers s arr g) (some' : sharesOf s arr ≤ supplyOf s (role s arr)) :
    (supplyOf t (role s arr)).toNat + (sharesOf s arr).toNat = (supplyOf s (role s arr)).toNat ∧
      (supplyOf t (role s arr)).toNat + (lockedOf t (role s arr)).toNat + g.out.paid.toNat = (totalOf g.values
        (role s arr)).toNat := by
  have l := UInt64.le_iff_toNat_le.mp some'
  have a := x.locked; have b := n.split; have c := n.total
  have d : (supplyOf t (role s arr)).toNat = (supplyOf s (role s arr)).toNat - (sharesOf s arr).toNat := by
    rw [x.supply, UInt64.toNat_sub_of_le _ _ some']
  omega

/-- **The shares that stay lose nothing.** What the equity `E` keeps after the payment is, for each of the shares that stay,
    ordinary or locked, at least what it was for each of the `T` shares before: `E x (shares after) ≤ (E - payment) x T`. `E` is
    the capital and the locked margin after the fee settlement; Core's own later changes of the margin are not part of the
    statement. -/
theorem no_dilution (x : Executed room s t arr g) (n : Numbers s arr g) (some' : sharesOf s arr ≤ supplyOf s (role s arr)) :
    (equityOf g.values (role s arr)).toNat * ((supplyOf t (role s arr)).toNat + (lockedOf t (role s arr)).toNat) ≤
      ((capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat) * (totalOf g.values (role s arr)).toNat := by
  have a := (redeemed_totals x n some').2
  have b := x.capital
  have c := n.equity
  have d : g.out.pay.toNat * (totalOf g.values (role s arr)).toNat ≤ g.out.paid.toNat * (equityOf g.values (role s arr)).toNat := by
    rw [n.pay]; exact Nat.div_mul_le_self _ _
  have e : (capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat = (equityOf g.values
    (role s arr)).toNat - g.out.pay.toNat := by omega
  have f : (supplyOf t (role s arr)).toNat + (lockedOf t (role s arr)).toNat = (totalOf g.values
    (role s arr)).toNat - g.out.paid.toNat := by omega
  rw [e, f, Nat.mul_sub, Nat.sub_mul, Nat.mul_comm _ g.out.paid.toNat]
  omega

/-! ### The claims of others -/

/-- **Settled epochs stay covered.** The unpaid amount of the pool and the balance of an escrow that is none of the 21 accounts
    are the same before and after, so what covered the unpaid amount still does. -/
theorem settled_covered (x : Executed room s t arr g) {escrow : UInt64} (a : Account escrow)
    (d : ∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) escrow ∧ escrow ≠ role s arr i) :
    unpaid t (role s arr 1) = unpaid s (role s arr 1) ∧ held t escrow = held s escrow ∧
      (Covered s (role s arr 1) escrow → Covered t (role s arr 1) escrow) := by
  have e1 : unpaid t (role s arr 1) = unpaid s (role s arr 1) :=
    x.words Pool.settledUnpaid (by unfold PerpUpG0004.LpCohortSettled.Calm; decide) (by decide) (by decide)
  have e2 : held t escrow = held s escrow :=
    (x.spares escrow a (fun i l => (d i l).1) fun ⟨i, l, e⟩ => absurd e (d i l).2).word a (o := tokenAmount) (by decide)
  exact ⟨e1, e2, fun c => by unfold Covered at c ⊢; rwa [e1, e2]⟩

/-- **A payment that stays owed is covered.** If the deposit escrow, account 18, held at least the pending deposits and what the
    pool owes in quote, it does so afterwards. The premise `sum` is that its balance and the payment fit 64 bits; the program
    compares words. -/
theorem owed_covered (x : Executed room s t arr g) (w : Worth s arr g profit) (owes : g.out.owed ≠ 0)
    (sum : (held s (role s arr 18)).toNat + g.out.pay.toNat < 2 ^ 64)
    (enough : (s.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat +
      (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤
      (held s (role s arr 18)).toNat) :
    (t.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat + (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤
      (held t (role s arr 18)).toNat := by
  have e : g.out.owed = g.out.pay := w.whole.resolve_left owes
  have k := x.gain
  rw [show paidTo g.out.owed g.out.pay = 18 from ite_eq_left e] at k
  rw [x.words Pool.pendingDepositQuote (by unfold PerpUpG0004.LpCohortSettled.Calm; decide) (by decide) (by decide), x.owes, k,
    UInt64.toNat_add, Nat.mod_eq_of_lt sum, e]
  omega

/-! ### The model -/

/-- The request `r` of the model has the words of account 14, a pending request to redeem. -/
structure Asked (r : LpModel.Request) (s : SvmState) (arr : UInt64) : Prop where
  deposit : r.deposit = false
  amount : r.amount = (sharesOf s arr).toNat
  minOut : r.minOut = (s.readU64 (role s arr 14 + 88 + Req.minOut)).toNat
  maxForfeit : r.maxForfeit = (s.readU64 (role s arr 14 + 88 + Req.maxForfeit)).toNat
  acceptZero : r.acceptZero = true ↔ flagsOf s arr &&& 1 ≠ 0
  noLock : r.noLock = true ↔ flagsOf s arr &&& 4 ≠ 0

/-- **The redemption is the model's.** For every model state `x` with the figures that the program reads after the fee settlement,
    and with the pool's pending and owed amounts of the entry, the model redeems too: it pays the same shares and the same amount,
    and ends with the supply, the locked shares, the capital, the epoch, the pending shares and the owed quote that the run
    leaves. Two premises are about amounts: `some'` as for `Numbers`, and that equity and pending profit fit 64 bits together,
    since above that the program counts the largest word and the model the true sum. -/
theorem redemption_model (x : Executed room s t arr g) (w : Worth s arr g profit) (some' : sharesOf s arr ≤ supplyOf s (role s arr))
    (sum : (equityOf g.values (role s arr)).toNat + profit.toNat < 2 ^ 64)
    {y : LpModel.State} {r : LpModel.Request} (f : Figures y g.values (role s arr) profit) (q : Asked r s arr)
    (waits : y.pendingRedeem = (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat)
    (owes : y.owedQuote = (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat) (sharesOk : Bool) :
    LpModel.redeemReturns y r = false ∧ LpModel.paidFor y r = g.out.paid.toNat ∧ LpModel.paymentFor y r = g.out.pay.toNat ∧
      let z := LpModel.executeRedemption y r (decide (g.out.owed = 0)) sharesOk
      z.supply = (supplyOf t (role s arr)).toNat ∧ z.locked = (lockedOf t (role s arr)).toNat ∧
        z.free = (capitalOf t (role s arr 4)).toNat ∧
        z.epoch = (epochOf t (role s arr)).toNat ∧ z.pendingRedeem =
          (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat ∧
        z.owedQuote = (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat := by
  have n := worth_numbers w some'
  have l := UInt64.le_iff_toNat_le.mp some'
  have ys : y.supply = (supplyOf s (role s arr)).toNat := by rw [f.supply, w.shares.1]
  have yl : y.locked = (lockedOf s (role s arr)).toNat := by rw [f.locked, w.shares.2]
  have yt : y.total = (totalOf g.values (role s arr)).toNat := by rw [n.total, LpModel.State.total, ys, yl]
  have ye : y.equity = (equityOf g.values (role s arr)).toNat := by rw [n.equity, LpModel.State.equity, f.free, f.margin]
  have yq : y.quote = (quoteOf g.values (role s arr)).toNat := by
    unfold quoteOf
    rw [LpModel.available_exact, LpModel.State.quote, ye, f.free, f.initial]
  have paid : LpModel.paidFor y r = g.out.paid.toNat := by rw [LpModel.paidFor, q.amount, ys, yt, ye, yq, n.paid]
  have pay : LpModel.paymentFor y r = g.out.pay.toNat := by rw [LpModel.paymentFor, paid, ye, yt, n.pay]
  have lock : r.amount - LpModel.paidFor y r = (lockOf s arr g).toNat := by rw [paid, q.amount, ← n.split]; omega
  have forfeit : LpModel.forfeitFor y r ≤ r.maxForfeit := by
    rw [LpModel.forfeitFor, paid, ye, yt, f.profit_, q.maxForfeit]
    have k := UInt64.le_iff_toNat_le.mp w.decided.forfeit
    rcases Nat.eq_zero_or_pos (totalOf g.values (role s arr)).toNat with z | pos
    · rw [z]; simp
    · rwa [LpModel.forfeit_exact _ _ _ _ pos (by have := n.split; have := n.total; omega) sum] at k
  have go : LpModel.redeemReturns y r = false := by
    have k1 := UInt64.le_iff_toNat_le.mp w.decided.asked.1
    simp only [LpModel.redeemReturns, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, GT.gt,
      beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    refine ⟨⟨⟨by rw [pay, q.minOut]; exact k1, ?_⟩, forfeit⟩, ?_⟩
    · by_cases z : g.out.pay = 0
      · right; rw [q.acceptZero.mpr (w.decided.asked.2 z)]; rfl
      · left; rw [pay]; exact fun h => z (UInt64.toNat_inj.mp h)
    · by_cases z : lockOf s arr g = 0
      · left; rw [lock, z]; rfl
      · right
        have k := w.decided.locks z
        cases e : r.noLock with
        | false => rfl
        | true => exact absurd k (q.noLock.mp e)
  have tot := redeemed_totals x n some'
  have xl := x.locked; have xc := x.capital; have xp := x.pending; have xo := x.owes
  have xe : epochOf t (role s arr) = epochOf s (role s arr) :=
    x.words Pool.lockEpoch (by unfold PerpUpG0004.LpCohortSettled.Calm; decide) (by decide) (by decide)
  have we : epochOf g.values (role s arr) = epochOf s (role s arr) := w.epoch
  refine ⟨go, paid, pay, ?_⟩
  unfold LpModel.executeRedemption
  rw [ite_eq_right (by rw [go]; decide)]
  simp only [LpModel.finish, q.deposit, pay, lock]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ys, q.amount]; omega
  · rw [yl]; omega
  · rw [f.free]; omega
  · rw [f.epoch, we, xe]
  · simp only [Bool.false_eq_true, ite_false]
    rw [waits, q.amount]; omega
  · rw [owes, xo]
    rcases w.whole with z | z
    · simp [z]
    · by_cases z' : g.out.owed = 0
      · simp [z']
      · rw [z] at z'; simp [z', z]

end PerpUpG0004.LpRedeemValue
