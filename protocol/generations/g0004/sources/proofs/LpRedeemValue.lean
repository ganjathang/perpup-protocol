/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted execution of a request to redeem has done, which branch it took, and what an accepted redemption is worth in
  natural numbers and against the model. The plan is one of the run (`Follows`), which fixes
  its values and its decision (`Traced.unique`). The results have these premises:
  * the numbers, that a pool without equity is not asked for more shares than its supply has;
  * the agreement with the model: besides, equity and pending profit fit 64 bits together;
  * a payment that stays owed is covered: the balance of the deposit escrow and the payment fit 64 bits, and it covered what was
    pending and owed before.
  All of it follows from `LpExecuted.execution_orders`.
-/
import PerpUpG0004.LpExecuted

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRedeemValue

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpExecuted PerpUpG0004.LpExecuteSteps
open PerpUpG0004.LpRedeemed (paidTo askedFor)
open PerpUpG0004.LpFeesSettled (capitalOf)
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpFigures (supplyOf marginOf initialOf Figures Calm)
open PerpUpG0004.LpReturned (Returned)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0003.Steps (Makes)
open PerpUpG0004.CallFrame (Same Beside)
open PerpUpG0003.Payment (Account)

variable {room : UInt64 → Nat} {s t : SvmState} {arr way clock profit reserve drop : UInt64} {g : Plan}

/-- An accepted execution of a request to redeem. Either account that can be paid is a `Payee`, and the owner's share account is
    a `Taker` beside it. -/
structure Accepted (room : UInt64 → Nat) (s t : SvmState) (arr way clock : UInt64) : Prop where
  start : Start room s arr way
  payees : Payee s arr 15 ∧ Payee s arr 17
  takers : Taker s arr 15 ∧ Taker s arr 17
  run : executePriced arr way (role s arr 13 + 88) clock s = .ok () t

/-- The branch that the program takes from `s`: the steps up to the reading of the values succeed, and by the values read (`Chosen`)
    the shares go back or not. This speaks about the entry and the program alone, not about a plan. In the first case a request
    may also wait: then the run is refused unless its user is the caller (`Accepted.waited`). -/
def Takes (s : SvmState) (arr clock : UInt64) (back : Bool) : Prop :=
  ∃ v m z g, valued arr (role s arr 13 + 88) clock s = .ok (v, s.readU8 (role s arr 13 + 88 + Req.kind)) m ∧
    readPriced (arr + 8) v clock m = .ok () z ∧ Chosen z arr v g ∧ g.returned = back

/-- The orders of the run are those of the plan, and the run is `Traced` with it. -/
def Follows (s t : SvmState) (arr way clock : UInt64) (g : Plan) (v : UInt64) (z : SvmState) : Prop :=
  Makes (execution (acct s (arr + 8)) (role s arr) (askedFor s arr) g) (executePriced arr way (role s arr 13 + 88) clock) s ∧
    Traced s t arr way clock g v z

theorem Traced.branch {v : UInt64} {z : SvmState} {back : Bool} (a : Traced s t arr way clock g v z)
    (b : Takes s arr clock back) : g.out.returned = back := by
  obtain ⟨v', m, z', o, e1, e2, c, rfl⟩ := b
  have e := a.reached.symm.trans e1
  simp only [SvmStep.ok.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨rfl, e⟩ := e
  have q := a.read
  rw [e, e2] at q
  simp only [SvmStep.ok.injEq, true_and] at q
  subst q
  exact (a.chosen.unique c).1

/-- **An accepted execution**, with a plan of this run, whose values and decision the run fixes: it took the return branch, or it
    redeemed for what `Worth` says about the values that it read. -/
theorem Accepted.outcome (h : Accepted room s t arr way clock) : ∃ g v z reserve, Follows s t arr way clock g v z ∧
    (Takes s arr clock true ∧ g.out.returned = true ∧ (g.out.left = 0 ∨ g.out.left = askedFor s arr) ∧
        ((g.out.left ≠ askedFor s arr → KeyApart s arr 16 [1, 3, 4, 7, 9, 13]) →
          Returned room s t arr g.out.left Calm [3, 4, 7, 9]) ∨
      Takes s arr clock false ∧ g.out.returned = false ∧ Worth s arr g (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)) ∧
        Executed room s t arr g) := by
  obtain ⟨g, k⟩ := execution_orders (clock := clock) h.start
  obtain ⟨v, z, reserve, tr, r⟩ := k.2 _ _ h.run
  refine ⟨g, v, z, reserve, ⟨k.1, tr⟩, ?_⟩
  have takes : Takes s arr clock g.out.returned := ⟨v, g.values, z, g.out, tr.reached, tr.read, tr.chosen, rfl⟩
  rcases r with ⟨b, w, x⟩ | ⟨b, w, x⟩
  · exact .inl ⟨b ▸ takes, b, w, x⟩
  · refine .inr ⟨b ▸ takes, b, w, x ?_ fun _ => ?_⟩
    all_goals unfold paidTo; split
    · exact h.payees.2
    · exact h.payees.1
    · exact h.takers.2
    · exact h.takers.1

/-- **An accepted run that takes the redemption branch.** -/
theorem Accepted.redeemed (h : Accepted room s t arr way clock) (b : Takes s arr clock false) : ∃ g v z reserve,
    Follows s t arr way clock g v z ∧ g.out.returned = false ∧ Worth s arr g (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)) ∧
      Executed room s t arr g := by
  obtain ⟨g, v, z, reserve, f, ⟨-, r, -⟩ | ⟨-, r⟩⟩ := h.outcome
  · exact absurd (r.symm.trans (Traced.branch f.2 b)) (by decide)
  · exact ⟨g, v, z, reserve, f, r⟩

/-- **An accepted run that takes the return branch.** That the shares arrive in the owner's account is not stated: the program
    does not read a balance again behind the order. -/
theorem Accepted.returned (h : Accepted room s t arr way clock) (b : Takes s arr clock true)
    (taker : KeyApart s arr 16 [1, 3, 4, 7, 9, 13]) : ∃ g v z, Follows s t arr way clock g v z ∧ g.out.returned = true ∧
      Returned room s t arr g.out.left Calm [3, 4, 7, 9] := by
  obtain ⟨g, v, z, reserve, f, ⟨-, r, -, x⟩ | ⟨-, r, -⟩⟩ := h.outcome
  · exact ⟨g, v, z, f, r, x fun _ => taker⟩
  · exact absurd (r.symm.trans (Traced.branch f.2 b)) (by decide)

/-- **Only the user of the request gets the shares back at a price.** An accepted execution that takes the return branch has the
    user of the request as its caller, account 0. Anybody else is refused (`LpExecuteSteps.unfilled_refused`), and the request
    stays. -/
theorem Accepted.by_user (h : Accepted room s t arr way clock) (b : Takes s arr clock true) : ByUser s arr := by
  obtain ⟨g, v, z, -, ⟨-, a⟩, -⟩ := h.outcome
  exact a.user.mp (a.chosen.user (Traced.branch a b))

/-- **An execution by anybody else fills the request within its signed terms**: it takes the redemption branch. -/
theorem Accepted.filled (h : Accepted room s t arr way clock) (other : ¬ ByUser s arr) : Takes s arr clock false := by
  obtain ⟨_, _, _, _, _, ⟨b, -⟩ | ⟨b, -⟩⟩ := h.outcome
  · exact absurd (h.by_user b) other
  · exact b

/-- **An execution by anybody else happens near the mark.** From the mark to the look the pool loses, beyond its unpaid gain, at
    most the exit fee's part of its equity: `drop x 10,000 ≤ equity x 20`, in the values that the run read. -/
theorem Accepted.near (h : Accepted room s t arr way clock) (other : ¬ ByUser s arr) : ∃ g v z, Follows s t arr way clock g v z ∧
    (z.readU64 (v + PoolVal.drop)).toNat * 10000 ≤ (z.readU64 (v + PoolVal.equity)).toNat * 20 := by
  obtain ⟨g, v, z, -, f, -⟩ := h.outcome
  exact ⟨g, v, z, f, f.2.near other⟩

/-! ### The numbers -/

/-- What the burned shares are worth: their part of what is left of the equity at the look, rounded down. -/
def grossOf (s : SvmState) (arr : UInt64) (g : Plan) (drop : UInt64) : Nat :=
  g.out.burned.toNat * (worthOf g.values (role s arr) drop).toNat / (supplyOf s (role s arr)).toNat

/-- The redemption in natural numbers. -/
structure Numbers (s : SvmState) (arr : UInt64) (g : Plan) (reserve drop : UInt64) : Prop where
  equity : (equityOf g.values (role s arr)).toNat = (capitalOf g.values (role s arr 4)).toNat + (marginOf g.values
    (role s arr)).toNat
  /-- **Shares are paid at the worse of the mark and the look**: out of the equity less the loss up to the look. -/
  worth : (worthOf g.values (role s arr) drop).toNat = (equityOf g.values (role s arr)).toNat - drop.toNat
  /-- The number of shares burned is the model's, and the supply has them. -/
  burned : g.out.burned.toNat = LpModel.burnable (askedFor s arr).toNat (supplyOf s (role s arr)).toNat
    (equityOf g.values (role s arr)).toNat (quoteOf g.values (role s arr) reserve).toNat
  within : g.out.burned.toNat ≤ (supplyOf s (role s arr)).toNat
  /-- The payment is what they are worth less the exit fee, which stays in the pool. -/
  pay : g.out.pay.toNat = grossOf s arr g drop - LpModel.feeOf (grossOf s arr g drop) g.out.burned.toNat (supplyOf s (role s arr)).toNat
  /-- It is at most the quote that is free. -/
  most : g.out.pay.toNat ≤ (quoteOf g.values (role s arr) reserve).toNat
  /-- **Every share that was asked for is burned, sent back, or owed to the holder.** -/
  split : g.out.burned.toNat + (backOf s arr g).toNat + g.out.left.toNat = (askedFor s arr).toNat

/-- The premise `some'` concerns a pool without equity alone, where the program burns all shares that were asked for: it compares
    64-bit words after the burn, and the Token program refuses to burn more than there are. -/
theorem worth_numbers (w : Worth s arr g profit reserve drop)
    (some' : equityOf g.values (role s arr) = 0 → askedFor s arr ≤ supplyOf s (role s arr)) : Numbers s arr g reserve drop := by
  have eq : (equityOf g.values (role s arr)).toNat = (capitalOf g.values (role s arr 4)).toNat + (marginOf g.values
    (role s arr)).toNat := by
    unfold equityOf
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt w.equityFits
  have inside : (quoteOf g.values (role s arr) reserve).toNat ≤ (equityOf g.values (role s arr)).toNat := by
    have := (LpModel.available_bounds (capitalOf g.values (role s arr 4)).toNat (equityOf g.values (role s arr)).toNat
      (initialOf g.values (role s arr)).toNat reserve.toNat).2.2
    have k := LpModel.available_exact (capitalOf g.values (role s arr 4)) (equityOf g.values (role s arr))
      (initialOf g.values (role s arr)) reserve
    unfold quoteOf
    omega
  have calc' := w.decided.calculated
  rw [w.shares] at calc'
  have burned : g.out.burned.toNat = LpModel.burnable (askedFor s arr).toNat (supplyOf s (role s arr)).toNat
      (equityOf g.values (role s arr)).toNat (quoteOf g.values (role s arr) reserve).toNat := by
    rw [calc']; exact LpModel.burned_exact _ _ _ _ inside
  have le : g.out.burned ≤ askedFor s arr := by rw [calc']; exact burned_le ..
  have within : g.out.burned.toNat ≤ (supplyOf s (role s arr)).toNat := by
    by_cases z : equityOf g.values (role s arr) = 0
    · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le) (UInt64.le_iff_toNat_le.mp (some' z))
    · have z' : (equityOf g.values (role s arr)).toNat ≠ 0 := fun h => z ((LpModel.zero_iff _).mpr h)
      rw [burned]
      unfold LpModel.burnable
      rw [ite_eq_right z']
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ inside))
  have pos : 0 < (supplyOf s (role s arr)).toNat := by
    have : g.out.burned.toNat ≠ 0 := fun h => w.decided.some' ((LpModel.zero_iff _).mpr h)
    omega
  have worth : (worthOf g.values (role s arr) drop).toNat = (equityOf g.values (role s arr)).toNat - drop.toNat := LpModel.less_exact _ _
  have gross : (shareOf g.out.burned (worthOf g.values (role s arr) drop) (supplyOf s (role s arr))).toNat = grossOf s arr g drop :=
    LpModel.share_exact _ _ _ pos within
  have pay : g.out.pay.toNat = grossOf s arr g drop - LpModel.feeOf (grossOf s arr g drop) g.out.burned.toNat
      (supplyOf s (role s arr)).toNat := by
    have fee := LpModel.fee_exact (shareOf g.out.burned (worthOf g.values (role s arr) drop) (supplyOf s (role s arr))) g.out.burned
      (supplyOf s (role s arr))
    rw [gross] at fee
    rw [w.decided.payment, w.shares]
    unfold payOf
    rw [← calc', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [fee, gross]; exact LpModel.fee_le _ _ _)), fee, gross]
  refine ⟨eq, worth, burned, within, pay, ?_, ?_⟩
  · rw [pay]
    refine Nat.le_trans (Nat.sub_le _ _) ?_
    refine Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (show _ ≤ (equityOf g.values (role s arr)).toNat by omega))) ?_
    rw [burned]
    exact LpModel.payment_le_available _ _ _ _
  · have l := UInt64.le_iff_toNat_le.mp le
    have e : (askedFor s arr - g.out.burned).toNat = (askedFor s arr).toNat - g.out.burned.toNat := UInt64.toNat_sub_of_le _ _ le
    unfold backOf
    rcases w.wholeLeft with q | q
    · rw [q, UInt64.sub_zero, e]; simp; omega
    · rw [q, UInt64.sub_self, e]; simp; omega

/-- **A payment never exceeds what is free after the reserve.** It comes out of the pool's capital, and with it the equity still
    covers the initial margin and the reserve, as the program computes it (`LpReserve` says what that is). -/
theorem paid_from_free (n : Numbers s arr g reserve drop) (pays : g.out.pay ≠ 0) :
    g.out.pay.toNat ≤ (capitalOf g.values (role s arr 4)).toNat ∧
      g.out.pay.toNat + (initialOf g.values (role s arr)).toNat ≤ (equityOf g.values (role s arr)).toNat ∧
      g.out.pay.toNat + reserve.toNat ≤ (equityOf g.values (role s arr)).toNat := by
  have m := n.most
  unfold quoteOf at m
  rw [LpModel.available_exact] at m
  have pos : g.out.pay.toNat ≠ 0 := fun h => pays ((LpModel.zero_iff _).mpr h)
  have b := LpModel.available_bounds (capitalOf g.values (role s arr 4)).toNat (equityOf g.values (role s arr)).toNat
    (initialOf g.values (role s arr)).toNat reserve.toNat
  exact ⟨by omega, by omega, by omega⟩

/-- **A payment meets the holder's signed bounds in proportion.** The least payment and the most unpaid gain to give up were signed
    for all shares of the request. For the shares that are burned each holds at the same rate, without a premise about amounts.
    Nothing is paid, and only a part of the shares is burned, only with the holder's flag for it. -/
theorem signed_bounds (w : Worth s arr g profit reserve drop) :
    (s.readU64 (role s arr 13 + 88 + Req.minOut)).toNat * g.out.burned.toNat ≤ g.out.pay.toNat * (askedFor s arr).toNat ∧
      (forfeitOf g.out.burned (equityOf g.values (role s arr)) profit (supplyOf s (role s arr))).toNat * (askedFor s arr).toNat ≤
        (s.readU64 (role s arr 13 + 88 + Req.maxForfeit)).toNat * g.out.burned.toNat ∧
      (g.out.pay = 0 → flagsOf s arr &&& 1 ≠ 0) ∧ (g.out.burned < askedFor s arr → flagsOf s arr &&& 2 ≠ 0) := by
  have f := w.decided.forfeit
  rw [w.shares] at f
  exact ⟨w.decided.least, f, w.decided.unpaid, w.decided.parted⟩

/-- The supply after the redemption: the burned shares are gone, those that go back or stay owed remain. -/
theorem redeemed_supply (x : Executed room s t arr g) (n : Numbers s arr g reserve drop) :
    (supplyOf t (role s arr)).toNat + g.out.burned.toNat = (supplyOf s (role s arr)).toNat := by
  have a := n.within
  rw [x.supply, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a)]
  omega

/-- **The shares that stay lose nothing, the exit fee included.** What the equity `E` keeps after the payment is, for each of the
    shares that stay, at least what it was for each of the `T` shares before: `E x (shares after) ≤ (E - payment) x T`. `E` is
    the capital and the locked margin after the fee settlement; Core's own later changes of the margin are not part of the
    statement. -/
theorem no_dilution (x : Executed room s t arr g) (n : Numbers s arr g reserve drop) :
    (equityOf g.values (role s arr)).toNat * (supplyOf t (role s arr)).toNat ≤
      ((capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat) * (supplyOf s (role s arr)).toNat := by
  have a := redeemed_supply x n
  have b := x.capital
  have c := n.equity
  have fair : g.out.pay.toNat * (supplyOf s (role s arr)).toNat ≤ g.out.burned.toNat * (equityOf g.values (role s arr)).toNat := by
    rw [n.pay]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ ?_))
    have := n.worth; omega
  have h := LpModel.holds_leave fair
  have e : (capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat = (equityOf g.values
    (role s arr)).toNat - g.out.pay.toNat := by omega
  have f : (supplyOf t (role s arr)).toNat = (supplyOf s (role s arr)).toNat - g.out.burned.toNat := by omega
  rw [e, f]
  exact h

/-- **Nor at the look.** What is left of the equity at the look, `drop` below the mark, is afterwards for each of the shares that
    stay at least what it was: `(E - drop) x (shares after) ≤ (E - payment - drop) x T`, for the same mark and the same look. -/
theorem no_dilution_at_look (x : Executed room s t arr g) (n : Numbers s arr g reserve drop) :
    ((equityOf g.values (role s arr)).toNat - drop.toNat) * (supplyOf t (role s arr)).toNat ≤
      ((capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat - drop.toNat) * (supplyOf s (role s arr)).toNat := by
  have a := redeemed_supply x n
  have b := x.capital
  have c := n.equity
  have fair : g.out.pay.toNat * (supplyOf s (role s arr)).toNat ≤ g.out.burned.toNat * ((equityOf g.values (role s arr)).toNat - drop.toNat) := by
    rw [n.pay, ← n.worth]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
  have h := LpModel.holds_leave fair
  have e : (capitalOf t (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat - drop.toNat = (equityOf g.values
    (role s arr)).toNat - drop.toNat - g.out.pay.toNat := by omega
  have f : (supplyOf t (role s arr)).toNat = (supplyOf s (role s arr)).toNat - g.out.burned.toNat := by omega
  rw [e, f]
  exact h

/-! ### The claims of others -/

/-- **A payment that stays owed is covered.** If the deposit escrow, account 17, held at least the pending deposits and what the
    pool owes in quote, it does so afterwards. The premise `sum` is that its balance and the payment fit 64 bits; the program
    compares words. -/
theorem owed_covered (x : Executed room s t arr g) (w : Worth s arr g profit reserve drop) (owes : g.out.owed ≠ 0)
    (sum : (held s (role s arr 17)).toNat + g.out.pay.toNat < 2 ^ 64)
    (enough : (s.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat +
      (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤
      (held s (role s arr 17)).toNat) :
    (t.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat + (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤
      (held t (role s arr 17)).toNat := by
  have e : g.out.owed = g.out.pay := w.whole.resolve_left owes
  have k := x.gain
  rw [show paidTo g.out.owed g.out.pay = 17 from ite_eq_left e] at k
  rw [x.words Pool.pendingDepositQuote (by unfold LpFigures.Calm; decide) (by decide), x.owes, k,
    UInt64.toNat_add, Nat.mod_eq_of_lt sum, e]
  omega

/-! ### The model -/

/-- The request `r` of the model is a pending request to redeem with the words of account 14. Its owner, its identity and its
    place in the list of a model state are not related to the accounts. -/
structure Asked (r : LpModel.Request) (s : SvmState) (arr : UInt64) : Prop where
  deposit : r.deposit = false
  pending : r.pending = true
  amount : r.amount = (askedFor s arr).toNat
  minOut : r.minOut = (s.readU64 (role s arr 13 + 88 + Req.minOut)).toNat
  maxForfeit : r.maxForfeit = (s.readU64 (role s arr 13 + 88 + Req.maxForfeit)).toNat
  acceptZero : r.acceptZero = true ↔ flagsOf s arr &&& 1 ≠ 0
  takeFree : r.takeFree = true ↔ flagsOf s arr &&& 2 ≠ 0

/-- What the model computes for the request is what the run did: the same branch, shares, payment and accounting fields. -/
def Agrees (s t : SvmState) (arr : UInt64) (g : Plan) (y : LpModel.State) (r : LpModel.Request) : Prop :=
  LpModel.redeemReturns y r = false ∧ LpModel.burnedFor y r = g.out.burned.toNat ∧ LpModel.paymentFor y r = g.out.pay.toNat ∧
    let z := LpModel.executeRedemption y r (decide (g.out.owed = 0)) (decide (g.out.left = 0))
    z.supply = (supplyOf t (role s arr)).toNat ∧ z.free = (capitalOf t (role s arr 4)).toNat ∧
      z.pendingRedeem = (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat ∧
      z.owedQuote = (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ∧
      z.owedShares = (t.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat

/-- **The decision and the listed accounting fields are the model's.** For every model state `y` with the figures that the program
    reads after the fee settlement, and with the pool's pending and owed amounts of the entry, `LpModel.executeRedemption` redeems
    too: it burns the same shares for the same payment, and ends with the supply, the capital, the pending shares and the owed
    amounts that the run leaves. Besides the premise of `Numbers` one is about amounts: equity and pending profit fit 64 bits
    together, since above that the program counts the largest word and the model the true sum. It is
    not stated that the model's `step` accepts the request, and whether the owner's accounts can take what is sent is given to the
    model as what the run found. -/
theorem redemption_model (x : Executed room s t arr g) (w : Worth s arr g profit reserve drop) (n : Numbers s arr g reserve drop)
    (sum : (equityOf g.values (role s arr)).toNat + profit.toNat < 2 ^ 64)
    {y : LpModel.State} {r : LpModel.Request} (f : Figures y g.values (role s arr) profit reserve drop) (q : Asked r s arr)
    (waits : y.pendingRedeem = (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat)
    (owes : y.owedQuote = (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat)
    (owes' : y.owedShares = (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat) : Agrees s t arr g y r := by
  have ys : y.supply = (supplyOf s (role s arr)).toNat := by rw [f.supply, w.shares]
  have ye : y.equity = (equityOf g.values (role s arr)).toNat := by rw [n.equity, LpModel.State.equity, f.free, f.margin]
  have yw : y.worth = (worthOf g.values (role s arr) drop).toNat := by rw [n.worth, LpModel.State.worth, ye, f.drop_]
  have yq : y.quote = (quoteOf g.values (role s arr) reserve).toNat := by
    unfold quoteOf
    rw [LpModel.available_exact, LpModel.State.quote, ye, f.free, f.initial, f.reserve_]
  have burned : LpModel.burnedFor y r = g.out.burned.toNat := by rw [LpModel.burnedFor, q.amount, ys, ye, yq, n.burned]
  have gross : LpModel.grossFor y r = grossOf s arr g drop := by rw [LpModel.grossFor, burned, yw, ys]; rfl
  have pay : LpModel.paymentFor y r = g.out.pay.toNat := by rw [LpModel.paymentFor, LpModel.feeFor, gross, burned, ys, n.pay]
  have some' : g.out.burned.toNat ≠ 0 := fun h => w.decided.some' ((LpModel.zero_iff _).mpr h)
  have within := n.within
  have bounds := signed_bounds w
  have forfeit : LpModel.forfeitFor y r = (forfeitOf g.out.burned (equityOf g.values (role s arr)) profit
      (supplyOf s (role s arr))).toNat := by
    rw [LpModel.forfeit_exact _ _ _ _ (by omega) within sum, LpModel.forfeitFor, burned, ye, ys, f.profit_]
  have go : LpModel.redeemReturns y r = false := by
    simp only [LpModel.redeemReturns, LpModel.scarce, LpModel.goneAtLook, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne]
    rw [burned, pay, forfeit, q.amount, q.minOut, q.maxForfeit, yw, ye]
    refine ⟨⟨⟨⟨⟨some', bounds.1⟩, ?_⟩, bounds.2.1⟩, ?_⟩, ?_⟩
    · by_cases z : g.out.pay = 0
      · exact .inr (q.acceptZero.mpr (bounds.2.2.1 z))
      · exact .inl fun h => z ((LpModel.zero_iff _).mpr h)
    · by_cases z : g.out.burned < askedFor s arr
      · exact .inr (q.takeFree.mpr (bounds.2.2.2 z))
      · exact .inl (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp z))
    · by_cases z : worthOf g.values (role s arr) drop = 0
      · exact .inr ((by simp [w.decided.worthy z]))
      · exact .inl fun h => z ((LpModel.zero_iff _).mpr h)
  have tot := redeemed_supply x n
  have xc := x.capital; have xp := x.pending; have xo := x.owes; have xs := x.owesShares
  have split := n.split
  refine ⟨go, burned, pay, ?_⟩
  unfold LpModel.executeRedemption
  rw [ite_eq_right (by rw [go]; decide)]
  simp only [LpModel.finish, q.deposit, pay, burned]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ys]; omega
  · rw [f.free]; omega
  · simp only [Bool.false_eq_true, ite_false]
    rw [waits, q.amount]; omega
  · rw [owes, xo]
    rcases w.whole with z | z
    · simp [z]
    · by_cases z' : g.out.owed = 0
      · simp [z']
      · rw [z] at z'; simp [z', z]
  · rw [owes', xs, q.amount]
    by_cases z : g.out.left = 0
    · simp [z]
    · have back : backOf s arr g = 0 := by unfold backOf; rw [w.wholeLeft.resolve_left z, UInt64.sub_self]
      rw [back] at split
      have b0 : (0 : UInt64).toNat = 0 := rfl
      simp only [z, decide_false, Bool.false_eq_true, ite_false]
      omega

/-- **An accepted redemption against the model**, for the values that the run itself read: `redemption_model` holds for a plan
    of the run. -/
theorem Accepted.model (h : Accepted room s t arr way clock) (b : Takes s arr clock false)
    (some' : askedFor s arr ≤ supplyOf s (role s arr)) : ∃ g v z reserve, Follows s t arr way clock g v z ∧ Numbers s arr g reserve (z.readU64 (v + PoolVal.drop)) ∧
      ∀ {y : LpModel.State} {r : LpModel.Request}, (equityOf g.values (role s arr)).toNat + (z.readU64 (v +
        PoolVal.profit)).toNat < 2 ^ 64 →
      Figures y g.values (role s arr) (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)) → Asked r s arr →
      y.pendingRedeem = (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat →
      y.owedQuote = (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat →
      y.owedShares = (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat → Agrees s t arr g y r := by
  obtain ⟨g, v, z, reserve, f, -, w, x⟩ := h.redeemed b
  have n := worth_numbers w fun _ => some'
  exact ⟨g, v, z, reserve, f, n, fun sum fig q p o o' => redemption_model x w n sum fig q p o o'⟩

end PerpUpG0004.LpRedeemValue
