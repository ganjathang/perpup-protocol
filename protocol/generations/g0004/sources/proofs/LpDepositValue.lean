/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `ExecuteLpRequest` for a request to deposit, from the start of the instruction: what it orders, for how much and for whom, and
  what it leaves (`deposit_orders`). An accepted run ends in one of these ways. Without shares, because the request is not priced,
  its amount buys none or leaving at once would cost more than the user signed, the whole amount goes back or stays owed. Otherwise the cost goes into the pool's capital, the shares
  are minted into the user's share account, or into the share escrow and stay owed, and the rest of the amount goes back or stays
  owed. What stays owed, one of the two amounts or both, is a receipt for the user of the request.

  Shares and cost are the program's formulas for the values that this run reads behind the refresh and the fee settlement;
  `deposited_fair` says what they are worth. The statements are about the orders of the Wrapper and what it checks itself. The
  balances of the user and of the two escrows at the end are a separate part, `Delivered.balances`, under the premise `Exact` of
  LpTokens.lean about accepted orders to the Token program.
-/
import PerpUpG0004.LpDeposited
import PerpUpG0004.LpDepositSteps

set_option autoImplicit false

namespace PerpUpG0004.LpDepositValue

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRequestSteps PerpUpG0004.LpPassing PerpUpG0004.LpTerminal
open PerpUpG0004.LpAccounts (role held name_at byte_at usable_moved nameOf)
open PerpUpG0004.LpFigures (supplyOf marginOf Calm Pending)
open PerpUpG0004.LpRequested (Apart entry_near block_back)
open PerpUpG0004.LpCancelled (Words)
open PerpUpG0004.LpExecuted (valued priced_split)
open PerpUpG0004.LpExecuteSteps (ByUser bind_load64)
open PerpUpG0004.LpPayees (paying Owes pass_acc)
open PerpUpG0004.LpTokens (Exact Placement Alone mint_moves)
open PerpUpG0004.LpDepositSteps
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths)
open PerpUpG0004.CallRules (KeyApart)

/-! ### What a run decides -/

/-- The request's amount and its user, as the request records them. -/
def amountOf (s : SvmState) (arr : UInt64) : UInt64 := s.readU64 (role s arr 13 + 88 + Req.amount)
def userOf (s : SvmState) (arr : UInt64) : Pubkey := readPubkey s (role s arr 13 + 88 + Req.user)

/-- How a deposit of `amount` ends: the shares that are minted, what they cost, and what stays owed. Without shares there is no
    cost. Of the quote amount that is not spent, everything stays owed or nothing, and so with the shares. -/
structure Outcome (amount : UInt64) where
  minted : UInt64
  cost : UInt64
  owedQuote : UInt64
  owedShares : UInt64
  free : minted = 0 → cost = 0
  quote : owedQuote = 0 ∨ owedQuote = amount - cost
  shares : owedShares = 0 ∨ owedShares = minted

/-- The quote amount that is paid back. -/
def Outcome.back {amount : UInt64} (o : Outcome amount) : UInt64 := amount - o.cost - o.owedQuote

/-- The position of the account that the shares are minted into: the user's share account, or the share escrow. -/
def Outcome.into {amount : UInt64} (o : Outcome amount) : UInt64 := if o.owedShares = 0 then 16 else 18

/-- The mint of the shares. If they go to account 16, this is at the entry a token account of the share mint, it is not frozen,
    and `person` is its authority. -/
def MintsFor (s : SvmState) (arr : UInt64) (person : Pubkey) {amount : UInt64} (o : Outcome amount) : Calls := fun m j =>
  Placed (mints (acct s (arr + 8)) (role s arr o.into) o.minted) m j ∧
    (o.owedShares = 0 → Usable s (role s arr 16) (nameOf s arr 2) person)

/-- The orders behind the decision: the cost goes out of the deposit escrow into the pool's capital and the shares are minted,
    if there are any, and then the rest of the amount goes out of the deposit escrow to account 16. Zero is no order. -/
def delivery (s : SvmState) (arr : UInt64) (person : Pubkey) {amount : UInt64} (o : Outcome amount) : List Calls :=
  (if o.minted = 0 then [] else [Placed (deposits (acct s (arr + 8)) (role s arr 17) o.cost), MintsFor s arr person o]) ++
    paying s person ⟨role s arr 11, role s arr 17, role s arr 10, role s arr 15, role s arr 1, o.back⟩

/-- The balances at the end, if an accepted order moves exactly what it names. -/
structure Balances (s t : SvmState) (arr : UInt64) {amount : UInt64} (o : Outcome amount) : Prop where
  supply : (supplyOf t (role s arr)).toNat = (supplyOf s (role s arr)).toNat + o.minted.toNat
  quote : (held t (role s arr 15)).toNat = (held s (role s arr 15)).toNat + o.back.toNat
  shares : (held t (role s arr 16)).toNat = (held s (role s arr 16)).toNat + (o.minted - o.owedShares).toNat
  escrowed : (held t (role s arr 18)).toNat = (held s (role s arr 18)).toNat + o.owedShares.toNat
  /-- The deposit escrow falls by the amount less what stays owed, as a 64-bit word. -/
  escrow : held t (role s arr 17) = held s (role s arr 17) - (amount - o.owedQuote)

/-- What an accepted run leaves, from the entry `s` to the exit `t`. `capital` is the pool's capital before the cost is added. -/
structure Delivered (s t : SvmState) (arr capital : UInt64) (o : Outcome (amountOf s arr)) : Prop where
  /-- The program compares supply and capital again behind the orders, as 64-bit words. -/
  supply : supplyOf t (role s arr) = supplyOf s (role s arr) + o.minted
  capital_ : capitalOf t (role s arr 4) = capital + o.cost
  counted : Counted s t (role s arr 1) (amountOf s arr) o.owedQuote o.owedShares
  closed : o.owedQuote = 0 ∧ o.owedShares = 0 → ClosedRequest t (role s arr 13)
  receipt : ¬ (o.owedQuote = 0 ∧ o.owedShares = 0) → Owes t (role s arr 13) (userOf s arr) o.owedQuote o.owedShares
  balances : Exact s.cpiHandler → Balances s t arr o

/-! ### Behind the decision -/

theorem mints_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 12 → P i = Q i) (tokens amount : UInt64) :
    mints P tokens amount = mints Q tokens amount := by
  simp only [mints]
  rw [h Blk.token (by decide), h Blk.shareMint (by decide), h Blk.pool (by decide)]

theorem pass_load {α γ : Type} [Nonempty γ] {F : γ → List Calls} {R : γ → SvmState → Prop} {p o : UInt64}
    {f : UInt64 → SolanaM α} {s : SvmState} (h : ∃ g, Runs (F g) (R g) (f (s.readU64 (p + o))) s) :
    ∃ g, Runs (F g) (R g) (loadU64 p o >>= f) s := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, next_load64 h⟩

theorem pass_balance {α γ : Type} [Nonempty γ] {F : γ → List Calls} {R : γ → SvmState → Prop} {a : UInt64}
    {f : UInt64 → SolanaM α} {s : SvmState} (h : ∃ g, Runs (F g) (R g) (f (held s a)) s) :
    ∃ g, Runs (F g) (R g) (balance a >>= f) s := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, next_balance h⟩

theorem pass_data {α γ : Type} [Nonempty γ] {F : γ → List Calls} {R : γ → SvmState → Prop} {arr j : UInt64}
    {f : UInt64 → SolanaM α} {s : SvmState} (h : ∃ g, Runs (F g) (R g) (f (s.readU64 (arr + 8 * j) + 88)) s) :
    ∃ g, Runs (F g) (R g) (dataAt arr j >>= f) s := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, .next fun x t e => by obtain ⟨rfl, rfl⟩ := LpRuns.dataAt_ok e; exact h⟩

/-- What the checks of the instruction and the premises give. -/
structure Known (s : SvmState) (arr : UInt64) : Prop where
  apart : Apart s arr
  two : role s arr 13 ≠ role s arr 1
  token : nameOf s arr 11 = tokenProgram
  owner : nameOf s arr 14 = userOf s arr
  kind : s.readU8 (role s arr 13 + 88 + Req.kind) = 0
  pending : s.readU8 (role s arr 13 + 88 + Req.state) = 0

/-- The state in which the decision is made: the stretch from the entry has written market, portfolio, fee escrow and vault, and
    three words of the pool that are not `Calm`. -/
structure Begun (room : UInt64 → Nat) (s : SvmState) (arr way : UInt64) (z : SvmState) : Prop where
  stage : Stage room s arr way z
  same : ∀ j : UInt64, j.toNat < 19 → (∀ i ∈ [(1 : UInt64), 3, 4, 7, 9], nameOf s arr j ≠ nameOf s arr i) → Same (role s arr j) s z
  words : ∀ q : UInt64, Calm q → z.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)

section
variable {room : UInt64 → Nat} {s z y t : SvmState} {arr way v : UInt64}

theorem Known.ne (k : Known s arr) (i j : UInt64) (h : (decide (i.toNat < 19) && decide (j.toNat < 19) && decide (i ≠ j) &&
    !decide (i = 0 ∧ j = 14 ∨ i = 14 ∧ j = 0)) = true) :
    nameOf s arr i ≠ nameOf s arr j := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact apart_at k.apart h.1.1.1 h.1.1.2 h.1.2 h.2

/-- An account of the instruction whose key is none of those at `js`. -/
theorem Known.off (k : Known s arr) (i : UInt64) {js : List UInt64} (h : js.all (fun j => decide (i.toNat < 19) &&
    decide (j.toNat < 19) && decide (i ≠ j) &&
    !decide (i = 0 ∧ j = 14 ∨ i = 14 ∧ j = 0)) = true) :
    ∀ j ∈ js, nameOf s arr i ≠ nameOf s arr j := fun j m => k.ne i j (List.all_eq_true.mp h j m)

theorem word_left (h n c q : UInt64) : h - c - (n - c - q) = h - (n - q) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_sub]
  generalize h.toBitVec = h; generalize n.toBitVec = n; generalize c.toBitVec = c; generalize q.toBitVec = q
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-c), ← BitVec.add_assoc (-c), BitVec.add_comm (-c) (-n), BitVec.add_assoc (-n),
    BitVec.add_left_neg, BitVec.add_zero]

/-- Everything behind the first write: the counters are written at `u`, the pool and the request stay until `y`, and the payment
    and the closing lead from `y` to `t`. -/
theorem delivered_of {u : SvmState} {capital : UInt64} {o : Outcome (amountOf s arr)} (k : Known s arr)
    (b : Begun room s arr way z)
    (c : Counted z u (role s arr 1) (z.readU64 (role s arr 13 + 88 + Req.amount)) o.owedQuote o.owedShares)
    (n1 : o.owedQuote = 0 ∧ o.owedShares = 0 →
      u.readU8 (role s arr 13 + 88 + Req.state) = z.readU8 (role s arr 13 + 88 + Req.state))
    (n2 : ¬ (o.owedQuote = 0 ∧ o.owedShares = 0) → Owes u (role s arr 13) (readPubkey z (role s arr 13 + 88 + Req.user))
      o.owedQuote o.owedShares) (p1 : Same (role s arr 1) u y) (p14 : Same (role s arr 13) u y)
    (sup : supplyOf y (role s arr) = supplyOf s (role s arr) + o.minted) (cap : capitalOf y (role s arr 4) = capital + o.cost)
    (left : held y (role s arr 17) = held s (role s arr 17) - o.cost) (same16 : held y (role s arr 15) = held s (role s arr 15))
    (bal : Exact s.cpiHandler → (supplyOf y (role s arr)).toNat = (supplyOf s (role s arr)).toNat + o.minted.toNat ∧
      (held y (role s arr 16)).toNat = (held s (role s arr 16)).toNat + (o.minted - o.owedShares).toNat ∧
      (held y (role s arr 18)).toNat = (held s (role s arr 18)).toNat + o.owedShares.toNat)
    (f : Finished s y t arr o.back) : Delivered s t arr capital o := by
  have a (j : UInt64) (l : j.toNat < 19) : Account (role s arr j) := b.stage.acc l
  have r14 : Same (role s arr 13) s z := b.same 13 (by decide) (k.off 13 (by decide))
  have amount : z.readU64 (role s arr 13 + 88 + Req.amount) = amountOf s arr := r14.word (a 13 (by decide)) (by decide)
  have user : readPubkey z (role s arr 13 + 88 + Req.user) = userOf s arr := name_at r14 (a 13 (by decide)) (by decide)
  have state : z.readU8 (role s arr 13 + 88 + Req.state) = 0 := (byte_at r14 (a 13 (by decide)) (by decide)).trans k.pending
  have state' : y.readU8 (role s arr 13 + 88 + Req.state) = u.readU8 (role s arr 13 + 88 + Req.state) :=
    byte_at p14 (a 13 (by decide)) (by decide)
  have t1 : Same (role s arr 1) u t := p1.trans (f.same 1 (by decide) (k.off 1 (by decide)))
  have word (j o : UInt64) (l : j.toNat < 19) (n : ∀ i ∈ [(13 : UInt64), 15, 17], nameOf s arr j ≠ nameOf s arr i)
      (m : o.toNat ≤ 4096) : t.readU64 (role s arr j + 88 + o) = y.readU64 (role s arr j + 88 + o) := (f.same j l n).word (a j l) m
  have s2 : supplyOf t (role s arr) = supplyOf y (role s arr) := word 2 _ (by decide) (k.off 2 (by decide)) (by decide)
  have h17 : held t (role s arr 16) = held y (role s arr 16) := word 16 _ (by decide) (k.off 16 (by decide)) (by decide)
  have h19 : held t (role s arr 18) = held y (role s arr 18) := word 18 _ (by decide) (k.off 18 (by decide)) (by decide)
  refine ⟨s2.trans sup, (word 4 _ (by decide) (k.off 4 (by decide)) (by decide)).trans cap, ?_, fun q => ?_, fun q => ?_,
    fun e => ?_⟩
  · obtain ⟨c1, c2, c3⟩ := c
    rw [amount, b.words _ (by unfold Calm; decide)] at c1
    rw [b.words _ (by unfold Calm; decide)] at c2 c3
    refine ⟨?_, ?_, ?_⟩
    · rw [t1.word (a 1 (by decide)) (by decide)]; exact c1
    · rw [t1.word (a 1 (by decide)) (by decide)]; exact c2
    · rw [t1.word (a 1 (by decide)) (by decide)]; exact c3
  · exact f.closed (state'.trans ((n1 q).trans state))
  · have w := n2 q
    rw [user] at w
    have m := p14.trans (f.stays (by rw [state', w.collectible]; decide))
    exact ⟨(byte_at m (a 13 (by decide)) (by decide)).trans w.collectible, (name_at m (a 13 (by decide)) (by decide)).trans w.user,
      (m.word (a 13 (by decide)) (by decide)).trans w.quote_, (m.word (a 13 (by decide)) (by decide)).trans w.shares_⟩
  · obtain ⟨b1, b2, b3⟩ := bal e
    obtain ⟨m1, m2⟩ := f.moved e
    refine ⟨by rw [s2]; exact b1, by rw [m2, same16], by rw [h17]; exact b2, by rw [h19]; exact b3, ?_⟩
    have m1' : held t (role s arr 17) = held y (role s arr 17) - o.back := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega)
    rw [m1', left]
    unfold Outcome.back
    exact word_left _ _ _ _

theorem no_shares {amount owed : UInt64} (h : owed = 0 ∨ owed = amount) : ∃ o : Outcome amount, o.minted = 0 ∧ o.cost = 0 ∧
    o.owedQuote = owed ∧ o.owedShares = 0 :=
  ⟨⟨0, 0, owed, 0, fun _ => rfl, by rwa [UInt64.sub_zero], .inl rfl⟩, rfl, rfl, rfl, rfl⟩

instance (amount : UInt64) : Nonempty (Outcome amount) := ⟨⟨0, 0, 0, 0, fun _ => rfl, .inl rfl, .inl rfl⟩⟩
instance (amount : UInt64) : Nonempty { o : Outcome amount // o.minted = 0 } :=
  ⟨⟨⟨0, 0, 0, 0, fun _ => rfl, .inl rfl, .inl rfl⟩, rfl⟩⟩

/-- **The return of a deposit**: the whole amount goes back, or it stays owed. -/
theorem refund_runs (k : Known s arr) (b : Begun room s arr way z) (stack : 528 ≤ z.stackSp.toNat) :
    ∃ o : { o : Outcome (amountOf s arr) // o.minted = 0 }, Runs (delivery s arr (userOf s arr) o.1)
      (Delivered s · arr (capitalOf z (role s arr 4)) o.1) (returnAsset arr way (role s arr 13 + 88)) z := by
  have h := b.stage
  have a (j : UInt64) (l : j.toNat < 19) : Account (role s arr j) := h.acc l
  have r14 : Same (role s arr 13) s z := b.same 13 (by decide) (k.off 13 (by decide))
  have r16 : Same (role s arr 15) s z := b.same 15 (by decide) (k.off 15 (by decide))
  have kind : z.readU8 (role s arr 13 + 88 + Req.kind) = 0 := (byte_at r14 (a 13 (by decide)) (by decide)).trans k.kind
  have amount : z.readU64 (role s arr 13 + 88 + Req.amount) = amountOf s arr := r14.word (a 13 (by decide)) (by decide)
  unfold returnAsset
  refine Runs.pass fun _ _ l1 => ?_
  obtain ⟨e1, e2⟩ := load8_ok.mp l1
  rw [e1, e2, kind, ite_eq_left (by decide)]
  refine pass_acc <| pass_acc <| pass_acc ?_
  rw [h.slots 17 (by decide), h.slots 15 (by decide), h.slots 10 (by decide)]
  unfold giveAssetBack
  refine pass_load ?_
  rw [h.words.request_, data_at]
  refine pass_load ?_
  rw [amount]
  refine Runs.pass fun owed _ ow => ?_
  obtain ⟨e3, whole, good⟩ := owed_ok ow
  rw [h.words.owner_, h.names 14 (by decide), h.names 10 (by decide), k.owner] at good
  obtain ⟨o, m0, c0, q0, s0⟩ := no_shares whole
  refine ⟨⟨o, m0⟩, ?_⟩
  dsimp only
  have back : o.back = amountOf s arr - owed := by unfold Outcome.back; rw [c0, q0, UInt64.sub_zero]
  unfold delivery
  rw [ite_eq_left m0, List.nil_append, e3]
  refine next_load8 ?_
  rw [kind, ite_eq_left (by decide)]
  refine .next fun _ u rec' => ?_
  obtain ⟨st, c, n1, n2⟩ := recorded h rec' k.two kind
  have q := st.ran.room
  rw [← back]
  refine Runs.imp (finish_runs st.stage k.apart k.token (by omega) fun n => usable_moved (good fun q => n (by
    rw [back, q, UInt64.sub_self])) (fun x m => (r16 x m).symm) (a 15 (by decide))) fun t f => ?_
  have still (j o : UInt64) (l : j.toNat < 19) (n : ∀ i ∈ [(1 : UInt64), 13], nameOf s arr j ≠ nameOf s arr i)
      (n' : ∀ i ∈ [(1 : UInt64), 3, 4, 7, 9], nameOf s arr j ≠ nameOf s arr i) (m : o.toNat ≤ 4096) :
      u.readU64 (role s arr j + 88 + o) = s.readU64 (role s arr j + 88 + o) :=
    (st.word l n m).trans ((b.same j l n').word (a j l) m)
  have sup : supplyOf u (role s arr) = supplyOf s (role s arr) := still 2 _ (by decide) (k.off 2 (by decide)) (k.off 2 (by decide))
    (by decide)
  have h16 : held u (role s arr 15) = held s (role s arr 15) := still 15 _ (by decide) (k.off 15 (by decide)) (k.off 15 (by decide))
    (by decide)
  have h17 : held u (role s arr 16) = held s (role s arr 16) := still 16 _ (by decide) (k.off 16 (by decide)) (k.off 16 (by decide))
    (by decide)
  have h18 : held u (role s arr 17) = held s (role s arr 17) := still 17 _ (by decide) (k.off 17 (by decide)) (k.off 17 (by decide))
    (by decide)
  have h19 : held u (role s arr 18) = held s (role s arr 18) := still 18 _ (by decide) (k.off 18 (by decide)) (k.off 18 (by decide))
    (by decide)
  refine delivered_of k b (u := u) (y := u) (by rw [q0, s0]; exact c) (by rw [q0, s0]; exact n1) (by rw [q0, s0]; exact n2)
    (Same.refl _ _) (Same.refl _ _) (by rw [sup, m0, UInt64.add_zero]) ?_ (by rw [h18, c0, UInt64.sub_zero]) h16 (fun _ => ?_) f
  · rw [c0, UInt64.add_zero]; exact st.word (o := Pfl.capital) (by decide) (k.off 4 (by decide)) (by decide)
  · rw [sup, h17, h19, m0, s0]; exact ⟨rfl, rfl, rfl⟩

/-- What the program computes from the values at `v` in the state `z`. `n` shares are what the amount buys. They are minted at
    their cost if leaving at once would lose no more than the user signed. Otherwise the amount goes back, and only to the user of
    the request who is the caller, account 0; anybody else is refused (`unfilled_refused`). -/
def Bought (s : SvmState) (arr v : UInt64) (z : SvmState) {amount : UInt64} (o : Outcome amount) : Prop :=
  let T := z.readU64 (v + PoolVal.total); let E := z.readU64 (v + PoolVal.equity)
  let R := z.readU64 (v + PoolVal.profit); let B := z.readU64 (v + PoolVal.buffer)
  let U := z.readU64 (v + PoolVal.rise); let L := z.readU64 (v + PoolVal.drop)
  let n := joinShares amount (s.readU64 (role s arr 13 + 88 + Req.minOut)) T E R B U
  let most := s.readU64 (role s arr 13 + 88 + Req.maxForfeit)
  (o.minted ≠ 0 → o.minted = n ∧ o.cost = depositCost n (E + R + (B + U)) T ∧ exitLoss n o.cost T E L ≤ most) ∧
    (o.minted = 0 → (n = 0 ∨ most < exitLoss n (depositCost n (E + R + (B + U)) T) T E L) ∧ ByUser s arr)

/-- The return of a deposit behind the look at the caller. -/
theorem holder_runs (k : Known s arr) (b : Begun room s arr way z) (stack : 528 ≤ z.stackSp.toNat) :
    ∃ o : { o : Outcome (amountOf s arr) // o.minted = 0 }, Runs (delivery s arr (userOf s arr) o.1)
      (fun t => ByUser s arr ∧ Delivered s t arr (capitalOf z (role s arr 4)) o.1)
      (returnToHolder arr way (role s arr 13 + 88)) z := by
  have h := b.stage
  have r14 : Same (role s arr 13) s z := b.same 13 (by decide) (k.off 13 (by decide))
  unfold returnToHolder
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => ?_
  steps [keyAt, acc_ok] at l1
  obtain ⟨rfl, q⟩ := l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := (pubkeyEq_ok_iff ..).mp l2
  obtain rfl := q.symm
  obtain ⟨ok, q⟩ := require_ok.mp l3
  obtain rfl := q.symm
  have ok := of_decide_eq_true ok
  rw [h.slots 0 (by decide)] at ok
  change readPubkey z (role s arr 0 + 8) = _ at ok
  rw [h.names 0 (by decide), name_at r14 (h.acc (j := 13) (by decide)) (by decide)] at ok
  obtain ⟨o, run⟩ := refund_runs k b stack
  exact ⟨o, Runs.imp run fun t d => ⟨ok, d⟩⟩

theorem sub_back {a b c : UInt64} (h : (a - b == c) = true) : a = b + c := by
  rw [← eq_of_beq h, UInt64.add_comm, UInt64.sub_add_cancel]

/-- **The deposit** behind the reading of the values, which stand at `v`. -/
theorem deposit_runs (k : Known s arr) (b : Begun room s arr way z) (stack : 1720 ≤ z.stackSp.toNat)
    (at_ : z.stackSp.toNat ≤ v.toNat ∧ v.toNat + 72 ≤ ACC_MEM_LO.toNat)
    (ord : z.readU64 (v + PoolVal.total) = supplyOf s (role s arr))
    (free : z.readU64 (v + PoolVal.capital) = capitalOf z (role s arr 4)) :
    ∃ o : Outcome (amountOf s arr), Runs (delivery s arr (userOf s arr) o)
      (fun t => Bought s arr v z o ∧ Delivered s t arr (capitalOf z (role s arr 4)) o)
      (executeDeposit arr way (role s arr 13 + 88) v) z := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h := b.stage
  have w1 := h.words.low; have w2 := h.words.high
  have a (j : UInt64) (l : j.toNat < 19) : Account (role s arr j) := h.acc l
  have r14 : Same (role s arr 13) s z := b.same 13 (by decide) (k.off 13 (by decide))
  have amount : z.readU64 (role s arr 13 + 88 + Req.amount) = amountOf s arr := r14.word (a 13 (by decide)) (by decide)
  have least : z.readU64 (role s arr 13 + 88 + Req.minOut) = s.readU64 (role s arr 13 + 88 + Req.minOut) :=
    r14.word (a 13 (by decide)) (by decide)
  have most : z.readU64 (role s arr 13 + 88 + Req.maxForfeit) = s.readU64 (role s arr 13 + 88 + Req.maxForfeit) :=
    r14.word (a 13 (by decide)) (by decide)
  have kind : z.readU8 (role s arr 13 + 88 + Req.kind) = 0 := (byte_at r14 (a 13 (by decide)) (by decide)).trans k.kind
  unfold executeDeposit
  refine pass_load <| pass_load <| pass_load <| pass_load <| pass_load <| pass_load <| pass_load ?_
  rw [amount, least]
  dsimp only
  unfold Bought
  dsimp only
  generalize z.readU64 (v + PoolVal.total) = T
  generalize z.readU64 (v + PoolVal.equity) = E
  generalize z.readU64 (v + PoolVal.profit) = R
  generalize z.readU64 (v + PoolVal.buffer) = B
  generalize z.readU64 (v + PoolVal.rise) = U
  generalize em : joinShares (amountOf s arr) (s.readU64 (role s arr 13 + 88 + Req.minOut)) T E R B U = minted
  split
  · rename_i none_
    obtain ⟨⟨o, m0⟩, run⟩ := holder_runs k b (by omega)
    exact ⟨o, Runs.imp run fun t d => ⟨⟨fun n => absurd m0 n, fun _ => ⟨.inl (eq_of_beq none_), d.1⟩⟩, d.2⟩⟩
  rename_i some'
  have some_ : minted ≠ 0 := by simpa using some'
  generalize ec : depositCost minted (E + R + (B + U)) T = cost
  refine pass_load <| pass_load ?_
  rw [most]
  split
  · rename_i over
    obtain ⟨⟨o, m0⟩, run⟩ := holder_runs k b (by omega)
    exact ⟨o, Runs.imp run fun t d => ⟨⟨fun n => absurd m0 n, fun _ => ⟨.inr over, d.1⟩⟩, d.2⟩⟩
  rename_i under
  have under := UInt64.not_lt.mp under
  unfold takeDeposit
  refine pass_data <| pass_load ?_
  rw [h.slots 13 (by decide), amount]
  refine pass_acc <| pass_acc <| pass_acc <| pass_acc <| pass_balance <| pass_acc <| pass_acc ?_
  rw [h.slots 17 (by decide), h.slots 16 (by decide), h.slots 18 (by decide), h.slots 2 (by decide), h.slots 15 (by decide),
    h.slots 10 (by decide)]
  refine Runs.pass fun owedRest _ o1 => ?_
  obtain ⟨q1, whole1, good1⟩ := owed_ok o1
  rw [q1]
  refine Runs.pass fun owedShares _ o2 => ?_
  obtain ⟨q2, whole2, good2⟩ := owed_ok o2
  rw [q2]
  rw [h.words.owner_, h.names 14 (by decide), h.names 10 (by decide), k.owner] at good1
  rw [h.words.owner_, h.names 14 (by decide), h.names 2 (by decide), k.owner] at good2
  let o : Outcome (amountOf s arr) := ⟨minted, cost, owedRest, owedShares, fun q => absurd q some_, whole1, whole2⟩
  refine ⟨o, ?_⟩
  unfold delivery
  rw [ite_eq_right (show o.minted ≠ 0 from some_)]
  refine .next fun _ u rec' => ?_
  obtain ⟨st1, c, n1, n2⟩ := recorded h rec' k.two kind
  have g1 := st1.stage
  have sp1 := st1.ran.room
  have blockSame {y : SvmState} (g : Stage room s arr way y) (j : UInt64) (l : j.toNat < 12) :
      acct y (arr + 8) j = acct s (arr + 8) j := (g.seat j l).trans (acct_role s arr j).symm
  have named (j : UInt64) (l : j.toNat < 12) : acct s (arr + 8) j = role s arr (j + 1) := acct_role s arr j
  -- the cost
  have dep := LpFeeCalls.deposit_runs (amount := cost) g1.block (a 17 (by decide)) (by omega) fun _ _ _ p => p
  rw [deposits_same (blockSame g1)] at dep
  refine .part (k := [_]) dep.1 fun _ y mv => ?_
  have sent1 := dep.2 _ _ mv
  have st2 := g1.sent (js := [4, 9, 17]) sent1 (small rfl) (by
    simp only [deposits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨8, by decide, named 7 (by decide), fun n => absurd rfl n⟩, ⟨4, by decide, named 3 (by decide), fun _ => by simp⟩,
      ⟨1, by decide, named 0 (by decide), fun n => absurd rfl n⟩, ⟨17, by decide, rfl, fun _ => by simp⟩,
      ⟨10, by decide, named 9 (by decide), fun n => absurd rfl n⟩, ⟨9, by decide, named 8 (by decide), fun _ => by simp⟩,
      ⟨11, by decide, named 10 (by decide), fun n => absurd rfl n⟩⟩)
  have g2 := st2.stage
  have sp2 := st2.ran.room
  have low2 := (st1.ran.trans st2.ran)
  have vat (o : UInt64) (l : o.toNat ≤ 48) : y.readU64 (v + o) = z.readU64 (v + o) := by
    have : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
    exact low2.r64 (by omega) (by omega)
  refine next_balance <| next_require fun paid => next_acc ?_
  rw [g2.slots 4 (by decide)]
  refine next_load64 <| next_load64 <| next_require fun got => ?_
  rw [vat _ (by decide), free] at got
  -- the mint
  have li : o.into.toNat < 19 := by unfold Outcome.into; split <;> decide
  have target : (if (owedShares == 0) = true then role s arr 16 else role s arr 18) = role s arr o.into := by
    unfold Outcome.into
    by_cases n : owedShares = 0
    · rw [ite_eq_left (by simpa using n), ite_eq_left n]
    · rw [ite_eq_right (by simpa using n), ite_eq_right n]
  rw [target]
  have mint := change_called (op := 7) (amount := minted) g2.block (a _ li) (by
    rw [g2.seat _ (by decide)]; exact a 2 (by decide)) (by omega)
  change Runs [Placed (mints (acct y (arr + 8)) (role s arr o.into) minted)] (fun t =>
    Sent 416 (mints (acct y (arr + 8)) (role s arr o.into) minted) y t ∧
      Called (mints (acct y (arr + 8)) (role s arr o.into) minted) 416 y t) _ y at mint
  rw [mints_same (blockSame g2)] at mint
  have r17 : Same (role s arr 16) s z := b.same 16 (by decide) (k.off 16 (by decide))
  have r16 : Same (role s arr 15) s z := b.same 15 (by decide) (k.off 15 (by decide))
  have mine : o.owedShares = 0 → Usable s (role s arr 16) (nameOf s arr 2) (userOf s arr) := fun q =>
    usable_moved (good2 fun e => some_ (e ▸ q)) (fun x m => (r17 x m).symm) (a 16 (by decide))
  refine .part (k := [_]) (CallRules.Makes.rebase (l := [()]) (g := fun _ => MintsFor s arr (userOf s arr) o)
    (fun _ _ _ p => ⟨p, mine⟩) mint.1) fun _ x mt => ?_
  obtain ⟨sent2, called⟩ := mint.2 _ _ mt
  have st3 := g2.sent (js := [2, o.into]) sent2 (fun j m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · decide
      · exact li) (by
    simp only [mints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨2, by decide, named 1 (by decide), fun _ => by simp⟩, ⟨_, li, rfl, fun _ => by simp⟩,
      ⟨1, by decide, named 0 (by decide), fun n => absurd rfl n⟩⟩)
  have g3 := st3.stage
  have sp3 := st3.ran.room
  have low3 := low2.trans st3.ran
  have vat3 (o : UInt64) (l : o.toNat ≤ 48) : x.readU64 (v + o) = z.readU64 (v + o) := by
    have : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
    exact low3.r64 (by omega) (by omega)
  refine next_load64 <| next_load64 <| next_require fun more => next_acc <| next_acc ?_
  rw [vat3 _ (by decide), ord] at more
  rw [g3.slots 15 (by decide), g3.slots 10 (by decide)]
  have into (i : UInt64) (n : (i = 1 ∨ i = 4 ∨ i = 13 ∨ i = 15 ∨ i = 17)) : ∀ j ∈ [2, o.into], nameOf s arr i ≠ nameOf s arr j := by
    unfold Outcome.into
    split <;> rcases n with rfl | rfl | rfl | rfl | rfl <;> exact k.off _ (by decide)
  have rest : o.back = amountOf s arr - cost - owedRest := rfl
  rw [← rest]
  refine Runs.imp (finish_runs g3 k.apart k.token (by omega) fun n => usable_moved (good1 fun q => n (by
    rw [rest, q, UInt64.sub_self])) (fun x m => (r16 x m).symm) (a 15 (by decide))) fun t f => ⟨⟨fun _ => ⟨rfl, rfl, under⟩, fun q => absurd q some_⟩, ?_⟩
  have still (j o : UInt64) (l : j.toNat < 19) (n : ∀ i ∈ [(1 : UInt64), 13], nameOf s arr j ≠ nameOf s arr i)
      (n' : ∀ i ∈ [(1 : UInt64), 3, 4, 7, 9], nameOf s arr j ≠ nameOf s arr i) (m : o.toNat ≤ 4096) :
      u.readU64 (role s arr j + 88 + o) = s.readU64 (role s arr j + 88 + o) :=
    (st1.word l n m).trans ((b.same j l n').word (a j l) m)
  have x16 : held x (role s arr 15) = held s (role s arr 15) := (st3.word (by decide) (into 15 (by simp)) (by decide)).trans
    ((st2.word (by decide) (k.off 15 (by decide)) (by decide)).trans (still 15 _ (by decide) (k.off 15 (by decide))
      (k.off 15 (by decide)) (by decide)))
  have z18 : held z (role s arr 17) = held s (role s arr 17) :=
    (b.same 17 (by decide) (k.off 17 (by decide))).word (a 17 (by decide)) (by decide)
  refine delivered_of k b (u := u) (y := x) c n1 n2 ?_ ?_ (sub_back more) ?_ ?_ x16 (fun e => ?_) f
  · exact (st2.same 1 (by decide) (k.off 1 (by decide))).trans (st3.same 1 (by decide) (into 1 (by simp)))
  · exact (st2.same 13 (by decide) (k.off 13 (by decide))).trans (st3.same 13 (by decide) (into 13 (by simp)))
  · exact (st3.word (o := Pfl.capital) (by decide) (into 4 (by simp)) (by decide)).trans (sub_back got)
  · refine (st3.word (o := tokenAmount) (by decide) (into 17 (by simp)) (by decide)).trans ?_
    have p := sub_back paid
    rw [z18] at p
    change held y (role s arr 17) = _
    rw [p, UInt64.add_sub_cancel]
    rfl
  · have n17 (j : UInt64) (m : j = 16 ∨ j = 18 ∨ j = 2) : y.readU64 (role s arr j + 88 + tokenAmount) =
        s.readU64 (role s arr j + 88 + tokenAmount) ∧ y.readU64 (role s arr j + 88 + mintSupply) =
        s.readU64 (role s arr j + 88 + mintSupply) := by
      rcases m with rfl | rfl | rfl <;>
        exact ⟨(st2.word (by decide) (k.off _ (by decide)) (by decide)).trans (still _ _ (by decide) (k.off _ (by decide))
          (k.off _ (by decide)) (by decide)), (st2.word (by decide) (k.off _ (by decide)) (by decide)).trans
          (still _ _ (by decide) (k.off _ (by decide)) (k.off _ (by decide)) (by decide))⟩
    have w := g2.words.low; have w' := g2.words.high
    have m := mint_moves (s := y) (by rw [setting_handler g2.setting]; exact e) called sent2.setting (by
      rw [named _ (by decide)]; exact (near (a 11 (by decide)) (by omega)).1) (by omega) (by
      rw [named _ (by decide)]; exact (g2.names 11 (by decide)).trans k.token) ⟨by
        rw [named _ (by decide), named _ (by decide)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨a 2 (by decide), a _ li, a 1 (by decide)⟩, by
        rw [named _ (by decide), named _ (by decide)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> exact h.aside (by first | exact li | decide) (by
          first | exact li | decide)⟩ (by
      rw [named _ (by decide), named _ (by decide)]
      simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      change readPubkey y (role s arr 2 + 8) ≠ _ ∧ readPubkey y (role s arr 2 + 8) ≠ readPubkey y (role s arr 1 + 8)
      rw [g2.names 2 (by decide), g2.names _ li, g2.names 1 (by decide)]
      refine ⟨?_, k.ne _ _ (by decide)⟩
      unfold Outcome.into; split <;> exact k.ne _ _ (by decide)) (by
      rw [named _ (by decide)]
      simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      change _ ≠ readPubkey y (role s arr 1 + 8)
      rw [g2.names _ li, g2.names 1 (by decide)]
      unfold Outcome.into; split <;> exact k.ne _ _ (by decide))
    rw [named _ (by decide)] at m
    obtain ⟨m1, m2⟩ := m
    refine ⟨m1.trans (congrArg (·.toNat + minted.toNat) (n17 2 (by simp)).2), ?_⟩
    by_cases n : owedShares = 0
    · have ei : o.into = 16 := ite_eq_left n
      rw [ei] at m2 st3
      refine ⟨?_, ?_⟩
      · rw [m2, show held y (role s arr 16) = held s (role s arr 16) from (n17 16 (by simp)).1]
        change _ = _ + (minted - owedShares).toNat
        rw [n, UInt64.sub_zero]
      · change _ = _ + owedShares.toNat
        rw [n, show held x (role s arr 18) = held s (role s arr 18) from
          (st3.word (by decide) (k.off 18 (by decide)) (by decide)).trans (n17 18 (by simp)).1]
        rfl
    · have ei : o.into = 18 := ite_eq_right n
      have all : owedShares = minted := whole2.resolve_left n
      rw [ei] at m2 st3
      refine ⟨?_, ?_⟩
      · change _ = _ + (minted - owedShares).toNat
        rw [all, UInt64.sub_self, show held x (role s arr 16) = held s (role s arr 16) from
          (st3.word (by decide) (k.off 16 (by decide)) (by decide)).trans (n17 16 (by simp)).1]
        rfl
      · rw [m2, show held y (role s arr 18) = held s (role s arr 18) from (n17 18 (by simp)).1]
        change _ = _ + owedShares.toNat
        rw [all]
end

/-! ### The values, and what they buy -/

/-- What the pool counts of the buffer of a resolved market, read in a state with the account memory of `m`. -/
def Buffered (s m : SvmState) (arr buffer : UInt64) : Prop :=
  ∃ r, (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → r.mem x = m.mem x) ∧
    poolBuffer (role s arr 3) (role s arr 1 + 88) r = .ok buffer r

/-- The values that decide, at `v` in the state `z`, against the accounts in the state `m`, and what they buy. -/
structure Priced (s m : SvmState) (arr clock v : UInt64) (z : SvmState) {amount : UInt64} (o : Outcome amount) : Prop where
  /-- The refresh and the fee settlement leave the supply. -/
  shares : supplyOf m (role s arr) = supplyOf s (role s arr)
  total : z.readU64 (v + PoolVal.total) = supplyOf m (role s arr)
  equity : z.readU64 (v + PoolVal.equity) = capitalOf m (role s arr 4) + marginOf m (role s arr)
  equityFits : (capitalOf m (role s arr 4)).toNat + (marginOf m (role s arr)).toNat < 2 ^ 64
  profit : Pending s m (arr + 8) (z.readU64 (v + PoolVal.profit))
  buffer : Buffered s m arr (z.readU64 (v + PoolVal.buffer))
  /-- The rise and the drop are the move of the pool from the mark to a look of this slot. -/
  look : LpPoolBlock.Look m z (arr + 8) v clock
  /-- **If the pool has a position, the last look has a price and was taken in the slot at `clock`**, where the price account, account
      5, is no Pyth price (kind 2). Its words are those of the entry. Its key is none of the five that a refresh or a fee settlement
      may write. -/
  fresh : KeyApart s arr 5 [1, 3, 4, 7, 9] → z.readU64 (v + PoolVal.positioned) ≠ 0 → s.readU8 (role s arr 5 + 88 + Price.kind) ≠ 2 →
    s.readU64 (role s arr 5 + 88 + Price.lookPrice) ≠ 0 ∧ s.readU64 (role s arr 5 + 88 + Price.look) >>> 16 = m.readU64 clock
  bought : Bought s arr v z o
  /-- Anybody but the user of the request executes only near the mark. -/
  near : ¬ ByUser s arr → (z.readU64 (v + PoolVal.rise)).toNat * 10000 ≤ (z.readU64 (v + PoolVal.equity) +
    z.readU64 (v + PoolVal.profit) + z.readU64 (v + PoolVal.buffer)).toNat * 20

/-- What the orders of one run are made of. `priced` says whether the request is priced; if not, no share is minted. `place` to
    `buffer` belong to the refresh and the fee settlement; no statement below ties them to the accounts. `values` is the state
    whose values decide: behind the fee settlement, or the entry if nothing is priced. -/
structure Plan (amount : UInt64) where
  priced : Bool
  place : UInt64
  later : UInt64
  reward : UInt64
  lp : UInt64
  buffer : UInt64
  values : SvmState
  out : Outcome amount
  unpriced : priced = false → out.minted = 0

/-- The orders of the instruction: a priced request has at most one refresh and the fee settlement first, then the delivery. -/
def depositing (s : SvmState) (arr : UInt64) (person : Pubkey) {amount : UInt64} (g : Plan amount) : List Calls :=
  (if g.priced = true then
    opening (acct s (arr + 8)) 0 g.place ++ fees (acct s (arr + 8)) g.later g.reward g.lp g.buffer else []) ++
    delivery s arr person g.out

/-- The run from `s` reaches the plan's values: the checks lead to `e` and to the decision whether the request is priced; if so,
    the steps up to the reading of the values lead from there to `g.values`, and the values are read there. -/
def Reached (s : SvmState) (arr program : UInt64) {amount : UInt64} (g : Plan amount) : Prop :=
  ∃ e way clock, opened arr program s = .ok (way, role s arr 13 + 88, clock, g.priced) e ∧
    if g.priced = true then ∃ v z, valued arr (role s arr 13 + 88) clock e = .ok (v, 0) g.values ∧
      readPriced (arr + 8) v clock g.values = .ok () z ∧ Priced s g.values arr clock v z g.out
    else g.values = s

/-- What an accepted run has checked, decided and left. -/
structure Deposited (s t : SvmState) (arr program : UInt64) (g : Plan (amountOf s arr)) : Prop where
  checked : Checked s arr program
  reached : Reached s arr program g
  delivered : Delivered s t arr (capitalOf g.values (role s arr 4)) g.out

theorem buffer_ok {block v : UInt64} {u : Unit} {s t : SvmState} (h : readValues block v s = .ok u t)
    (low : v.toNat + 56 ≤ ACC_MEM_LO.toNat) (high : v.toNat + 56 ≤ block.toNat) (top : block.toNat + 96 ≤ ACC_MEM_LO.toNat) :
    ∃ r, (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → r.mem x = s.mem x) ∧
      poolBuffer (acct s block Blk.market) (acct s block Blk.pool + 88) r = .ok (t.readU64 (v + PoolVal.buffer)) r := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 48) : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
  steps [readValues, acc_ok, dataAt, supply, sum64] at h
  obtain ⟨c1, a1, u1, pp, a2, u2, pv, a3, u3, hp, a4, u4, bf, rfl⟩ := h
  obtain rfl := (reads pp).symm
  obtain rfl := (reads pv).symm
  obtain rfl := (reads hp).symm
  obtain rfl := (reads bf).symm
  have w {x y : SvmState} (k : Wrote v.toNat 56 x y) (o a : UInt64) (l : o.toNat ≤ 48) :
      Wrote v.toNat 56 x (y.writeU64 (v + o) a) := by
    have e := at' o l
    exact k.also ((wrote64 y (p := v + o) (v := a) (by omega)).wide (by omega) (by omega))
  have w0 (y : SvmState) (x : UInt64) : Wrote v.toNat 56 y (y.writeU64 v x) :=
    (wrote64 y (p := v) (v := x) (by omega)).wide (Nat.le_refl _) (by omega)
  have e1 := slot top (i := Blk.market) (by decide)
  have e2 := slot top (i := Blk.pool) (by decide)
  have b1 : Blk.market.toNat = 2 := rfl
  have b2 : Blk.pool.toNat = 0 := rfl
  have go {y : SvmState} {b : UInt64} (k : Wrote v.toNat 56 s y)
      (bf : poolBuffer (y.readU64 (block + 8 * Blk.market)) (AccountView.dataPtr (y.readU64 (block + 8 * Blk.pool))) y = .ok b y) :
      ∃ r, (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → r.mem x = s.mem x) ∧
        poolBuffer (acct s block Blk.market) (acct s block Blk.pool + 88) r = .ok b r := by
    rw [k.r64 (p := block + 8 * Blk.market) (by omega) (by omega), k.r64 (p := block + 8 * Blk.pool) (by omega) (by omega)] at bf
    exact ⟨y, fun x l => k.mem x (.inr (by omega)), bf⟩
  rw [SvmState.readU64_writeU64_same]
  refine go ?_ bf
  exact w (w (w (w (w (w0 _ _) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)

instance {a b : UInt64} : Silent (overdue a b) := by silent [overdue]

section
variable {room : UInt64 → Nat} {s e z t : SvmState} {arr clock rq : UInt64}

/-- What `valued` returns for a deposit: the place of its block, and the kind. -/
theorem valued_shape {x : UInt64 × UInt8} {m : SvmState} (run : valued arr rq clock e = .ok x m)
    (kind : ∀ a v, stackAlloc PoolVal.priced e = .ok v a → a.readU8 (rq + Req.kind) = 0) :
    ∃ a, stackAlloc PoolVal.priced e = .ok x.1 a ∧ x.2 = 0 := by
  unfold valued at run
  obtain ⟨v, a, al, run⟩ := bind_ok.mp run
  have run := LpDeposited.checks_past run (kind a v al)
  obtain ⟨_, _, -, run⟩ := bind_ok.mp run
  obtain ⟨_, _, -, run⟩ := bind_ok.mp run
  obtain ⟨_, _, -, run⟩ := bind_ok.mp run
  obtain ⟨rfl, -⟩ := pure_ok.mp run
  exact ⟨a, al, rfl⟩

/-- The refresh and the fee settlement, behind the checks of the price. -/
theorem settled_runs {a : SvmState} {v : UInt64} {kind : UInt8} (i : Input e arr 19) (stack : 3600 ≤ e.stackSp.toNat)
    (al : stackAlloc PoolVal.priced e = .ok v a) (us : Uses 72 e a) :
    ∃ g : UInt64 × UInt64 × UInt64 × UInt64 × UInt64, Runs (opening (acct e (arr + 8)) 0 g.1 ++
      fees (acct e (arr + 8)) g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2)
      (fun m => ∃ v a r, stackAlloc PoolVal.priced e = .ok v a ∧
        Opened (arr + 8) a r ∧ Fees (arr + 8) r m g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) (do
        refreshPool (arr + 8) 0
        settleFees (arr + 8) (← dataAt arr 1)
        return (v, kind)) a := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have qa := us.room; have qa' := us.low
  have bs := LpPoolBlock.block_of i (by decide)
  have sa (j : UInt64) (l : j.toNat < 12) : acct a (arr + 8) j = acct e (arr + 8) j := bs.same us.ran l
  obtain ⟨place, open'⟩ := refreshPool_runs (bs.keep us.ran) (by omega)
  rw [opening_same sa] at open'
  suffices all : ∃ g : UInt64 × UInt64 × UInt64 × UInt64, Runs (opening (acct e (arr + 8)) 0 place ++
      fees (acct e (arr + 8)) g.1 g.2.1 g.2.2.1 g.2.2.2)
      (fun m => ∃ v a r, stackAlloc PoolVal.priced e = .ok v a ∧
        Opened (arr + 8) a r ∧ Fees (arr + 8) r m g.1 g.2.1 g.2.2.1 g.2.2.2) (do
        refreshPool (arr + 8) 0
        settleFees (arr + 8) (← dataAt arr 1)
        return (v, kind)) a by
    obtain ⟨g, k⟩ := all
    exact ⟨⟨place, g⟩, k⟩
  refine Runs.pick open'.1 fun _ r er => ?_
  have o := open'.2 _ _ er
  have rr := us.ran.trans o.ran
  have qr := rr.room
  refine Runs.pass fun _ _ la => ?_
  obtain ⟨rfl, q⟩ := LpRuns.dataAt_ok la
  obtain rfl := q.symm
  obtain ⟨later, reward, lp, buffer, fr⟩ := fees_runs (bs.keep rr) (by omega)
  rw [fees_same fun j l => bs.same rr l, acct_role] at fr
  refine ⟨⟨later, reward, lp, buffer⟩, ?_⟩
  rw [← List.append_nil (fees _ _ _ _ _)]
  refine .part fr.1 fun _ m em => .done fun _ m' p => ?_
  obtain ⟨-, rfl⟩ := pure_ok.mp p
  exact ⟨v, a, r, al, o, fr.2 _ _ em⟩

/-- The first stage: the checks of the price, the refresh and the fee settlement. -/
theorem valued_runs (i : Input e arr 19) (stack : 3600 ≤ e.stackSp.toNat)
    (kind : ∀ a v, stackAlloc PoolVal.priced e = .ok v a → a.readU8 (rq + Req.kind) = 0) : ∃ place later reward lp buffer,
    Runs (opening (acct e (arr + 8)) 0 place ++ fees (acct e (arr + 8)) later reward lp buffer)
      (fun m => ∃ a r, valued arr rq clock e = .ok (a.stackSp, 0) m ∧
        a.stackSp.toNat + 72 = e.stackSp.toNat ∧ Uses 72 e a ∧ settingOf a = settingOf e ∧ Opened (arr + 8) a r ∧
        Fees (arr + 8) r m later reward lp buffer) (valued arr rq clock) e := by
  suffices all : ∃ g : UInt64 × UInt64 × UInt64 × UInt64 × UInt64, Runs (opening (acct e (arr + 8)) 0 g.1 ++
      fees (acct e (arr + 8)) g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2)
      (fun m => ∃ v a r, stackAlloc PoolVal.priced e = .ok v a ∧
        Opened (arr + 8) a r ∧ Fees (arr + 8) r m g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) (valued arr rq clock) e by
    obtain ⟨g, k1, k2⟩ := all
    refine ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2, k1, fun x m run => ?_⟩
    obtain ⟨v, a, r, al, o, f⟩ := k2 x m run
    obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
    obtain ⟨a', al', k⟩ := valued_shape run kind
    obtain ⟨e1, e2⟩ : v = x.1 ∧ a = a' := by
      rw [al] at al'
      injection al' with e1 e2
      exact ⟨e1, e2⟩
    have q := us.room; have q' := us.low
    refine ⟨a, r, ?_, by rw [sv]; exact ev, us, setting_ok al, o, f⟩
    rw [run, sv, e1, ← k]
  unfold valued
  refine Runs.pass fun v a al => Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 =>
    Runs.pass fun _ _ l5 => Runs.pass fun _ _ l6 => Runs.pass fun _ _ l7 => Runs.pass fun _ _ l8 => ?_
  obtain ⟨-, -, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  obtain rfl := (reads l1).symm
  obtain ⟨rfl, q⟩ := load8_ok.mp l2
  obtain rfl := q.symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  obtain rfl := (reads l5).symm
  obtain rfl := (reads l6).symm
  obtain ⟨-, q⟩ := require_ok.mp l7
  obtain rfl := q.symm
  obtain rfl := (reads l8).symm
  rw [ite_eq_right (show ¬(a.readU8 (rq + Req.kind) != 0) = true by rw [kind _ _ al]; decide)]
  split
  · refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => ?_
    obtain rfl := (reads l1).symm
    obtain rfl := (reads l2).symm
    refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => ?_
    obtain rfl := (reads l1).symm
    obtain rfl := (reads l2).symm
    refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => ?_
    obtain rfl := (reads l1).symm
    obtain ⟨-, q⟩ := require_ok.mp l2
    obtain rfl := q.symm
    exact settled_runs i stack al us
  · exact settled_runs i stack al us
end

/-- What the program's formulas guarantee if shares are minted, in whole numbers without a limit: at least what the request
    asks for, at a price that rounds in favour of the pool, and a loss at once of at most `most`. `T` stands for all shares, `E` for
    the equity, `R` for the pending profit, `B` for the buffer, and `U` and `L` for the rise and the drop up to the look. -/
structure Fair (amount minOut most minted cost T E R B U L : Nat) : Prop where
  least : minOut ≤ minted
  within : 0 < cost ∧ cost ≤ amount
  shares : 0 < T ∧ T + minted < 2 ^ 64
  value : 0 < E + R + (B + U) ∧ E + R + (B + U) < 2 ^ 64
  /-- The shares are worth at most their cost, at the value before the deposit and at the better of the mark and the look. -/
  price : minted * (E + R + (B + U)) ≤ cost * T
  /-- What leaving at once would cost, the exit fee included: at least one unit, at most the cost and at most what was signed. -/
  loss : 1 ≤ LpModel.lossOf minted cost T E L ∧ LpModel.lossOf minted cost T E L ≤ cost ∧ LpModel.lossOf minted cost T E L ≤ most

theorem fair_of {amount minOut most T E R B U L : UInt64} (h : joinShares amount minOut T E R B U ≠ 0)
    (under : exitLoss (joinShares amount minOut T E R B U) (depositCost (joinShares amount minOut T E R B U) (E + R + (B + U)) T) T E L ≤
      most) : Fair amount.toNat minOut.toNat most.toNat (joinShares amount minOut T E R B U).toNat
      (depositCost (joinShares amount minOut T E R B U) (E + R + (B + U)) T).toNat T.toNat E.toNat R.toNat B.toNat U.toNat L.toNat := by
  obtain ⟨whole, extra⟩ := LpModel.join_some h
  rw [whole] at h under ⊢
  clear whole
  generalize B + U = C at *
  have same : depositShares amount minOut T E R C = mintedShares amount minOut T (E + R + C) := by
    unfold depositShares at h ⊢
    dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i n1
      split at h
      · exact absurd rfl h
      · rename_i n2
        rw [ite_eq_right n1, ite_eq_right n2]
  have some_ : LpModel.mintedAt amount.toNat minOut.toNat T.toNat E.toNat R.toNat C.toNat ≠ 0 := by
    rw [← LpModel.deposit_exact]
    exact fun q => h (UInt64.toNat_inj.mp q)
  obtain ⟨fit, eq⟩ := LpModel.mintedAt_some some_
  have sum : (E + R + C).toNat = E.toNat + R.toNat + C.toNat := by
    have a : (E + R).toNat = E.toNat + R.toNat := plus (by omega)
    have b : (E + R + C).toNat = (E + R).toNat + C.toNat := plus (by omega)
    rw [b, a]
  have cost : (depositCost (depositShares amount minOut T E R C) (E + R + C) T).toNat = LpModel.costOf
      (LpModel.minted amount.toNat minOut.toNat T.toNat (E.toNat + R.toNat + C.toNat))
      (E.toNat + R.toNat + C.toNat) T.toNat := by
    rw [same] at h ⊢
    rw [LpModel.cost_exact _ _ _ _ h, LpModel.minted_exact, sum]
  have n := eq ▸ some_
  obtain ⟨m1, m2, m4, m5, m6⟩ := LpModel.minted_bounds n
  obtain ⟨c1, c2, c3⟩ := LpModel.cost_bounds n
  have made : (depositShares amount minOut T E R C).toNat = _ := (LpModel.deposit_exact _ _ _ _ _ _).trans eq
  have part := Nat.le_trans (Nat.mul_le_mul_left (LpModel.minted amount.toNat minOut.toNat T.toNat (E.toNat + R.toNat + C.toNat))
    (show E.toNat ≤ E.toNat + R.toNat + C.toNat by omega)) c3
  have loss := LpModel.loss_exact (depositShares amount minOut T E R C)
    (depositCost (depositShares amount minOut T E R C) (E + R + C) T) T E L m1 (by rw [made]; exact m4) (by rw [made, cost]; exact part)
  have under' := UInt64.le_iff_toNat_le.mp under
  have b := LpModel.loss_bounds L.toNat m1 c2 part
  rw [loss] at under'
  rw [cost, made] at under' ⊢
  simp only [extra] at m1 m2 m4 m5 c1 c2 c3 b under' fit ⊢
  exact ⟨m5, ⟨c2, c1⟩, ⟨m1, m4⟩, ⟨m2, fit⟩, c3, b.1, b.2, under'⟩

/-- The amount of an accepted deposit is spent, paid back or owed, and nothing of it is left over. -/
theorem whole_of {amount : UInt64} (o : Outcome amount) (le : o.cost.toNat ≤ amount.toNat) :
    o.cost.toNat + o.back.toNat + o.owedQuote.toNat = amount.toNat := by
  have e : (amount - o.cost).toNat = amount.toNat - o.cost.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
  unfold Outcome.back
  rcases o.quote with q | q
  · rw [q, UInt64.sub_zero, e, UInt64.toNat_zero]; omega
  · rw [q, UInt64.sub_self, e, UInt64.toNat_zero]; omega

/-! ### The instruction -/

/-- **The entry** of a request to deposit: nothing here is about a called program. -/
structure Entry (room : UInt64 → Nat) (s : SvmState) (arr program : UInt64) : Prop where
  input : Input s arr 19
  lens : Lengths room s arr 19
  spaced : Spaced room s arr 19
  stack : 9216 ≤ s.stackSp.toNat
  own : Near s program
  deposits : s.readU8 (role s arr 13 + 88 + Req.kind) = 0
  apart : Apart s arr

section
variable {room : UInt64 → Nat} {s e z t : SvmState} {arr program way clock : UInt64}

theorem Entry.known (h : Entry room s arr program) (c : Checked s arr program) : Known s arr where
  apart := h.apart
  two := fun q => apart_at h.apart (i := 13) (j := 1) (by decide) (by decide) (by decide) (by decide) (by unfold nameOf; rw [q])
  token := c.accounts.token
  owner := c.owner
  kind := h.deposits
  pending := c.pending

theorem Known.front (k : Known s arr) (h : Entry room s arr program) : LpExecuted.Front room s arr where
  lens := h.lens
  spaced := h.spaced
  pool := k.off 1 (by decide)
  mint := k.off 2 (by decide)
  market := k.off 3 (by decide)
  portfolio := k.off 4 (by decide)
  request := k.off 13 (by decide)

/-- The state behind the refresh and the fee settlement is one in which the decision can be made. -/
theorem begun_of {k : Nat} {f : LpFigures.FeePlan} (h : Entry room s arr program) (kn : Known s arr)
    (kept : LpExecuted.Kept room s (LpFigures.afterFees s (role s arr 1) f) z arr) (r : Ran k s z)
    (w : Words z way (role s arr 1) (role s arr 14) (role s arr 13)) (tok : z.readU64 way = role s arr 11) :
    Begun room s arr way z := by
  have i := h.input
  have p1 := i.acc 1 (by decide)
  refine ⟨⟨i.keep r, fun j l => i.same r j l, kept.setting, kept.housed, fun j l => kept.names _ ⟨j, l, rfl⟩, w, tok⟩,
    fun j l n => ?_, fun q c => ?_⟩
  · have n1 : role s arr j ≠ role s arr 1 := fun q => n 1 (by simp) (by unfold nameOf; rw [q])
    exact Same.trans (fun y my => LpFigures.afterFees_far s _ p1 (inside_far (i.apart 1 j (by decide) l) n1 my))
      (kept.spares _ (i.acc j l) (fun a la => h.spaced a j la l) fun _ a m => n a (by revert a; simp +contextual))
  · exact ((kept.spares _ p1 (fun a la => h.spaced a 1 la (by decide)) fun _ => kn.off 1 (by decide)).word p1 c.1).trans
      (LpFigures.afterFees_word s _ p1 c)

/-- **The execution of a request to deposit**, from the start of the instruction. Any run makes at most the orders of `depositing`
    in this sequence, and one that fails may stop early; its amounts are not tied to the values. An order that pays the user, in
    quote or in shares, goes to an account that was at the entry a token account of the right mint, not frozen, with the user of
    the request as its authority. An accepted run is `Deposited`: its checks hold at the entry, the amounts are those that the
    program computes for the values that this run reads, and the exit is that of `Delivered`. -/
theorem deposit_orders (h : Entry room s arr program) : ∃ g : Plan (amountOf s arr),
    Runs (depositing s arr (userOf s arr) g) (fun t => Deposited s t arr program g)
      (executeLpRequest arr program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := h.input
  have h1 := i.low; have h2 := i.high; have stack := h.stack
  have a (j : UInt64) (l : j.toNat < 19) : Account (role s arr j) := i.acc j l
  haveI : Nonempty (Plan (amountOf s arr)) :=
    ⟨⟨false, 0, 0, 0, 0, 0, s, ⟨0, 0, 0, 0, fun _ => rfl, .inl rfl, .inl rfl⟩, fun _ => rfl⟩⟩
  rw [request_split]
  refine Runs.pass fun ⟨way, r, clock, priced⟩ e op => ?_
  obtain ⟨rfl, us, checked, party⟩ := opened_ok op i (by omega) h.own
  have kn := h.known checked
  have hs := setting_ok op
  have qe := us.room; have qe' := us.low
  have w1 := party.low; have w2 := party.high
  have slots (j : UInt64) (l : j.toNat < 19) : role e arr j = role s arr j := i.same us.ran j l
  have ne14 := (entry_near i 13 (by decide)).2
  have words {k : Nat} {z : SvmState} (r : Ran k e z) : Words z way (role s arr 1) (role s arr 14) (role s arr 13) ∧
      z.readU64 way = role s arr 11 := by
    have q := r.low
    have at' (o : UInt64) (l : o.toNat ≤ 24) : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    have rd (o : UInt64) (l : o.toNat ≤ 24) : z.readU64 (way + o) = e.readU64 (way + o) :=
      r.r64 (by rw [at' o l]; omega) (by rw [at' o l]; omega)
    exact ⟨⟨by omega, by omega, (rd _ (by decide)).trans (party.pool.trans (slots 1 (by decide))),
      (rd _ (by decide)).trans (party.owner.trans (slots 14 (by decide))),
      (rd _ (by decide)).trans (party.request.trans (slots 13 (by decide)))⟩,
      (r.r64 w1 (by omega)).trans (party.token.trans (slots 11 (by decide)))⟩
  dsimp only
  cases priced with
  | false =>
    have low (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : e.mem y = s.mem y := us.mem y (by omega)
    have kept0 : LpExecuted.Kept room s (LpFigures.afterFees s (role s arr 1)
        ⟨marketGone, 0, 0, 0⟩) s arr := by
      unfold LpFigures.afterFees
      rw [ite_eq_left rfl]
      exact ⟨rfl, CallFrame.housed_slots i h.spaced h.lens, fun _ _ => rfl, fun _ _ _ _ => Same.refl _ _⟩
    obtain ⟨w, tok⟩ := words (Uses.refl e).ran
    have b := begun_of h kn (kept0.low hs low) us.ran w tok
    obtain ⟨⟨o, m0⟩, run⟩ := refund_runs kn b (by omega)
    refine ⟨⟨false, 0, 0, 0, 0, 0, s, o, fun _ => m0⟩, ?_⟩
    unfold depositing
    rw [ite_eq_right (show ¬ false = true by decide), List.nil_append]
    refine Runs.imp run fun t d => ⟨checked, ⟨e, way, clock, op, by rw [ite_eq_right (show ¬ false = true by decide)]⟩, ?_⟩
    have cap : capitalOf e (role s arr 4) = capitalOf s (role s arr 4) := us.word (entry_near i 4 (by decide)).2 (by decide)
    rwa [cap] at d
  | true =>
    have bs := LpPoolBlock.block_of i (by decide)
    have named (j : UInt64) (l : j.toNat < 12) : acct s (arr + 8) j = role s arr (j + 1) := acct_role s arr j
    have back (j : UInt64) (l : j.toNat < 12) := block_back i us j l
    have kind (c : SvmState) (v : Ptr) (al : stackAlloc PoolVal.priced e = .ok v c) :
        c.readU8 (role s arr 13 + 88 + Req.kind) = 0 := by
      obtain ⟨-, -, uc⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
      exact ((us.trans uc).byte ne14 (by decide)).trans h.deposits
    rw [ite_eq_left rfl, priced_split]
    obtain ⟨place, later, reward, lp, buffer, first⟩ := valued_runs (rq := role s arr 13 + 88) (clock := clock) (i.keep us.ran)
      (by omega) kind
    rw [opening_same back, fees_same back] at first
    suffices all : ∃ g : SvmState × Outcome (amountOf s arr), Runs (opening (acct s (arr + 8)) 0 place ++
        fees (acct s (arr + 8)) later reward lp buffer ++ delivery s arr (userOf s arr) g.2)
        (fun t => Deposited s t arr program ⟨true, place, later, reward, lp, buffer, g.1, g.2, fun q => nomatch q⟩)
        (do
          let x ← valued arr (role s arr 13 + 88) clock
          readPriced (arr + 8) x.1 clock
          checkNear arr (role s arr 13 + 88) x.1 x.2
          if x.2 == 0 then executeDeposit arr way (role s arr 13 + 88) x.1
          else executeRedemption arr way (role s arr 13 + 88) x.1) e by
      obtain ⟨g, k⟩ := all
      refine ⟨⟨true, place, later, reward, lp, buffer, g.1, g.2, fun q => nomatch q⟩, ?_⟩
      unfold depositing
      rw [ite_eq_left rfl]
      exact k
    haveI : Nonempty (SvmState × Outcome (amountOf s arr)) := ⟨s, ⟨0, 0, 0, 0, fun _ => rfl, .inl rfl, .inl rfl⟩⟩
    refine Runs.pick first.1 fun x m vl => ?_
    obtain ⟨c, r, vl', spc, uc, hc, o, fe⟩ := first.2 _ _ vl
    obtain rfl : x = (c.stackSp, 0) := by
      have q := vl.symm.trans vl'
      injection q
    have u := us.trans uc
    have qc := u.room; have qc' := u.low
    have rr := u.ran.trans o.ran
    have qr := rr.room; have qr' := rr.low; have qo := o.ran.low
    have em : Ran 3504 c m := by
      rcases fe with ⟨-, rfl⟩ | ⟨-, -, -, k, -⟩
      · exact Ran.wide o.ran (by decide)
      · exact wide_trans o.ran k.ran (by decide)
    have qm := em.room; have qm' := em.low
    have rm := u.ran.trans em
    have front := kn.front h
    have kept := LpExecuted.kept_fees i front u (hc.trans hs) o fe
    dsimp only
    refine Runs.pass fun _ z rv => ?_
    refine Runs.pass fun _ _ nr => ?_
    obtain rfl := (reads nr).symm
    rw [ite_eq_left (show ((0 : UInt8) == 0) = true by decide)]
    have sm (j : UInt64) (l : j.toNat < 12) : acct m (arr + 8) j = role s arr (j + 1) := (bs.same rm l).trans (named j l)
    have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (n := 8) (by simp; omega)
    obtain ⟨vals, look, m', rv', behind'⟩ := priced_values_ok rv (by omega) (by rw [sm _ (by decide)]; exact a 4 (by decide))
      (by rw [sm _ (by decide)]; exact a 5 (by decide)) (by omega) (by omega)
    obtain ⟨rb, mb, bf⟩ := buffer_ok rv' (by omega) (by omega) (by omega)
    rw [← behind'.r64 (by rw [show (c.stackSp + PoolVal.buffer).toNat = c.stackSp.toNat + 48 from plus (n := PoolVal.buffer) (by change _ + 48 < _; omega)]; omega)
      (by rw [show (c.stackSp + PoolVal.buffer).toNat = c.stackSp.toNat + 48 from plus (n := PoolVal.buffer) (by change _ + 48 < _; omega)]; omega)] at bf
    obtain ⟨wv, vc, ve, vt, -, ⟨w, wm, wp⟩, fitE⟩ := vals
    simp only [sm Blk.portfolio (by decide), sm Blk.shareMint (by decide)] at vc ve vt fitE
    rw [sm Blk.market (by decide), sm Blk.pool (by decide)] at bf
    have hz := setting_ok rv
    have low (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : z.mem y = m.mem y := wv.mem y (.inr (by omega))
    have spz := congrArg UInt64.toNat wv.sp
    have rz : Ran 3576 e z := by
      have q := uc.ran.trans em
      exact ⟨fun y l l' => (wv.mem y (.inr (by omega))).trans (q.mem y l l'), by omega, by omega⟩
    obtain ⟨wz, tok⟩ := words rz
    have b := begun_of h kn (kept.low hz low) (us.ran.trans rz) wz tok
    have bm : Begun room s arr way m := by
      obtain ⟨wz, tok⟩ := words (uc.ran.trans em)
      exact begun_of h kn kept rm wz tok
    have two : supplyOf m (role s arr) = supplyOf s (role s arr) :=
      (bm.same 2 (by decide) (kn.off 2 (by decide))).word (a 2 (by decide)) (by decide)
    have fresh (k : KeyApart s arr 5 [1, 3, 4, 7, 9]) (holds : z.readU64 (c.stackSp + PoolVal.positioned) ≠ 0)
        (pool : s.readU8 (role s arr 5 + 88 + Price.kind) ≠ 2) : s.readU64 (role s arr 5 + 88 + Price.lookPrice) ≠ 0 ∧
        s.readU64 (role s arr 5 + 88 + Price.look) >>> 16 = m.readU64 clock := by
      have n : role s arr 5 ≠ role s arr 1 := fun q => k 1 (by simp) (congrArg (fun x => readPubkey s (x + 8)) q)
      have price : Same (role s arr 5) s m :=
        Same.trans (fun y my => LpFigures.afterFees_far s _ (a 1 (by decide)) (inside_far (i.apart 1 5 (by decide) (by decide)) n my))
          (kept.spares _ (a 5 (by decide)) (fun j l => h.spaced j 5 l (by decide)) fun _ j mj => k j (List.mem_cons_of_mem _ mj))
      have place := (opened_all op i (by omega) h.own).2.2
      have f := look.fresh holds
      rw [show acct m (arr + 8) Blk.price = role s arr 5 from sm _ (by decide), price.word (a 5 (by decide)) (by decide),
        price.word (a 5 (by decide)) (by decide), byte_at price (a 5 (by decide)) (by decide)] at f
      have q := f pool
      exact ⟨q.1, q.2 (by omega) (by omega)⟩
    have capz : capitalOf z (role s arr 4) = capitalOf m (role s arr 4) :=
      Same.word (x := role s arr 4) (fun y my => low y (by have := (a 4 (by decide)).1; have := my.1; omega)) (a 4 (by decide))
        (by decide)
    obtain ⟨o', run⟩ := deposit_runs (v := c.stackSp) kn b (by omega) (by omega) (Eq.trans vt two) (vc.trans capz.symm)
    refine ⟨⟨m, o'⟩, Runs.imp run fun t ⟨bought, d⟩ => ⟨checked, ⟨e, way, clock, op, ?_⟩, by rwa [capz] at d⟩⟩
    rw [ite_eq_left rfl]
    refine ⟨c.stackSp, z, vl', rv, two, vt, ve, fitE,
      ⟨w, fun y l => wm y (.inr (by omega)), fun j l => ?_, wp⟩, ⟨rb, mb, bf⟩, look, fresh, bought, fun other => ?_⟩
    · have ej : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
      have e9 : (arr + 8 + 8 * j).toNat = arr.toNat + 8 + 8 * j.toNat := by rw [plus (by omega), e8, ej]
      exact (PerpUpG0003.Steps.read64_same (by omega) fun y b _ => wm y (.inr (by omega))).trans (bs.same rm l)
    · have q := LpRuns.near_ok nr (fun e => other (by
        rw [b.stage.slots 0 (by decide)] at e
        change readPubkey z (role s arr 0 + 8) = _ at e
        rwa [b.stage.names 0 (by decide), name_at (b.same 13 (by decide) (kn.off 13 (by decide))) (b.stage.acc (j := 13) (by decide)) (by decide)] at e))
      rwa [ite_eq_left rfl] at q

/-- **What an accepted deposit is worth.** If shares are minted, the request was priced, and shares and cost are `Fair` for the
    values that the run read. In every case cost, payment and debt are together the amount of the request. -/
theorem deposited_fair {g : Plan (amountOf s arr)} (d : Deposited s t arr program g) :
    (g.out.minted ≠ 0 → ∃ clock v z, readPriced (arr + 8) v clock g.values = .ok () z ∧ Priced s g.values arr clock v z g.out ∧
      Fair (amountOf s arr).toNat (s.readU64 (role s arr 13 + 88 + Req.minOut)).toNat
        (s.readU64 (role s arr 13 + 88 + Req.maxForfeit)).toNat g.out.minted.toNat g.out.cost.toNat
        (z.readU64 (v + PoolVal.total)).toNat (z.readU64 (v + PoolVal.equity)).toNat (z.readU64 (v + PoolVal.profit)).toNat
        (z.readU64 (v + PoolVal.buffer)).toNat (z.readU64 (v + PoolVal.rise)).toNat (z.readU64 (v + PoolVal.drop)).toNat) ∧
    g.out.cost.toNat + g.out.back.toNat + g.out.owedQuote.toNat = (amountOf s arr).toNat := by
  have first : g.out.minted ≠ 0 → ∃ clock v z, readPriced (arr + 8) v clock g.values = .ok () z ∧ Priced s g.values arr clock v z g.out ∧
      Fair (amountOf s arr).toNat (s.readU64 (role s arr 13 + 88 + Req.minOut)).toNat
        (s.readU64 (role s arr 13 + 88 + Req.maxForfeit)).toNat g.out.minted.toNat g.out.cost.toNat
        (z.readU64 (v + PoolVal.total)).toNat (z.readU64 (v + PoolVal.equity)).toNat (z.readU64 (v + PoolVal.profit)).toNat
        (z.readU64 (v + PoolVal.buffer)).toNat (z.readU64 (v + PoolVal.rise)).toNat (z.readU64 (v + PoolVal.drop)).toNat := fun n => by
    obtain ⟨e, way, clock, -, r⟩ := d.reached
    split at r
    · obtain ⟨v, z, -, rv, p⟩ := r
      obtain ⟨b1, b2, b3⟩ := p.bought.1 n
      refine ⟨clock, v, z, rv, p, ?_⟩
      rw [b2] at b3 ⊢
      rw [b1] at n ⊢
      exact fair_of n b3
    · rename_i q
      exact absurd (g.unpriced (by simpa using q)) n
  refine ⟨first, whole_of _ ?_⟩
  by_cases n : g.out.minted = 0
  · rw [g.out.free n]; exact Nat.zero_le _
  · obtain ⟨_, _, _, _, _, f⟩ := first n
    exact f.within.2

/-- **At a price only the user of the request gets the amount back.** If an accepted execution prices the request and mints no
    share, its caller, account 0, is the user of the request. So an execution by anybody else fills the request within its signed
    terms, or it does not price it. -/
theorem deposited_by_user {g : Plan (amountOf s arr)} (d : Deposited s t arr program g) (p : g.priced = true)
    (none : g.out.minted = 0) : ByUser s arr := by
  obtain ⟨e, way, clock, -, r⟩ := d.reached
  rw [ite_eq_left p] at r
  obtain ⟨v, z, -, -, q⟩ := r
  exact (q.bought.2 none).2

/-- **An execution by anybody else happens near the mark.** From the mark to the look the pool gains at most the exit fee's part
    of what a new share is priced from at the mark: `rise x 10,000 ≤ (equity + profit + buffer) x 20`, in the values that the run
    read, as exact numbers. -/
theorem deposited_near {g : Plan (amountOf s arr)} (d : Deposited s t arr program g) (p : g.priced = true)
    (other : ¬ ByUser s arr) : ∃ clock v z, readPriced (arr + 8) v clock g.values = .ok () z ∧ Priced s g.values arr clock v z g.out ∧
      (z.readU64 (v + PoolVal.rise)).toNat * 10000 ≤ ((z.readU64 (v + PoolVal.equity)).toNat +
        (z.readU64 (v + PoolVal.profit)).toNat + (z.readU64 (v + PoolVal.buffer)).toNat) * 20 := by
  obtain ⟨clock, v, z, rv, q, f⟩ := (deposited_fair d).1 fun none => other (deposited_by_user d p none)
  refine ⟨clock, v, z, rv, q, Nat.le_trans (q.near other) (Nat.mul_le_mul_right _ ?_)⟩
  rw [UInt64.toNat_add, UInt64.toNat_add]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_right (Nat.mod_le _ _) _)

/-- **A deposit that cannot be filled as signed stays.** `z` is the state behind the reading of the values, which stand at `v`. If
    they give no share, or leaving at once would lose more than was signed, whoever executes the request, except its user, is
    refused with 1473. A refused instruction leaves no state: the runtime discards what the run wrote. -/
theorem unfilled_refused {v : UInt64}
    (w : let T := z.readU64 (v + PoolVal.total); let E := z.readU64 (v + PoolVal.equity)
      let R := z.readU64 (v + PoolVal.profit); let B := z.readU64 (v + PoolVal.buffer)
      let U := z.readU64 (v + PoolVal.rise); let L := z.readU64 (v + PoolVal.drop)
      let n := joinShares (amountOf z arr) (z.readU64 (role z arr 13 + 88 + Req.minOut)) T E R B U
      n = 0 ∨ z.readU64 (role z arr 13 + 88 + Req.maxForfeit) < exitLoss n (depositCost n (E + R + (B + U)) T) T E L)
    (other : ¬ ByUser z arr) : executeDeposit arr way (role z arr 13 + 88) v z = .err errNotFree z := by
  unfold amountOf at w
  dsimp only at w
  unfold executeDeposit
  rw [bind_load64, bind_load64, bind_load64, bind_load64, bind_load64, bind_load64]
  dsimp only
  rw [bind_load64]
  split
  · exact LpRuns.holder_only other
  · rename_i some'
    rw [bind_load64, bind_load64, ite_eq_left (w.resolve_left fun q => some' (beq_iff_eq.mpr q))]
    exact LpRuns.holder_only other

/-- **Nobody who holds shares loses to somebody who joins.** After a deposit that mints, each share is worth at least what it was:
    `E x (shares after) ≤ (E + cost) x (shares before)`, for the equity `E` that the run read. The same holds at the look, for all
    that the pool has there: `V = E + profit + buffer + rise`. The supply at the exit is the one at the entry and the minted
    shares, without a wrap. -/
theorem joined_no_dilution {g : Plan (amountOf s arr)} (d : Deposited s t arr program g) (n : g.out.minted ≠ 0) :
    ∃ clock v z, readPriced (arr + 8) v clock g.values = .ok () z ∧ Priced s g.values arr clock v z g.out ∧
      (supplyOf t (role s arr)).toNat = (supplyOf s (role s arr)).toNat + g.out.minted.toNat ∧
      (z.readU64 (v + PoolVal.equity)).toNat * (supplyOf t (role s arr)).toNat ≤
        ((z.readU64 (v + PoolVal.equity)).toNat + g.out.cost.toNat) * (supplyOf s (role s arr)).toNat ∧
      let V := (z.readU64 (v + PoolVal.equity)).toNat + (z.readU64 (v + PoolVal.profit)).toNat +
        ((z.readU64 (v + PoolVal.buffer)).toNat + (z.readU64 (v + PoolVal.rise)).toNat)
      V * (supplyOf t (role s arr)).toNat ≤ (V + g.out.cost.toNat) * (supplyOf s (role s arr)).toNat := by
  obtain ⟨clock, v, z, rv, p, f⟩ := (deposited_fair d).1 n
  have total := p.total.trans p.shares
  have fits := f.shares.2
  have price := f.price
  rw [total] at fits price
  have sup : (supplyOf t (role s arr)).toNat = (supplyOf s (role s arr)).toNat + g.out.minted.toNat := by
    rw [d.delivered.supply, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have each (V : Nat) (part : g.out.minted.toNat * V ≤ g.out.cost.toNat * (supplyOf s (role s arr)).toNat) :
      V * (supplyOf t (role s arr)).toNat ≤ (V + g.out.cost.toNat) * (supplyOf s (role s arr)).toNat := by
    rw [sup, Nat.mul_add, Nat.add_mul, Nat.mul_comm V g.out.minted.toNat]
    omega
  exact ⟨clock, v, z, rv, p, sup, each _ (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) price), each _ price⟩
end

end PerpUpG0004.LpDepositValue
