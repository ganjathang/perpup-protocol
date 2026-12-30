/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The execution of a request to redeem at a price, `Wrapper.executePriced`: the refresh of the pool, the fee settlement, and then
  either the return of the shares or the redemption. The orders in their sequence, what an accepted redemption pays, and what it
  leaves in the pool, the request and all other accounts. Nothing is assumed about what a called program writes. The
  premises are about the entry: the accounts and their recorded lengths, the layout and the keys (`Front`, `Payee`).
-/
import PerpUpG0004.LpReturned

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpExecuted

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed PerpUpG0004.LpExecuteSteps PerpUpG0004.LpReturned
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.LpFigures (supplyOf marginOf initialOf Pending Reserved FeePlan Calm afterFees afterFees_word afterFees_far)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Lengths Sized housed_slots Same Spaced Slots)

/-! ### The premises -/

/-- The 19 accounts at the entry: the state records their lengths, they lie beside each other, and the listed keys differ. No
    check of the program is behind the differences between accounts of the called programs. -/
structure Front (room : UInt64 → Nat) (s : SvmState) (arr : UInt64) : Prop where
  lens : Lengths room s arr 19
  spaced : Spaced room s arr 19
  pool : KeyApart s arr 1 [2, 3, 4, 7, 9, 13, 18]
  mint : KeyApart s arr 2 [3, 4, 7, 9, 13, 18]
  market : KeyApart s arr 3 [4, 7, 9]
  portfolio : KeyApart s arr 4 [3, 7, 9, 13, 18]
  request : KeyApart s arr 13 [2, 3, 4, 7, 9, 18]

/-- The account at position `d`, which is paid, is none of the others that a run may write. -/
def Payee (s : SvmState) (arr d : UInt64) : Prop := KeyApart s arr d [1, 2, 3, 4, 7, 9, 13, 18]

/-- The owner's share account is none of the others that a run may write, `d` being the one that is paid. -/
def Taker (s : SvmState) (arr d : UInt64) : Prop := KeyApart s arr 16 [1, 2, 3, 4, 7, 9, 13, d]

/-- The flags of the request of an instruction, account 13. -/
def flagsOf (s : SvmState) (arr : UInt64) : UInt64 := (s.readU8 (role s arr 13 + 88 + Req.flags)).toUInt64

/-- The entry of the execution: the accounts, the words at `way`, and a pending request to redeem. -/
structure Start (room : UInt64 → Nat) (s : SvmState) (arr way : UInt64) : Prop where
  input : Input s arr 19
  party : Party s arr way
  stack : 8192 ≤ s.stackSp.toNat
  front : Front room s arr
  kind : s.readU8 (role s arr 13 + 88 + Req.kind) ≠ 0
  pending : s.readU8 (role s arr 13 + 88 + Req.state) = 0

/-! ### The orders -/

/-- What the orders of one run are made of: the place of the position that is refreshed, the status and the amounts of the fee
    settlement, whether the pool holds a position, and the outcome. `values` is meant to be the state after the fee settlement;
    `Traced` says that it is the one of a run. -/
structure Plan where
  place : UInt64
  later : UInt64
  reward : UInt64
  lp : UInt64
  buffer : UInt64
  positioned : UInt64
  out : Outcome
  values : SvmState

/-- The orders of an execution of `n` shares: at most one refresh, the fee settlement, and then the return or the redemption. -/
def execution (P a : UInt64 → UInt64) (n : UInt64) (g : Plan) : List Calls :=
  (opening P 0 g.place ++ fees P g.later g.reward g.lp g.buffer) ++
    if g.out.returned then giving a (n - g.out.left)
    else redemption P a g.positioned g.out.burned (n - g.out.burned - g.out.left) g.out.pay g.out.owed

/-! ### The values that a run reads -/

/-- `Wrapper.executePriced` up to the reading of the values: the checks, the refresh and the fee settlement. It returns the place
    for the values and the kind of the request. -/
def valued (arr r clock : UInt64) : SolanaM (UInt64 × UInt8) := do
  let block := arr + 8
  let v ← stackAlloc PoolVal.priced
  let e ← dataAt arr 5
  let kind ← loadU8 r Req.kind
  SolanaM.require (priceQualifies (← loadU64 e Price.postedSlot) (← loadU64 e Price.publishTime) (← loadU64 r Req.requestSlot)
    (← loadU64 r Req.requestTime)) errNoRound
  checkValuation block clock 0 true
  if kind != 0 then checkOpenMark block
  if kind == 0 then SolanaM.require ((← loadU64 e Price.settled) == 1) errEvidence
  if kind == 0 then SolanaM.require (!(← overdue (← acc arr 3) (← loadU64 clock 0))) errDepositStale
  refreshPool block 0
  settleFees block (← dataAt arr 1)
  return (v, kind)

/-- What follows `valued` in the program. -/
theorem priced_split (arr way r clock : UInt64) : executePriced arr way r clock = (do
    let x ← valued arr r clock
    readPriced (arr + 8) x.1 clock
    checkNear arr r x.1 x.2
    if x.2 == 0 then executeDeposit arr way r x.1 else executeRedemption arr way r x.1) := by
  unfold executePriced valued
  simp only [bind_assoc]
  repeat refine congrArg _ (funext fun _ => ?_)
  cases k : (‹UInt8› == 0) <;>
    simp only [bne, k, bind_assoc, pure_bind, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]

/-- The run from `s` to `t` and the plan `g` belong together. The successful steps up to the reading of the values lead from `s` to
    `g.values`, `readPriced` leads from there to `z`, with the values at `v`, and the decision in `z` ends in `t`. The outcome is
    computed from the values at `v`. -/
structure Traced (s t : SvmState) (arr way clock : UInt64) (g : Plan) (v : UInt64) (z : SvmState) : Prop where
  reached : valued arr (role s arr 13 + 88) clock s = .ok (v, s.readU8 (role s arr 13 + 88 + Req.kind)) g.values
  read : readPriced (arr + 8) v clock g.values = .ok () z
  look : Look g.values z (arr + 8) v clock
  positioned : g.positioned = z.readU64 (v + PoolVal.positioned)
  chosen : Chosen z arr v g.out
  ended : executeRedemption arr way (role s arr 13 + 88) v z = .ok () t
  /-- The request, its user and the caller are in `z` those of the entry. -/
  request : role z arr 13 = role s arr 13
  user : ByUser z arr ↔ ByUser s arr
  /-- Anybody but the user executes only near the mark. -/
  near : ¬ ByUser s arr → (z.readU64 (v + PoolVal.drop)).toNat * 10000 ≤ (z.readU64 (v + PoolVal.equity)).toNat * 20
  /-- The values lie below the stack of the entry, whose words the steps up to there leave, and so they do the price account. -/
  below : v.toNat + 72 ≤ s.stackSp.toNat
  kept : Ran 4096 s g.values
  price : KeyApart s arr 5 [1, 3, 4, 7, 9] → Same (role s arr 5) s g.values

/-- The entry fixes the state that the values are read in, the values, and the outcome but for what stays owed. -/
theorem Traced.unique {s t t' z z' : SvmState} {arr way way' clock v v' : UInt64} {g g' : Plan} (a : Traced s t arr way clock g v z)
    (b : Traced s t' arr way' clock g' v' z') : v = v' ∧ g.values = g'.values ∧ z = z' ∧ g.positioned = g'.positioned ∧
      g.out.returned = g'.out.returned ∧ g.out.burned = g'.out.burned ∧ g.out.pay = g'.out.pay := by
  have e := a.reached.symm.trans b.reached
  simp only [SvmStep.ok.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨rfl, m⟩ := e
  have q := a.read
  rw [m, b.read] at q
  simp only [SvmStep.ok.injEq, true_and] at q
  subst q
  exact ⟨rfl, m, rfl, a.positioned.trans b.positioned.symm, a.chosen.unique b.chosen⟩

/-- **A pool with a position is valued only at a look of the slot of the execution.** The price account, account 5, is no Pyth price
    (kind 2): then the price of its last look is not 0, and that look was taken in the slot of the clock. Both are read as they
    stand at the entry. -/
theorem Traced.fresh {s t z : SvmState} {arr way clock v : UInt64} {g : Plan} (a : Traced s t arr way clock g v z) (i : Input s arr 19)
    (apart : KeyApart s arr 5 [1, 3, 4, 7, 9]) (low : s.stackSp.toNat ≤ clock.toNat) (high : clock.toNat + 8 ≤ ACC_MEM_LO.toNat)
    (holds : g.positioned ≠ 0) (pool : s.readU8 (role s arr 5 + 88 + Price.kind) ≠ 2) :
    s.readU64 (role s arr 5 + 88 + Price.lookPrice) ≠ 0 ∧ s.readU64 (role s arr 5 + 88 + Price.look) >>> 16 = s.readU64 clock := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e : acct g.values (arr + 8) Blk.price = role s arr 5 := (acct_role g.values arr Blk.price).trans (i.same a.kept 5 (by decide))
  have p := a.price apart
  have f := a.look.fresh (by rw [← a.positioned]; exact holds)
  rw [e, p.word (i.acc 5 (by decide)) (by decide), p.word (i.acc 5 (by decide)) (by decide), LpAccounts.byte_at p (i.acc 5 (by decide)) (by decide),
    a.kept.r64 low high] at f
  have q := f pool
  exact ⟨q.1, q.2 (Nat.le_trans a.below low) (by omega)⟩

/-! ### What an accepted redemption has computed -/

/-- The equity in the state `m`, as the program adds it, and the quote that is free above the reserve `reserve`. -/
def equityOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := capitalOf m (a 4) + marginOf m a
def quoteOf (m : SvmState) (a : UInt64 → UInt64) (reserve : UInt64) : UInt64 :=
  availableQuote (capitalOf m (a 4)) (equityOf m a) (initialOf m a) reserve

/-- What is left of the equity at the look, which is `drop` below the mark. -/
def worthOf (m : SvmState) (a : UInt64 → UInt64) (drop : UInt64) : UInt64 := less (equityOf m a) drop

/-- The payment and the shares that are burned, against the values in the state `g.values`; `profit` is the pending profit and
    `reserve` the reserve that the program computes there, and `drop` the loss from the mark to the look (`Traced.look`). -/
structure Worth (s : SvmState) (arr : UInt64) (g : Plan) (profit reserve drop : UInt64) : Prop where
  read : Pending s g.values (arr + 8) profit
  reserved : Reserved s g.values (arr + 8) reserve
  /-- The refresh and the fee settlement leave the supply. -/
  shares : supplyOf g.values (role s arr) = supplyOf s (role s arr)
  equityFits : (capitalOf g.values (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat < 2 ^ 64
  decided : Decided (askedFor s arr) (s.readU64 (role s arr 13 + 88 + Req.minOut)) (s.readU64 (role s arr 13 + 88 + Req.maxForfeit))
    (flagsOf s arr) (supplyOf g.values (role s arr)) (equityOf g.values (role s arr)) (worthOf g.values (role s arr) drop) profit
    (quoteOf g.values (role s arr) reserve) g.out
  /-- The payment stays owed as a whole or not at all, and so do the shares that are not burned. -/
  whole : g.out.owed = 0 ∨ g.out.owed = g.out.pay
  wholeLeft : g.out.left = 0 ∨ g.out.left = askedFor s arr - g.out.burned
  least : g.out.pay ≤ capitalOf g.values (role s arr 4)

/-- The shares that go back to the owner's share account in an accepted redemption. -/
def backOf (s : SvmState) (arr : UInt64) (g : Plan) : UInt64 := askedFor s arr - g.out.burned - g.out.left

/-- What an accepted redemption leaves, from the entry `s` to the exit `t`. The balance in `gain` is a 64-bit word, which wraps. -/
structure Executed (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) (g : Plan) : Prop where
  /-- The supply falls by the burned shares, as a 64-bit word. -/
  supply : supplyOf t (role s arr) = supplyOf s (role s arr) - g.out.burned
  capital : (capitalOf t (role s arr 4)).toNat + g.out.pay.toNat = (capitalOf g.values (role s arr 4)).toNat
  /-- The payment goes to the owner's quote account only if that account could take it at the entry, and shares go to the owner's
      share account only if that one could. -/
  usable : g.out.owed ≠ g.out.pay → Usable s (role s arr 15) (readPubkey s (role s arr 10 + 8)) (readPubkey s (role s arr 14 + 8))
  usableLeft : g.out.left ≠ askedFor s arr - g.out.burned → Usable s (role s arr 16) (readPubkey s (role s arr 2 + 8))
    (readPubkey s (role s arr 14 + 8))
  gain : held t (role s arr (paidTo g.out.owed g.out.pay)) = held s (role s arr (paidTo g.out.owed g.out.pay)) + g.out.pay
  pending : (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat + (askedFor s arr).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat
  owes : (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat + g.out.owed.toNat
  owesShares : (t.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat + g.out.left.toNat
  /-- The other words of the first 4,104 bytes of the pool, except the three that the fee settlement books. -/
  words : ∀ q : UInt64, Calm q → (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat) →
    t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)
  /-- The request is closed if nothing stays owed. Otherwise it is a receipt for what is owed, and the rest is as it was. -/
  closed : g.out.owed = 0 ∧ g.out.left = 0 → ClosedRequest t (role s arr 13)
  receipt : ¬ (g.out.owed = 0 ∧ g.out.left = 0) → t.readU8 (role s arr 13 + 88 + Req.state) = 3 ∧
    t.readU64 (role s arr 13 + 88 + Req.owedQuote) = g.out.owed ∧ t.readU64 (role s arr 13 + 88 + Req.owedShares) = g.out.left ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (role s arr 13 + 88 + q) = s.readU8
      (role s arr 13 + 88 + q)
  /-- Every account beside the 19 keeps the bytes `Inside` it. If the instruction names it, its key must be none of the listed
      ones; the owner's share account is among them only if shares go back. -/
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 19 → Beside room (role s arr i) x) →
    ((∃ i : UInt64, i.toNat < 19 ∧ x = role s arr i) → ∀ j ∈ [1, 2, 3, 4, 7, 9, 13, 18, paidTo g.out.owed g.out.pay],
      readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) →
    (backOf s arr g ≠ 0 → (∃ i : UInt64, i.toNat < 19 ∧ x = role s arr i) →
      readPubkey s (x + 8) ≠ readPubkey s (role s arr 16 + 8)) →
    Same x s t
  /-- The pool keeps its owner and its length. -/
  head : Heading (role s arr 1) s t

/-! ### The refresh and the fee settlement -/

section
variable {room : UInt64 → Nat} {s a r m z t : SvmState} {arr way : UInt64} {later reward lp buffer : UInt64}

/-- What the 19 accounts have kept in a later state `m`, against `b`: the entry with the words that the fee settlement books. -/
structure Kept (room : UInt64 → Nat) (s b m : SvmState) (arr : UInt64) : Prop where
  setting : settingOf m = settingOf s
  housed : Housed room (Roles s arr) m
  names : ∀ x, Roles s arr x → readPubkey m (x + 8) = readPubkey s (x + 8)
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 19 → Beside room (role s arr i) x) →
    (Roles s arr x → ∀ j ∈ [(3 : UInt64), 4, 7, 9], readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) → Same x b m

theorem kept_fees {k : Nat} (i : Input s arr 19) (f : Front room s arr) (us : Uses k s a) (hs : settingOf a = settingOf s) (o :
    Opened (arr + 8) a r)
    (fe : Fees (arr + 8) r m later reward lp buffer) : Kept room s (afterFees s (role s arr 1) ⟨later, reward, lp, buffer⟩) m arr :=
      by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have housed : Housed room (Roles s arr) s := housed_slots i f.spaced f.lens
  have big : 12 < 19 := by decide
  have slota (j : UInt64) (l : j.toNat < 12) : acct a (arr + 8) j = role s arr (j + 1) := (acct_role a arr j).trans
    (i.same us.ran _ (LpFigures.in_block big l))
  have slotr (j : UInt64) (l : j.toNat < 12) : acct r (arr + 8) j = role s arr (j + 1) := (acct_role r arr j).trans
    (i.same (us.ran.trans o.ran) _ (LpFigures.in_block big l))
  have narrow {j : UInt64} {ks ls : List UInt64} (k : KeyApart s arr j ks) (l : ∀ j ∈ ls, j ∈ ks) : KeyApart s arr j ls :=
    fun a b => k a (l a b)
  have first : Keeps room (Roles s arr) (Among s arr [3, 4, 7, 9]) s s r := by
    have low : Lets room (Roles s arr) (fun _ => False) s a := Lets.uses housed us hs top
    refine Keeps.lets (Keeps.start low fun _ no => no.elim) (o.lets room (Roles s arr) low.housed fun j mj =>
      ⟨j + 1, LpFigures.in_block big (used_small j mj), slota j (used_small j mj)⟩) ?_ ?_
    · rintro y (rfl | rfl) <;> rw [slota _ (by decide)]
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
    · rintro y (rfl | rfl) <;> rw [slota _ (by decide)] <;> exact ⟨_, by decide, rfl⟩
  have pool := LpFigures.keeps_named first i f.spaced (j := 1) (by decide) (narrow f.pool (by simp))
  have k := LpFigures.keeps_fees (g := ⟨later, reward, lp, buffer⟩) big i f.spaced first slotr pool (narrow f.pool (by
    simp)) f.market (narrow f.portfolio (by simp))
    (LpFigures.Among.of fun _ h => h) fe
  refine ⟨k.setting, k.housed, k.names, fun x ax bx keys => k.spares x ax (by rintro _ ⟨j, l, rfl⟩; exact bx j l) fun m => ?_⟩
  rintro _ ⟨j, mj, rfl⟩
  exact keys m j mj

/-- Steps that write below the accounts only. -/
theorem Kept.low {b : SvmState} (h : Kept room s b m arr) (e : settingOf z = settingOf m) (mem : ∀ y : UInt64, ACC_MEM_LO.toNat ≤
    y.toNat → z.mem y = m.mem y) : Kept room s b z arr :=
  ⟨e.trans h.setting, h.housed.low e mem, fun x hx => (address_same (h.housed.accounts x hx) fun y ry =>
    mem y (by have := (h.housed.accounts x hx).1; have := ry.1; omega)).trans (h.names x hx),
    fun x ax bx keys y my => (mem y (by have := ax.1; have := my.1; omega)).trans (h.spares x ax bx keys y my)⟩

end

/-! ### The result -/

section
variable {room : UInt64 → Nat} {s z t : SvmState} {arr way v : UInt64} {g : Plan}

theorem fee_words (p : Account (role s arr 1)) (h : Kept room s (afterFees s (role s arr 1)
    ⟨g.later, g.reward, g.lp, g.buffer⟩) z arr) (f : Front room s arr) {q : UInt64} (c : Calm q) :
    z.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q) :=
  ((h.spares _ p (fun i l => f.spaced i 1 l (by decide)) fun _ j mj => f.pool j (by revert j; simp)).word p c.1).trans
    (afterFees_word s _ p c)

/-- From the state `z` in which the redemption begins back to the entry. -/
theorem executed_of (e : Start room s arr way) (k : Kept room s (afterFees s (role s arr 1)
    ⟨g.later, g.reward, g.lp, g.buffer⟩) z arr)
    (slots : ∀ i : UInt64, i.toNat < 19 → role z arr i = role s arr i) (same : ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat →
      z.mem y = g.values.mem y)
    (total : z.readU64 (v + PoolVal.total) = supplyOf g.values (role s arr)) (free : z.readU64 (v + PoolVal.capital) =
      capitalOf g.values (role s arr 4))
    (en : Entry z arr way v) (c : Granted z arr v g.out.pay g.out.burned g.out.owed g.out.left)
    (st : ∃ u y w x, Stages z t arr v g.out.pay g.out.burned g.out.owed g.out.left u y w x)
    (payee : Payee s arr (paidTo g.out.owed g.out.pay)) (taker : backOf s arr g ≠ 0 → Taker s arr (paidTo g.out.owed g.out.pay)) :
    Executed room s t arr g := by
  have f := e.front
  have a (j : UInt64) (l : j.toNat < 19) : Account (role s arr j) := e.input.acc j l
  have p1 := a 1 (by decide)
  have hd : (paidTo g.out.owed g.out.pay).toNat < 19 := by unfold paidTo; split <;> decide
  have nm (j : UInt64) (l : j.toNat < 19) : readPubkey z (role s arr j + 8) = readPubkey s (role s arr j + 8) := k.names _ ⟨j, l,
    rfl⟩
  have key {j : UInt64} {ks ls : List UInt64} (l : j.toNat < 19) (h : KeyApart s arr j ks) (sub : ∀ i ∈ ls, i ∈ ks ∧ i.toNat < 19) :
    KeyApart z arr j ls := fun i mi => by
    have q := h i (sub i mi).1
    change readPubkey z (role z arr j + 8) ≠ readPubkey z (role z arr i + 8)
    rw [slots j l, slots i (sub i mi).2, nm j l, nm i (sub i mi).2]; exact q
  have flip {j i : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (m : i ∈ ks) : KeyApart s arr i [j] := fun q mq => by
    rw [List.mem_singleton] at mq; subst mq; exact (h i m).symm
  have plus' {j : UInt64} {ks ls : List UInt64} (h1 : KeyApart s arr j ks) (h2 : KeyApart s arr j ls) : KeyApart s arr j
    (ks ++ ls) := fun i m => (List.mem_append.mp m).elim (h1 i) (h2 i)
  have lens : Lengths room z arr 19 := fun i l => by
    have q := k.housed.sized _ ⟨i, l, rfl⟩
    change Sized room z (role z arr i); rw [slots i l]; exact q
  have hd' := hd
  have beside (j : UInt64) (l : j.toNat < 19) : ∀ i : UInt64, i.toNat < 19 → Beside room (role s arr i) (role s arr j) :=
    fun i l' => f.spaced i j l' l
  -- accounts that the refresh and the fee settlement leave alone
  have stay {j : UInt64} (l : j.toNat < 19) (h : KeyApart s arr j [3, 4, 7, 9]) (n : role s arr j ≠ role s arr 1) :
    Same (role s arr j) s z :=
    Same.trans (fun y my => afterFees_far s _ p1 (inside_far (e.input.apart 1 j (by decide) l) n my)) (k.spares _ (a j l)
      (beside j l) fun _ => h)
  have ne {j i : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (m : i ∈ ks) : role s arr j ≠ role s arr i := fun q =>
    h i m (congrArg (fun x => readPubkey s (x + 8)) q)
  have req : Same (role s arr 13) s z := stay (by decide) (fun i m => f.request i (by revert i; simp)) (ne f.pool (by simp)).symm
  have mint : Same (role s arr 2) s z := stay (by decide) (fun i m => f.mint i (by revert i; simp)) (ne f.pool (by simp)).symm
  have dst : Same (role s arr (paidTo g.out.owed g.out.pay)) s z := stay hd (fun i m => payee i (by revert i; simp))
    (ne payee (by simp))
  have r1 := slots 1 (by decide); have r2 := slots 2 (by decide); have r4 := slots 4 (by decide); have r14 :=
    slots 13 (by decide); have rd := slots _ hd
  have amount : askedFor z arr = askedFor s arr := by
    unfold askedFor; rw [r14]; exact req.word (a 13 (by decide)) (by decide)
  have lay : Layout room z arr (paidTo g.out.owed g.out.pay) (askedFor z arr - g.out.burned - g.out.left) := by
    refine ⟨fun i j l l' => ?_, key (by decide) (plus' f.pool (flip payee (i := 1) (by simp))) ?_, key (by decide)
      (plus' f.mint (flip payee (i := 2) (by simp))) ?_,
      key (by decide) f.portfolio ?_, key (by decide) (plus' f.request (flip payee (i := 13) (by simp))) ?_, key hd payee ?_,
      fun n => key (by decide) (taker (by unfold backOf; rw [← amount]; exact n)) ?_⟩
    · change CallFrame.Beside room (role z arr i) (role z arr j); rw [slots i l, slots j l']; exact f.spaced i j l l'
    all_goals simp [hd']
  obtain ⟨u, y, w, x, st⟩ := st
  have R := redeemed_of en st lens lay
  have word {q : UInt64} (cq : Calm q) := fee_words p1 k f cq
  have sup : supplyOf z (role s arr) = supplyOf s (role s arr) := mint.word (a 2 (by decide)) (o := mintSupply) (by decide)
  have acc64 {j o : UInt64} (l : j.toNat < 19) (lo' : o.toNat ≤ 4096) : z.readU64 (role s arr j + 88 + o) = g.values.readU64
    (role s arr j + 88 + o) := by
    have h := field_high (a j l) lo'
    exact read64_same (Nat.le_of_lt h.2) fun y l1 _ => same y (by omega)
  have counts := R.counts c
  rw [r1, amount] at counts
  rw [word (by unfold Calm; decide), word (by unfold Calm; decide), word (by unfold Calm; decide)] at counts
  refine ⟨?_, ?_, fun n => ?_, fun n => ?_, ?_, counts.1, counts.2.1, counts.2.2, fun q cq g1 => ?_, fun n => ?_, fun n => ?_,
    fun x ax bx keys keys' => ?_, ?_⟩
  · have q := R.supply
    rw [r2, total, show supplyOf g.values (role s arr) = supplyOf z (role s arr) from (acc64 (j := 2) (by decide) (by
      decide)).symm, sup] at q
    exact q
  · by_cases n : g.out.pay = 0
    · have q := R.idle n
      rw [r4] at q
      rw [q, n, show capitalOf z (role s arr 4) = capitalOf g.values (role s arr 4) from acc64 (j := 4) (by decide) (by decide)]
      rfl
    · have q := R.capital n
      have l := c.least
      rw [r4, free] at q
      rw [free] at l
      have l' := UInt64.le_iff_toNat_le.mp l
      rw [q, UInt64.toNat_sub_of_le _ _ l]
      omega
  · have q := c.usable n
    rw [slots 15 (by decide), slots 10 (by decide), slots 14 (by decide), nm 10 (by decide), nm 14 (by decide)] at q
    have h : paidTo g.out.owed g.out.pay = 15 := ite_eq_right n
    rw [h] at dst
    exact LpAccounts.usable_moved q (fun y my => (dst y my).symm) (a 15 (by decide))
  · have some' : backOf s arr g ≠ 0 := fun h => n (by
      unfold backOf at h
      rcases c.wholeLeft with q | q
      · rw [q, UInt64.sub_zero] at h; rw [q, h]
      · rw [amount] at q; exact q)
    have t17 := taker some'
    have q := c.usableLeft (by rw [amount]; exact n)
    rw [slots 16 (by decide), slots 2 (by decide), slots 14 (by decide), nm 2 (by decide), nm 14 (by decide)] at q
    exact LpAccounts.usable_moved q (fun y my => (stay (j := 16) (by decide) (fun i m => t17 i (by revert i; simp)) (ne t17 (by
      simp)) y my).symm) (a 16 (by decide))
  · have q := R.gain
    rw [rd] at q
    rw [q, show held z (role s arr (paidTo g.out.owed g.out.pay)) = held s (role s arr (paidTo g.out.owed g.out.pay)) from dst.word
      (a _ hd) (o := tokenAmount) (by decide)]
  · have q' := R.words q cq.1 g1
    rw [r1] at q'
    exact q'.trans (word cq)
  · have q := R.closed n
    rwa [r14] at q
  · have q := R.receipt n
    rw [r14] at q
    exact ⟨q.1, q.2.1, q.2.2.1, fun o l n1 n2 => (q.2.2.2 o l n1 n2).trans (LpAccounts.byte_at req (a 13 (by decide)) l)⟩
  · have no1 : x ≠ role s arr 1 := fun q => keys ⟨1, by decide, q⟩ 1 (by simp) (by rw [q])
    have k1 := k.spares x ax bx fun m j mj => keys m j (by revert j; simp +contextual)
    have k0 : Same x s (afterFees s (role s arr 1) ⟨g.later, g.reward, g.lp, g.buffer⟩) := fun y my =>
      afterFees_far s _ p1 (inside_far (bx 1 (by decide)).1 no1 my)
    refine (k0.trans k1).trans (R.spares x ax (fun i l => by rw [slots i l]; exact bx i l) ?_ fun n => ?_)
    · rintro ⟨i, l, q⟩ j mj
      rw [slots i l] at q
      have lj : j.toNat < 19 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
        rcases mj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hd | decide
      rw [slots j lj, nm j lj, k.names x ⟨i, l, q⟩]
      refine keys ⟨i, l, q⟩ j ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj ⊢
      rcases mj with h | h | h | h | h | h | h <;> simp [h]
    · rintro ⟨i, l, q⟩
      rw [slots i l] at q
      rw [slots 16 (by decide), nm 16 (by decide), k.names x ⟨i, l, q⟩]
      exact keys' (by unfold backOf; rw [← amount]; exact n) ⟨i, l, q⟩
  · have q := R.head
    rw [r1] at q
    refine Heading.trans (fun b l r _ => ?_) ((heading_of
      (k.spares _ p1 (fun i l => f.spaced i 1 l (by decide)) fun _ j mj => f.pool j (by
      revert j; simp))).trans q)
    exact afterFees_far s _ p1 (.inl (by omega))
end

section
variable {room : UInt64 → Nat} {s z t : SvmState} {arr way owed : UInt64} {f : FeePlan}

/-- From the state `z` in which a return begins back to the entry. -/
theorem reverted_of (e : Start room s arr way) (k : Kept room s (afterFees s (role s arr 1) f) z arr) (slots : ∀ i : UInt64, i.toNat < 19 → role z arr i = role s arr i)
    (h : ∃ d y, Returning z t arr owed d y) (taker : owed ≠ askedFor s arr → KeyApart s arr 16 [1, 3, 4, 7, 9, 13]) :
    Returned room s t arr owed Calm [3, 4, 7, 9] := by
  have q := e.front
  have a (j : UInt64) (l : j.toNat < 19) : Account (role s arr j) := e.input.acc j l
  have p1 := a 1 (by decide); have p14 := a 13 (by decide)
  have nm (j : UInt64) (l : j.toNat < 19) : readPubkey z (role s arr j + 8) = readPubkey s (role s arr j + 8) := k.names _ ⟨j, l,
    rfl⟩
  have ne {j i : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (m : i ∈ ks) : role s arr j ≠ role s arr i := fun q =>
    h i m (congrArg (fun x => readPubkey s (x + 8)) q)
  have key {j i : UInt64} (l : j.toNat < 19) (l' : i.toNat < 19) (h : readPubkey s (role s arr j + 8) ≠ readPubkey s
      (role s arr i + 8)) : readPubkey z (role z arr j + 8) ≠ readPubkey z (role z arr i + 8) := by
    rw [slots j l, slots i l', nm j l, nm i l']; exact h
  have stay {j : UInt64} (l : j.toNat < 19) (h : KeyApart s arr j [3, 4, 7, 9]) (n : role s arr j ≠ role s arr 1) :
    Same (role s arr j) s z :=
    Same.trans (fun y my => afterFees_far s _ p1 (inside_far (e.input.apart 1 j (by decide) l) n my)) (k.spares _ (a j l)
      (fun i l' => q.spaced i j l' l) fun _ => h)
  have req : Same (role s arr 13) s z := stay (by decide) (fun i m => q.request i (by revert i; simp)) (ne q.pool (by simp)).symm
  have r1 := slots 1 (by decide); have r14 := slots 13 (by decide)
  have amount : askedFor z arr = askedFor s arr := by unfold askedFor; rw [r14]; exact req.word p14 (by decide)
  have word {o : UInt64} (c : Calm o) : z.readU64 (role s arr 1 + 88 + o) = s.readU64 (role s arr 1 + 88 + o) :=
    ((k.spares _ p1 (fun i l => q.spaced i 1 l (by decide)) fun _ j mj => q.pool j (by revert j; simp)).word p1 c.1).trans
      (afterFees_word s _ p1 c)
  obtain ⟨d, y, h⟩ := h
  have roles (x : UInt64) : Roles z arr x ↔ Roles s arr x := by
    constructor <;> rintro ⟨i, l, m⟩ <;> exact ⟨i, l, by first | exact m.trans (slots i l) | exact m.trans (slots i l).symm⟩
  have same : Roles z arr = Roles s arr := funext fun x => propext (roles x)
  have R := returned_of h (by rw [same]; exact k.housed)
    (by rw [r14, LpAccounts.byte_at req p14 (by decide)]; exact e.pending)
    (by rw [r14, r1]; exact (ne q.pool (by simp)).symm)
    (fun n i mi => by
      have t17 := taker (by rw [amount] at n; exact n)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
      rcases mi with rfl | rfl
      · exact key (by decide) (by decide) (t17 1 (by simp))
      · exact key (by decide) (by decide) (t17 13 (by simp)))
    (fun i mi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
      rcases mi with rfl | rfl
      · exact key (by decide) (by decide) (q.pool 18 (by simp)).symm
      · exact key (by decide) (by decide) (q.request 18 (by simp)).symm)
  have w := R.whole; have u := R.usable; have p := R.pending; have o := R.owes; have c := R.closed; have g := R.receipt
  rw [amount] at w u p
  rw [r1, word (by unfold Calm; decide)] at p o
  rw [r14] at c g
  refine ⟨w, fun n => ?_, p, o, fun o co g1 g2 => ?_, c, fun n => ?_, fun x ax bx x1 x14 ks keys => ?_, ?_⟩
  · have v := u n
    rw [slots 16 (by decide), slots 2 (by decide), slots 14 (by decide), nm 2 (by decide), nm 14 (by decide)] at v
    have t17 := taker n
    exact LpAccounts.usable_moved v (fun y my => (stay (j := 16) (by decide) (fun i m => t17 i (by revert i; simp)) (ne t17 (by
      simp)) y my).symm) (a 16 (by decide))
  · have v := R.words o co.1 g1 g2
    rw [r1] at v
    exact v.trans (word co)
  · obtain ⟨g1, g2, g3, g4⟩ := g n
    exact ⟨g1, g2, g3, fun o l n1 n2 => (g4 o l n1 n2).trans (LpAccounts.byte_at req p14 l)⟩
  · have k0 : Same x s (afterFees s (role s arr 1) f) := fun y my => afterFees_far s _ p1 (inside_far (bx 1 (by decide)).1 x1 my)
    refine (k0.trans (k.spares x ax bx ks)).trans (R.spares x ax (fun i l => by rw [slots i l]; exact bx i l) (by
      rw [r1]; exact x1) (by rw [r14]; exact x14) (fun _ _ no => nomatch no) fun n m j mj => ?_)
    have m' := (roles x).mp m
    have lj : j.toNat < 19 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj; rcases mj with rfl | rfl <;> decide
    rw [slots j lj, nm j lj, k.names x m']
    exact keys (by rw [amount] at n; exact n) m' j mj
  · have v := R.head
    rw [r1] at v
    refine Heading.trans (fun b l r _ => ?_) ((heading_of
      (k.spares _ p1 (fun i l => q.spaced i 1 l (by decide)) fun _ j mj => q.pool j (by
      revert j; simp))).trans v)
    exact afterFees_far s _ p1 (.inl (by omega))
end

/-! ### The run -/

/-- What an accepted run has done under the plan `g`, with the pending profit `profit`, the reserve `reserve` and the
    drop `drop` up to the look. -/
def Result (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) (g : Plan) (profit reserve drop : UInt64) : Prop :=
  g.out.returned = true ∧ (g.out.left = 0 ∨ g.out.left = askedFor s arr) ∧
      ((g.out.left ≠ askedFor s arr → KeyApart s arr 16 [1, 3, 4, 7, 9, 13]) →
        Returned room s t arr g.out.left Calm [3, 4, 7, 9]) ∨
    g.out.returned = false ∧ Worth s arr g profit reserve drop ∧ (Payee s arr (paidTo g.out.owed g.out.pay) →
      (backOf s arr g ≠ 0 → Taker s arr (paidTo g.out.owed g.out.pay)) → Executed room s t arr g)

/-- **The execution of a request to redeem.** Under the premises of `Start`, whether it fails or not, it makes the orders of
    `execution` in this sequence and no other; a run that fails may stop early. An accepted run is `Traced`: the plan has the
    state in which this run read its values, and the outcome computed from them. It has either taken the return branch and left
    what `Returned` says, or burned and paid what `Worth` says for those values, and left what `Executed` says. Both need the keys
    of the owner's share account if shares are sent, `Executed` also that the account that is paid is a `Payee`. -/
theorem execution_orders {room : UInt64 → Nat} {arr way clock : UInt64} {s : SvmState} (e : Start room s arr way) :
    ∃ g : Plan, Runs (execution (acct s (arr + 8)) (role s arr) (askedFor s arr) g)
      (fun t => ∃ v z reserve, Traced s t arr way clock g v z ∧ Result room s t arr g (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)))
      (executePriced arr way (role s arr 13 + 88) clock) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := e.input; have f := e.front; have stack := e.stack
  have h1 := i.low; have h2 := i.high; have h3 := e.party.low; have h4 := e.party.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have ac (j : UInt64) (l : j.toNat < 19) : Account (role s arr j) := i.acc j l
  haveI : Nonempty Outcome := ⟨⟨true, 0, 0, 0, 0⟩⟩
  haveI : Nonempty Plan := ⟨⟨0, 0, 0, 0, 0, 0, ⟨true, 0, 0, 0, 0⟩, s⟩⟩
  unfold executePriced
  refine Runs.pass fun v a al => Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 =>
    Runs.pass fun _ _ l5 => Runs.pass fun _ _ l6 =>
    Runs.pass fun _ _ l7 => Runs.pass fun _ _ l8 => ?_
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.priced.toNat = 72 := rfl
  have hs := setting_ok al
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
  have a14 := (near (s := s) (ac 13 (by decide)) top).2
  have kinda : ¬ (a.readU8 (role s arr 13 + 88 + Req.kind) == 0) = true := by rw [us.byte a14 (by decide)]; simpa using e.kind
  have some' : (a.readU8 (role s arr 13 + 88 + Req.kind) != 0) = true := by simpa [bne] using kinda
  rw [ite_eq_left some']
  refine Runs.pass fun _ _ l9 => ?_
  obtain rfl := (reads l9).symm
  rw [ite_eq_right kinda, ite_eq_right kinda]
  have qa := us.room; have qa' := us.low
  have bs := block_of i (by decide)
  have sa (j : UInt64) (l : j.toNat < 12) : acct a (arr + 8) j = acct s (arr + 8) j := bs.same us.ran l
  have named (j : UInt64) (l : j.toNat < 12) : acct s (arr + 8) j = role s arr (j + 1) := acct_role s arr j
  obtain ⟨place, open'⟩ := refreshPool_runs (bs.keep us.ran) (by omega)
  rw [opening_same sa] at open'
  suffices ∃ g : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Outcome × SvmState,
      Runs (opening (acct s (arr + 8)) 0 place ++ (fees (acct s (arr + 8)) g.1 g.2.1 g.2.2.1 g.2.2.2.1 ++
        if g.2.2.2.2.2.1.returned then giving (role s arr) (askedFor s arr - g.2.2.2.2.2.1.left)
        else redemption (acct s (arr + 8)) (role s arr) g.2.2.2.2.1 g.2.2.2.2.2.1.burned
          (askedFor s arr - g.2.2.2.2.2.1.burned - g.2.2.2.2.2.1.left) g.2.2.2.2.2.1.pay g.2.2.2.2.2.1.owed))
      (fun t => ∃ v z reserve, Traced s t arr way clock ⟨place, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1,
          g.2.2.2.2.2.2⟩ v z ∧ Result room s t arr ⟨place, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1,
          g.2.2.2.2.2.2⟩ (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)))
      (do
        refreshPool (arr + 8) 0
        settleFees (arr + 8) (← dataAt arr 1)
        readPriced (arr + 8) v clock
        checkNear arr (role s arr 13 + 88) v (a.readU8 (role s arr 13 + 88 + Req.kind))
        if (a.readU8 (role s arr 13 + 88 + Req.kind) == 0) = true then executeDeposit arr way (role s arr 13 + 88) v
        else executeRedemption arr way (role s arr 13 + 88) v) a by
    obtain ⟨g, k⟩ := this
    refine ⟨⟨place, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, g.2.2.2.2.2.2⟩, ?_⟩
    unfold execution
    rw [List.append_assoc]
    exact k
  haveI : Nonempty (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Outcome × SvmState) := ⟨0, 0, 0, 0, 0, ⟨true, 0, 0, 0, 0⟩, s⟩
  refine Runs.pick open'.1 fun x1 r er => ?_
  have o := open'.2 _ _ er
  have rr := us.ran.trans o.ran
  have qr := rr.room; have qr' := rr.low
  have sr (j : UInt64) (l : j.toNat < 12) : acct r (arr + 8) j = acct s (arr + 8) j := bs.same rr l
  refine Runs.pass fun _ _ la => ?_
  obtain ⟨rfl, q⟩ := LpRuns.dataAt_ok la
  obtain rfl := q.symm
  obtain ⟨later, reward, lp, buffer, fr⟩ := fees_runs (bs.keep rr) (by omega)
  rw [fees_same sr, acct_role] at fr
  suffices ∃ g : UInt64 × Outcome × SvmState,
      Runs (fees (acct s (arr + 8)) later reward lp buffer ++
        if g.2.1.returned then giving (role s arr) (askedFor s arr - g.2.1.left)
        else redemption (acct s (arr + 8)) (role s arr) g.1 g.2.1.burned (askedFor s arr - g.2.1.burned - g.2.1.left) g.2.1.pay
          g.2.1.owed)
      (fun t => ∃ v z reserve, Traced s t arr way clock ⟨place, later, reward, lp, buffer, g.1, g.2.1, g.2.2⟩ v z ∧
        Result room s t arr ⟨place, later, reward, lp, buffer, g.1, g.2.1, g.2.2⟩ (z.readU64 (v + PoolVal.profit)) reserve (z.readU64 (v + PoolVal.drop)))
      (do
        settleFees (arr + 8) (AccountView.dataPtr (r.readU64 (arr + 8 * 1)))
        readPriced (arr + 8) v clock
        checkNear arr (role s arr 13 + 88) v (a.readU8 (role s arr 13 + 88 + Req.kind))
        if (a.readU8 (role s arr 13 + 88 + Req.kind) == 0) = true then executeDeposit arr way (role s arr 13 + 88) v
        else executeRedemption arr way (role s arr 13 + 88) v) r by
    obtain ⟨g, k⟩ := this
    exact ⟨⟨later, reward, lp, buffer, g.1, g.2.1, g.2.2⟩, k⟩
  haveI : Nonempty (UInt64 × Outcome × SvmState) := ⟨0, ⟨true, 0, 0, 0, 0⟩, s⟩
  refine Runs.pick fr.1 fun x2 m em => ?_
  have reach : valued arr (role s arr 13 + 88) clock s = .ok (v, s.readU8 (role s arr 13 + 88 + Req.kind)) m := by
    unfold valued
    refine bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, l1, bind_ok.mpr ⟨_, _, l2, bind_ok.mpr ⟨_, _, l3, bind_ok.mpr ⟨_, _, l4,
      bind_ok.mpr ⟨_, _, l5, bind_ok.mpr ⟨_, _, l6, bind_ok.mpr ⟨_, _, l7, bind_ok.mpr ⟨_, _, l8, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rw [ite_eq_left some']
    refine bind_ok.mpr ⟨_, _, l9, ?_⟩
    rw [ite_eq_right kinda, ite_eq_right kinda]
    refine bind_ok.mpr ⟨_, _, er, bind_ok.mpr ⟨_, _, la, bind_ok.mpr ⟨_, _, em, pure_ok.mpr ⟨?_, rfl⟩⟩⟩⟩
    rw [us.byte a14 (by decide)]
  have fe := fr.2 _ _ em
  have rm : Ran 4096 s m := by
    rcases fe with ⟨-, rfl⟩ | ⟨-, -, -, c, -⟩
    · exact Ran.wide rr (by decide)
    · exact wide_trans rr c.ran (by decide)
  have qm := rm.room; have qm' := rm.low
  have qv := congrArg UInt64.toNat sv; have qo := o.ran.low
  have qs : m.stackSp.toNat ≤ r.stackSp.toNat := by
    rcases fe with ⟨-, rfl⟩ | ⟨-, -, -, c, -⟩
    · exact Nat.le_refl _
    · exact c.ran.low
  have kept := kept_fees i f us hs o fe
  refine Runs.pass fun _ z rv => ?_
  refine Runs.pass fun _ _ nr => ?_
  obtain rfl := (reads nr).symm
  rw [ite_eq_right kinda]
  have sm (j : UInt64) (l : j.toNat < 12) : acct m (arr + 8) j = role s arr (j + 1) := (bs.same rm l).trans (named j l)
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  obtain ⟨V, look, -⟩ := priced_values_ok rv (by omega) (by rw [sm _ (by decide)]; exact ac 4 (by decide))
    (by rw [sm _ (by decide)]; exact ac 5 (by decide)) (by omega) (by omega)
  have wv := V.wrote
  have vc := V.capital; have ve := V.equity; have vt := V.total; have fitE := V.equityFits
  obtain ⟨w', reserve, wm', wp', va⟩ := V.available
  obtain ⟨w, wm, wp⟩ := V.profit
  unfold capitalOf at vc ve va fitE
  simp only [sm Blk.portfolio (by decide), sm Blk.shareMint (by decide)] at vc ve vt va fitE
  rw [show Blk.portfolio + 1 = 4 from rfl] at vc ve va fitE
  rw [show Blk.shareMint + 1 = 2 from rfl] at vt
  have hz := setting_ok rv
  have low (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : z.mem y = m.mem y := wv.mem y (.inr (by omega))
  have keptz := kept.low hz low
  have spz := congrArg UInt64.toNat wv.sp
  have rz : Ran 4096 s z := ⟨fun y l l' => (wv.mem y (.inr (by omega))).trans (rm.mem y l l'), by omega, by omega⟩
  have slotz (j : UInt64) (l : j.toNat < 19) : role z arr j = role s arr j := i.same rz j l
  have ne {j k : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (mk : k ∈ ks) : role s arr j ≠ role s arr k := fun q =>
    h k mk (congrArg (fun x => readPubkey s (x + 8)) q)
  have p1 := ac 1 (by decide)
  have req : Same (role s arr 13) s z := Same.trans (fun y my => afterFees_far s _ p1 (inside_far (i.apart 1 13 (by decide) (by
    decide)) (ne f.pool (by simp)).symm my))
    (keptz.spares _ (ac 13 (by decide)) (fun j l => f.spaced j 13 l (by decide)) fun _ j mj => f.request j (by revert j; simp))
  have way0 : (z.readU64 way = s.readU64 way) := rz.r64 (by omega) (by omega)
  have wayz (o : UInt64) (l : o.toNat ≤ 32) : z.readU64 (way + o) = s.readU64 (way + o) := by
    have : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact rz.r64 (by omega) (by omega)
  have en : Entry z arr way v := by
    refine ⟨i.keep rz, ⟨by omega, h4, ?_, ?_, ?_, ?_⟩, ⟨by omega, by omega⟩, by omega, ?_, ?_, ?_⟩
    · rw [way0, slotz 11 (by decide)]; exact e.party.token
    · rw [wayz _ (by decide), slotz 1 (by decide)]; exact e.party.pool
    · rw [wayz _ (by decide), slotz 14 (by decide)]; exact e.party.owner
    · rw [wayz _ (by decide), slotz 13 (by decide)]; exact e.party.request
    · rw [slotz 13 (by decide), LpAccounts.byte_at req (ac 13 (by decide)) (by decide)]; exact e.kind
    · rw [slotz 13 (by decide), LpAccounts.byte_at req (ac 13 (by decide)) (by decide)]; exact e.pending
    · rw [slotz 13 (by decide), slotz 1 (by decide)]; exact (ne f.pool (by simp)).symm
  have r64 (o : UInt64) (l : o.toNat ≤ 4096) : z.readU64 (role s arr 13 + 88 + o) = s.readU64 (role s arr 13 + 88 + o) :=
    req.word (ac 13 (by decide)) l
  have rfl' : z.readU8 (role s arr 13 + 88 + Req.flags) = s.readU8 (role s arr 13 + 88 + Req.flags) := LpAccounts.byte_at req
    (ac 13 (by decide)) (by decide)
  have amount : askedFor z arr = askedFor s arr := by unfold askedFor; rw [slotz 13 (by decide)]; exact r64 _ (by decide)
  obtain ⟨out, h⟩ := execute_runs en
  have acz (j : UInt64) (l : j.toNat < 12) : acct z (arr + 8) j = acct s (arr + 8) j := bs.same rz l
  have giv : giving (role z arr) = giving (role s arr) := by
    funext x; unfold giving
    rw [slotz 11 (by decide), slotz 18 (by decide), slotz 2 (by decide), slotz 16 (by decide), slotz 1 (by decide)]
  have red (x b y p o : UInt64) : redemption (acct z (arr + 8)) (role z arr) x b y p o = redemption (acct s (arr + 8))
    (role s arr) x b y p o := by
    unfold redemption
    rw [burns_same acz, giv, slotz 18 (by decide), slotz _ (by unfold paidTo; split <;> decide), withdrawals_same acz]
  rw [giv, red, amount, slotz 13 (by decide)] at h
  refine ⟨⟨z.readU64 (v + PoolVal.positioned), out, m⟩, h.1, fun x t run => ?_⟩
  obtain ⟨cho, h2⟩ := h.2 x t run
  have user : ByUser z arr ↔ ByUser s arr := by
    unfold ByUser
    rw [slotz 0 (by decide), slotz 13 (by decide), keptz.names _ ⟨0, by decide, rfl⟩,
      LpAccounts.name_at req (ac 13 (by decide)) (by decide)]
  have price (k : KeyApart s arr 5 [1, 3, 4, 7, 9]) : Same (role s arr 5) s m :=
    Same.trans (fun y my => afterFees_far s _ p1 (inside_far (i.apart 1 5 (by decide) (by decide)) (ne k (by simp)) my))
      (kept.spares _ (ac 5 (by decide)) (fun j l => f.spaced j 5 l (by decide)) fun _ j mj => k j (List.mem_cons_of_mem _ mj))
  refine ⟨v, z, reserve, ⟨reach, rv, look, rfl, cho, run, slotz 13 (by decide), user, fun other => ?_, by omega, rm, price⟩, ?_⟩
  · have q := LpRuns.near_ok nr (by rw [← slotz 13 (by decide)]; exact fun e => other (user.mp e))
    rwa [ite_eq_right (by simpa using kinda)] at q
  have block' {r : SvmState} (wr : ∀ a : UInt64, a.toNat < v.toNat ∨ v.toNat + 72 ≤ a.toNat → r.mem a = m.mem a) (j : UInt64)
      (l : j.toNat < 12) : acct r (arr + 8) j = acct s (arr + 8) j := by
    have ej : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
    have e9 : (arr + 8 + 8 * j).toNat = arr.toNat + 8 + 8 * j.toNat := by rw [plus (by omega), e8, ej]
    exact (read64_same (by omega) fun y b _ => wr y (.inr (by omega))).trans (bs.same rm l)
  rcases h2 with ⟨back, ret⟩ | ⟨go, dec, chk, st⟩
  · refine .inl ⟨back, ?_, fun taker => reverted_of e keptz slotz ret taker⟩
    obtain ⟨d, y, ret⟩ := ret
    have q := ret.whole
    rwa [amount] at q
  refine .inr ⟨go, ⟨⟨w, fun y l => wm y (.inr (by omega)), block' wm, wp⟩, ⟨w', fun y l => wm' y (.inr (by omega)), block' wm', wp'⟩,
    ?_, fitE, ?_, chk.whole, ?_, ?_⟩, fun payee taker => ?_⟩
  · refine (Same.trans (fun y my => afterFees_far s _ p1 (inside_far (i.apart 1 2 (by decide) (by decide))
      (ne f.pool (by simp)).symm my))
      (kept.spares _ (ac 2 (by decide)) (fun j l => f.spaced j 2 l (by decide)) fun _ j mj => f.mint j (by revert j; simp))).word
        (ac 2 (by decide)) (o := mintSupply) (by decide)
  · rw [r64 Req.minOut (by decide), r64 Req.maxForfeit (by decide), rfl', vt, ve, va] at dec
    exact dec
  · have q := chk.wholeLeft
    rwa [amount] at q
  · have l := chk.least
    rw [vc] at l
    exact l
  · exact executed_of (g := ⟨place, later, reward, lp, buffer, z.readU64 (v + PoolVal.positioned), out, m⟩) e keptz
      slotz low vt vc en chk st payee taker

end PerpUpG0004.LpExecuted
