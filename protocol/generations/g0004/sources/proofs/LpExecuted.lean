/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The execution of a request to redeem at a price, `Wrapper.executePriced`: the refresh of the pool, the fee settlement, and then
  either the return of the shares or the redemption. The orders in their sequence, what an accepted redemption pays, and what it
  leaves in the pool, the request, the lot and all other accounts. Nothing is assumed about what a called program writes. The
  premises are about the entry: the accounts and their recorded lengths, the layout and the keys (`Front`, `Payee`).
-/
import PerpUpG0004.LpReturned

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpExecuted

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed PerpUpG0004.LpExecuteSteps PerpUpG0004.LpReturned
open PerpUpG0004.LpCollected (role held unpaid Covered)
open PerpUpG0004.LpCohortSettled
  (lockedOf supplyOf marginOf initialOf epochOf Pending Figures Calm afterFees afterFees_word afterFees_far)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Lengths Sized housed_slots Same Spaced Slots Harmless Plain)

/-! ### The premises -/

/-- The 21 accounts at the entry: the state records their lengths, they lie beside each other, and the listed keys differ. No
    check of the program is behind the differences between accounts of the called programs; the request and the lot may be the
    same account. -/
structure Front (room : UInt64 → Nat) (s : SvmState) (arr : UInt64) : Prop where
  lens : Lengths room s arr 21
  spaced : Spaced room s arr 21
  pool : KeyApart s arr 1 [2, 3, 4, 7, 9, 14, 19, 20]
  mint : KeyApart s arr 2 [3, 4, 7, 9, 14, 20]
  market : KeyApart s arr 3 [4, 7, 9]
  portfolio : KeyApart s arr 4 [3, 7, 9, 14, 19, 20]
  request : KeyApart s arr 14 [2, 3, 4, 7, 9, 19]
  lot : KeyApart s arr 20 [2, 3, 4, 7, 9, 19]

/-- The account at position `d`, which is paid, is none of the others that a run may write. -/
def Payee (s : SvmState) (arr d : UInt64) : Prop := KeyApart s arr d [1, 2, 3, 4, 7, 9, 14, 19, 20]

/-- The request of an instruction, account 14, and its words. -/
def sharesOf (s : SvmState) (arr : UInt64) : UInt64 := s.readU64 (role s arr 14 + 88 + Req.amount)
def flagsOf (s : SvmState) (arr : UInt64) : UInt64 := (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64

/-- The entry of the execution: the accounts, the words at `way`, and a pending request to redeem. A request that may lock shares
    has a lot of its own. -/
structure Start (room : UInt64 → Nat) (s : SvmState) (arr way : UInt64) : Prop where
  input : Input s arr 21
  party : Party s arr way
  stack : 8192 ≤ s.stackSp.toNat
  front : Front room s arr
  kind : s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0
  pending : s.readU8 (role s arr 14 + 88 + Req.state) = 0
  own : flagsOf s arr &&& 4 = 0 → role s arr 20 ≠ role s arr 14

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
    if g.out.returned then giving a (n - g.out.owed) else redemption P a g.positioned n g.out.pay g.out.owed

/-! ### The values that a run reads -/

/-- `Wrapper.executePriced` up to the reading of the values: the checks, the refresh and the fee settlement. It returns the place
    for the values and the kind of the request. -/
def valued (arr r clock : UInt64) : SolanaM (UInt64 × UInt8) := do
  let block := arr + 8
  let v ← stackAlloc PoolVal.block
  let e ← dataAt arr 5
  let kind ← loadU8 r Req.kind
  SolanaM.require (priceQualifies (← loadU64 e Price.postedSlot) (← loadU64 e Price.publishTime) (← loadU64 r Req.requestSlot)
    (← loadU64 r Req.requestTime)) errNoRound
  checkValuation block clock 0 true
  if kind == 0 then SolanaM.require (!(← overdue (← acc arr 3) (← loadU64 clock 0))) errDepositStale
  refreshPool block 0
  settleFees block (← dataAt arr 1)
  return (v, kind)

/-- What follows `valued` in the program. -/
theorem priced_split (arr way r clock : UInt64) : executePriced arr way r clock = (do
    let x ← valued arr r clock
    readValues (arr + 8) x.1
    if x.2 == 0 then executeDeposit arr way r x.1 else executeRedemption arr way r x.1) := by
  unfold executePriced valued
  simp only [bind_assoc]
  repeat refine congrArg _ (funext fun _ => ?_)
  split <;> simp only [bind_assoc, pure_bind, *, ite_true, Bool.false_eq_true, ite_false]

/-- The run from `s` to `t` and the plan `g` belong together. The successful steps up to the reading of the values lead from `s` to
    `g.values`, `readValues` leads from there to `z`, with the values at `v`, and the decision in `z` ends in `t`. The outcome is
    computed from the values at `v`. -/
structure Traced (s t : SvmState) (arr way clock : UInt64) (g : Plan) (v : UInt64) (z : SvmState) : Prop where
  reached : valued arr (role s arr 14 + 88) clock s = .ok (v, s.readU8 (role s arr 14 + 88 + Req.kind)) g.values
  read : readValues (arr + 8) v g.values = .ok () z
  positioned : g.positioned = z.readU64 (v + PoolVal.positioned)
  chosen : Chosen z arr v g.out
  ended : executeRedemption arr way (role s arr 14 + 88) v z = .ok () t

/-- The entry fixes the state that the values are read in, the values, and the outcome but for what stays owed. -/
theorem Traced.unique {s t t' z z' : SvmState} {arr way way' clock v v' : UInt64} {g g' : Plan} (a : Traced s t arr way clock g v z)
    (b : Traced s t' arr way' clock g' v' z') : v = v' ∧ g.values = g'.values ∧ z = z' ∧ g.positioned = g'.positioned ∧
      g.out.returned = g'.out.returned ∧ g.out.paid = g'.out.paid ∧ g.out.pay = g'.out.pay := by
  have e := a.reached.symm.trans b.reached
  simp only [SvmStep.ok.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨rfl, m⟩ := e
  have q := a.read
  rw [m, b.read] at q
  simp only [SvmStep.ok.injEq, true_and] at q
  subst q
  exact ⟨rfl, m, rfl, a.positioned.trans b.positioned.symm, a.chosen.unique b.chosen⟩

/-! ### What an accepted redemption has computed -/

/-- The total of shares and the equity in the state `m`, as the program adds them. -/
def totalOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := supplyOf m a + lockedOf m a
def equityOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := capitalOf m (a 4) + marginOf m a
def quoteOf (m : SvmState) (a : UInt64 → UInt64) : UInt64 := availableQuote (capitalOf m (a 4)) (equityOf m a) (initialOf m a)

/-- The payment and the shares that are locked, against the values in the state `g.values`; `profit` is the pending profit read
    there. -/
structure Worth (s : SvmState) (arr : UInt64) (g : Plan) (profit : UInt64) : Prop where
  read : Pending s g.values (arr + 8) profit
  /-- The refresh and the fee settlement leave the supply, the locked shares and the epoch. -/
  shares : supplyOf g.values (role s arr) = supplyOf s (role s arr) ∧ lockedOf g.values (role s arr) = lockedOf s (role s arr)
  epoch : epochOf g.values (role s arr) = epochOf s (role s arr)
  equityFits : (capitalOf g.values (role s arr 4)).toNat + (marginOf g.values (role s arr)).toNat < 2 ^ 64
  totalFits : (supplyOf g.values (role s arr)).toNat + (lockedOf g.values (role s arr)).toNat < 2 ^ 64
  decided : Decided (sharesOf s arr) (s.readU64 (role s arr 14 + 88 + Req.minOut)) (s.readU64 (role s arr 14 + 88 + Req.maxForfeit))
    (flagsOf s arr)
    (supplyOf g.values (role s arr)) (totalOf g.values (role s arr)) (equityOf g.values (role s arr)) profit (quoteOf g.values
      (role s arr)) g.out
  /-- The payment stays owed as a whole or not at all. -/
  whole : g.out.owed = 0 ∨ g.out.owed = g.out.pay
  least : g.out.pay ≤ capitalOf g.values (role s arr 4)

/-- The shares of the request that are not paid: they are locked. -/
def lockOf (s : SvmState) (arr : UInt64) (g : Plan) : UInt64 := sharesOf s arr - g.out.paid

/-- What an accepted redemption leaves, from the entry `s` to the exit `t`. The balance in `gain` is a 64-bit word, which wraps. -/
structure Executed (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) (g : Plan) : Prop where
  /-- The supply falls by the shares of the request, as a 64-bit word. -/
  supply : supplyOf t (role s arr) = supplyOf s (role s arr) - sharesOf s arr
  capital : (capitalOf t (role s arr 4)).toNat + g.out.pay.toNat = (capitalOf g.values (role s arr 4)).toNat
  /-- The payment goes to the owner's quote account only if that account could take it at the entry. -/
  usable : g.out.owed ≠ g.out.pay → Usable s (role s arr 16) (readPubkey s (role s arr 10 + 8)) (readPubkey s (role s arr 15 + 8))
  gain : held t (role s arr (paidTo g.out.owed g.out.pay)) = held s (role s arr (paidTo g.out.owed g.out.pay)) + g.out.pay
  locked : (lockedOf t (role s arr)).toNat = (lockedOf s (role s arr)).toNat + (lockOf s arr g).toNat
  pending : (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat + (sharesOf s arr).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat
  owes : (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat =
    (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat + g.out.owed.toNat
  /-- The other words of the first 4,104 bytes of the pool, except the three that the fee settlement books. -/
  words : ∀ q : UInt64, Calm q → (q.toNat + 8 ≤ 504 ∨ 512 ≤ q.toNat) → (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat ∨ q = Pool.owedShares) →
    t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)
  closed : g.out.owed = 0 → ClosedRequest t (role s arr 14)
  receipt : g.out.owed ≠ 0 → t.readU8 (role s arr 14 + 88 + Req.state) = 3 ∧ t.readU64 (role s arr 14 + 88 + Req.owedQuote) =
    g.out.owed ∧ t.readU64 (role s arr 14 + 88 + Req.owedShares) = 0 ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (role s arr 14 + 88 + q) = s.readU8
      (role s arr 14 + 88 + q)
  empty : lockOf s arr g = 0 → role s arr 20 ≠ role s arr 14 → Closed t (role s arr 20)
  /-- The lot holds the locked shares, the epoch, and as its start the shares that were locked before. -/
  lot : lockOf s arr g ≠ 0 → t.readU64 (role s arr 20 + 88 + Lot.epoch) = epochOf s (role s arr) ∧
    t.readU64 (role s arr 20 + 88 + Lot.start) = lockedOf s (role s arr) ∧
    t.readU64 (role s arr 20 + 88 + Lot.lock) = lockOf s arr g ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat < 16 ∨ 24 ≤ q.toNat) → (q.toNat < 88 ∨ 104 ≤ q.toNat) →
      t.readU8 (role s arr 20 + 88 + q) = s.readU8 (role s arr 20 + 88 + q)
  /-- Every account beside the 21 keeps the bytes `Inside` it. If the instruction names it, its key must be none of the listed
      ones. -/
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) x) →
    ((∃ i : UInt64, i.toNat < 21 ∧ x = role s arr i) → ∀ j ∈ [1, 2, 3, 4, 7, 9, 14, 19, 20, paidTo g.out.owed g.out.pay],
      readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) →
    Same x s t
  /-- The pool keeps its owner and its length, and so does the lot into which shares go. -/
  heads : Heading (role s arr 1) s t ∧ (lockOf s arr g ≠ 0 → Heading (role s arr 20) s t)
  /-- The program itself makes no account but the request and the lot a lot or an epoch record: if no call does (`Harmless`), an
      account that is none in `s` is none in `t`. -/
  plain : ∀ (U : Pubkey) (x : UInt64), Slots s arr 21 x → x ≠ role s arr 14 → x ≠ role s arr 20 → Harmless U (Slots s arr 21) s x →
    Plain U s x → Plain U t x

/-! ### The refresh and the fee settlement -/

def feePlan (later reward lp buffer : UInt64) (m : SvmState) : LpCohortSettled.Plan := ⟨0, 0, later, reward, lp, buffer, 0, 0, 0, 0,
    ⟨0, 0, 0, 0⟩, m⟩

section
variable {room : UInt64 → Nat} {s a r m z t : SvmState} {arr way : UInt64} {later reward lp buffer : UInt64}

/-- What the 21 accounts have kept in a later state `m`, against `b`: the entry with the words that the fee settlement books. -/
structure Kept (room : UInt64 → Nat) (s b m : SvmState) (arr : UInt64) : Prop where
  setting : settingOf m = settingOf s
  housed : Housed room (Roles s arr) m
  names : ∀ x, Roles s arr x → readPubkey m (x + 8) = readPubkey s (x + 8)
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) x) →
    (Roles s arr x → ∀ j ∈ [(3 : UInt64), 4, 7, 9], readPubkey s (x + 8) ≠ readPubkey s (role s arr j + 8)) → Same x b m
  plain : ∀ (U : Pubkey) (x : UInt64), Roles s arr x → Harmless U (Roles s arr) s x → Plain U s x → Plain U m x

theorem kept_fees {k : Nat} (i : Input s arr 21) (f : Front room s arr) (us : Uses k s a) (hs : settingOf a = settingOf s) (o :
    Opened (arr + 8) a r)
    (fe : Fees (arr + 8) r m later reward lp buffer) : Kept room s (afterFees s (role s arr 1)
      (feePlan later reward lp buffer m)) m arr := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have i17 : Input s arr 17 := ⟨h1, by omega, fun j l => i.acc j (by omega), fun j k l l' => i.apart j k (by omega) (by omega)⟩
  have sp17 : Spaced room s arr 17 := fun j k l l' => f.spaced j k (by omega) (by omega)
  have housed17 : Housed room (LpCohortSettled.Roles s arr) s := housed_slots i17 sp17 fun j l => f.lens j (by omega)
  have housed21 : Housed room (Roles s arr) s := housed_slots i f.spaced f.lens
  have next {j : UInt64} (l : j.toNat < 13) := LpCohortSettled.next_small l
  have slota (j : UInt64) (l : j.toNat < 13) : acct a (arr + 8) j = role s arr (j + 1) := (acct_role a arr j).trans
    (i17.same us.ran _ (next l).1)
  have slotr (j : UInt64) (l : j.toNat < 13) : acct r (arr + 8) j = role s arr (j + 1) := (acct_role r arr j).trans
    (i17.same (us.ran.trans o.ran) _ (next l).1)
  have narrow {j : UInt64} {ks ls : List UInt64} (k : KeyApart s arr j ks) (l : ∀ j ∈ ls, j ∈ ks) : KeyApart s arr j ls :=
    fun a b => k a (l a b)
  have first : Keeps room (LpCohortSettled.Roles s arr) (LpCohortSettled.Among s arr [3, 4, 7, 9]) s s r := by
    have low : Lets room (LpCohortSettled.Roles s arr) (fun _ => False) s a := Lets.uses housed17 us hs top
    refine Keeps.lets (Keeps.start low fun _ no => no.elim) (o.lets room (LpCohortSettled.Roles s arr) low.housed fun j mj =>
      ⟨j + 1, (next (used_small j mj)).1, slota j (used_small j mj)⟩) ?_ ?_
    · rintro y (rfl | rfl) <;> rw [slota _ (by decide)]
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
    · rintro y (rfl | rfl) <;> rw [slota _ (by decide)] <;> exact ⟨_, by decide, rfl⟩
  have pool := LpCohortSettled.keeps_named first i17 sp17 (j := 1) (by decide) (narrow f.pool (by simp))
  have k := LpCohortSettled.keeps_fees (g := feePlan later reward lp buffer m) i17 sp17 first slotr pool (narrow f.pool (by
    simp)) f.market (narrow f.portfolio (by simp))
    (LpCohortSettled.Among.of fun _ h => h) fe
  have p1 : Account (role s arr 1) := i.acc 1 (by decide)
  -- an account that is none of the first 17 keeps its header
  have rest {x : UInt64} (hx : Roles s arr x) (no : ¬ LpCohortSettled.Roles s arr x) : ∀ y : UInt64, x.toNat ≤ y.toNat →
    y.toNat < x.toNat + 88 → ¬ (x.toNat + 72 ≤ y.toNat ∧ y.toNat < x.toNat + 80) → m.mem y = s.mem y := by
    intro y l1 l2 l3
    have ax := housed21.accounts x hx
    have k1 := k.spares x ax (by rintro _ ⟨j, l, rfl⟩; exact housed21.beside _ x ⟨j, by omega, rfl⟩ hx) (fun h => absurd h no) y
      ⟨l1, by omega, l3⟩
    refine k1.trans (afterFees_far s _ p1 ?_)
    rcases (housed21.beside _ x ⟨1, by decide, rfl⟩ hx).1 with e | e | e
    · rw [e]; omega
    · omega
    · omega
  refine ⟨k.setting, ⟨housed21.accounts, housed21.beside, fun x hx => ?_⟩, fun x hx => ?_, fun x ax bx keys => ?_, fun U x m fair p => ?_⟩
  · by_cases h : LpCohortSettled.Roles s arr x
    · exact k.housed.sized x h
    · refine (housed21.sized x hx).moved k.setting ?_
      have big := (housed21.accounts x hx).2
      have e80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
      exact read64_same (by omega) fun y l1 l2 => rest hx h y (by omega) (by omega) (by omega)
  · by_cases h : LpCohortSettled.Roles s arr x
    · exact k.names x h
    · exact address_same (housed21.accounts x hx) fun y ry => rest hx h y (by have := ry.1; omega) (by have := ry.2; omega) (by
        have := ry.2; omega)
  · refine k.spares x ax (by rintro _ ⟨j, l, rfl⟩; exact bx j (by omega)) ?_
    rintro ⟨j, l, e⟩ _ ⟨j', m', rfl⟩
    exact keys ⟨j, by omega, e⟩ j' m'
  · have named {j : UInt64} (mj : j ∈ used) : Roles s arr (role s arr (j + 1)) := ⟨j + 1, by have := (next (used_small j mj)).1; omega, rfl⟩
    have low : Lets room (Roles s arr) (fun _ => False) s a := Lets.uses housed21 us hs top
    have opens := o.lets room (Roles s arr) low.housed fun j mj => by rw [slota j (used_small j mj)]; exact named mj
    have q := opens.plain U x m id (fair.of low.setting low.names) (low.plain U x m id fair p)
    rcases fe with ⟨-, rfl⟩ | ⟨-, -, -, c, -⟩
    · exact q
    · exact (c.steady (Roles s arr) (fun j mj => by rw [slotr j (used_small j mj)]; exact named mj) room opens.housed).2.2.2 U x m
        (fair.of (opens.setting.trans low.setting) (CallFrame.Names.trans low.names opens.names)) q

/-- Steps that write below the accounts only. -/
theorem Kept.low {b : SvmState} (h : Kept room s b m arr) (e : settingOf z = settingOf m) (mem : ∀ y : UInt64, ACC_MEM_LO.toNat ≤
    y.toNat → z.mem y = m.mem y) : Kept room s b z arr :=
  ⟨e.trans h.setting, h.housed.low e mem, fun x hx => (address_same (h.housed.accounts x hx) fun y ry =>
    mem y (by have := (h.housed.accounts x hx).1; have := ry.1; omega)).trans (h.names x hx),
    fun x ax bx keys y my => (mem y (by have := ax.1; have := my.1; omega)).trans (h.spares x ax bx keys y my),
    fun U x m f p => (h.plain U x m f p).low (h.housed.accounts x m) mem⟩

theorem ordinary_ok {block v : UInt64} {u : Unit} {s t : SvmState} (h : readValues block v s = .ok u t) (low : v.toNat + 72 ≤
    ACC_MEM_LO.toNat) :
    t.readU64 (v + PoolVal.ordinary) = s.readU64 (acct s block Blk.shareMint + 88 + mintSupply) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 64) : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
  steps [readValues, acc_ok, dataAt, supply, sum64] at h
  obtain ⟨c1, c2, a1, u1, pp, a2, u2, hp, a3, u3, bf, rfl⟩ := h
  obtain rfl := (reads pp).symm
  obtain rfl := (reads hp).symm
  obtain rfl := (reads bf).symm
  have keep (y : SvmState) (o x : UInt64) (l : 8 ≤ o.toNat ∧ o.toNat ≤ 64) : (y.writeU64 (v + o) x).readU64 v = y.readU64 v := by
    have e := at' o l.2
    exact (wrote64 y (p := v + o) (v := x) (by omega)).r64 (by omega) (by omega)
  rw [show v + PoolVal.ordinary = v from UInt64.add_zero v]
  rw [keep _ PoolVal.buffer _ (by decide), keep _ PoolVal.positioned _ (by decide), keep _ PoolVal.available _ (by decide),
    keep _ PoolVal.profit _ (by decide),
    keep _ PoolVal.equity _ (by decide), keep _ PoolVal.capital _ (by decide), keep _ PoolVal.total _ (by decide),
      keep _ PoolVal.locked _ (by decide), SvmState.readU64_writeU64_same]
  rfl
end

/-! ### The result -/

section
variable {room : UInt64 → Nat} {s z t : SvmState} {arr way v : UInt64} {g : Plan}

theorem fee_words (p : Account (role s arr 1)) (h : Kept room s (afterFees s (role s arr 1)
    (feePlan g.later g.reward g.lp g.buffer g.values)) z arr) (f : Front room s arr) {q : UInt64} (c : Calm q) :
    z.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q) :=
  ((h.spares _ p (fun i l => f.spaced i 1 l (by decide)) fun _ j mj => f.pool j (by revert j; simp)).word p c.1).trans
    (afterFees_word s _ p c)

/-- From the state `z` in which the redemption begins back to the entry. -/
theorem executed_of (e : Start room s arr way) (k : Kept room s (afterFees s (role s arr 1)
    (feePlan g.later g.reward g.lp g.buffer g.values)) z arr)
    (slots : ∀ i : UInt64, i.toNat < 21 → role z arr i = role s arr i) (same : ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat →
      z.mem y = g.values.mem y)
    (ord : z.readU64 (v + PoolVal.ordinary) = supplyOf g.values (role s arr)) (free : z.readU64 (v + PoolVal.capital) =
      capitalOf g.values (role s arr 4))
    (en : Entry z arr way v (lockOf s arr g)) (c : Granted z arr v g.out.pay (lockOf s arr g) g.out.owed)
    (st : ∃ u y x, Stages z t arr way v g.out.pay (lockOf s arr g) g.out.owed u y x) (payee :
      Payee s arr (paidTo g.out.owed g.out.pay)) :
    Executed room s t arr g := by
  have f := e.front
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := e.input.acc j l
  have p1 := a 1 (by decide)
  have hd : (paidTo g.out.owed g.out.pay).toNat < 21 := by unfold paidTo; split <;> decide
  have nm (j : UInt64) (l : j.toNat < 21) : readPubkey z (role s arr j + 8) = readPubkey s (role s arr j + 8) := k.names _ ⟨j, l,
    rfl⟩
  have key {j : UInt64} {ks ls : List UInt64} (l : j.toNat < 21) (h : KeyApart s arr j ks) (sub : ∀ i ∈ ls, i ∈ ks ∧ i.toNat < 21) :
    KeyApart z arr j ls := fun i mi => by
    have q := h i (sub i mi).1
    change readPubkey z (role z arr j + 8) ≠ readPubkey z (role z arr i + 8)
    rw [slots j l, slots i (sub i mi).2, nm j l, nm i (sub i mi).2]; exact q
  have flip {j i : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (m : i ∈ ks) : KeyApart s arr i [j] := fun q mq => by
    rw [List.mem_singleton] at mq; subst mq; exact (h i m).symm
  have plus' {j : UInt64} {ks ls : List UInt64} (h1 : KeyApart s arr j ks) (h2 : KeyApart s arr j ls) : KeyApart s arr j
    (ks ++ ls) := fun i m => (List.mem_append.mp m).elim (h1 i) (h2 i)
  have lens : Lengths room z arr 21 := fun i l => by
    have q := k.housed.sized _ ⟨i, l, rfl⟩
    change Sized room z (role z arr i); rw [slots i l]; exact q
  have hd' := hd
  have lay : Layout room z arr (paidTo g.out.owed g.out.pay) := by
    refine ⟨fun i j l l' => ?_, key (by decide) (plus' f.pool (flip payee (i := 1) (by simp))) ?_, key (by decide)
      (plus' f.mint (flip payee (i := 2) (by simp))) ?_,
      key (by decide) f.portfolio ?_, key (by decide) (plus' f.request (flip payee (i := 14) (by simp))) ?_, key (by decide)
        (plus' f.lot (flip payee (i := 20) (by simp))) ?_, key hd payee ?_⟩
    · change CallFrame.Beside room (role z arr i) (role z arr j); rw [slots i l, slots j l']; exact f.spaced i j l l'
    all_goals simp [hd']
  obtain ⟨u, y, x, st⟩ := st
  have R := redeemed_of en st lens lay
  have beside (j : UInt64) (l : j.toNat < 21) : ∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) (role s arr j) :=
    fun i l' => f.spaced i j l' l
  -- accounts that the refresh and the fee settlement leave alone
  have stay {j : UInt64} (l : j.toNat < 21) (h : KeyApart s arr j [3, 4, 7, 9]) (n : role s arr j ≠ role s arr 1) :
    Same (role s arr j) s z :=
    Same.trans (fun y my => afterFees_far s _ p1 (inside_far (e.input.apart 1 j (by decide) l) n my)) (k.spares _ (a j l)
      (beside j l) fun _ => h)
  have ne {j i : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (m : i ∈ ks) : role s arr j ≠ role s arr i := fun q =>
    h i m (congrArg (fun x => readPubkey s (x + 8)) q)
  have req : Same (role s arr 14) s z := stay (by decide) (fun i m => f.request i (by revert i; simp)) (ne f.pool (by simp)).symm
  have lot : Same (role s arr 20) s z := stay (by decide) (fun i m => f.lot i (by revert i; simp)) (ne f.pool (by simp)).symm
  have mint : Same (role s arr 2) s z := stay (by decide) (fun i m => f.mint i (by revert i; simp)) (ne f.pool (by simp)).symm
  have dst : Same (role s arr (paidTo g.out.owed g.out.pay)) s z := stay hd (fun i m => payee i (by revert i; simp))
    (ne payee (by simp))
  have amount : z.readU64 (role s arr 14 + 88 + Req.amount) = sharesOf s arr := req.word (a 14 (by decide)) (by decide)
  have word {q : UInt64} (cq : Calm q) := fee_words p1 k f cq
  have sup : supplyOf z (role s arr) = supplyOf s (role s arr) := mint.word (a 2 (by decide)) (o := mintSupply) (by decide)
  have acc64 {j o : UInt64} (l : j.toNat < 21) (lo' : o.toNat ≤ 4096) : z.readU64 (role s arr j + 88 + o) = g.values.readU64
    (role s arr j + 88 + o) := by
    have h := field_high (a j l) lo'
    exact read64_same (Nat.le_of_lt h.2) fun y l1 _ => same y (by omega)
  have counts := R.counts c
  have r1 := slots 1 (by decide); have r2 := slots 2 (by decide); have r4 := slots 4 (by decide); have r14 :=
    slots 14 (by decide); have r20 := slots 20 (by decide); have rd := slots _ hd
  rw [r1, r14, amount] at counts
  rw [word (by unfold Calm; decide), word (by unfold Calm; decide), word (by unfold Calm; decide)] at counts
  refine ⟨?_, ?_, fun n => ?_, ?_, counts.1, counts.2.1, counts.2.2, fun q cq g1 g2 => ?_, fun n => ?_, fun n => ?_, fun n n' => ?_,
    fun n => ?_, fun x ax bx keys => ?_, ⟨?_, fun n => ?_⟩, fun U x m x14 x20 fair p => ?_⟩
  · have q := R.supply
    rw [r2, r14, amount, ord, show supplyOf g.values (role s arr) = supplyOf z (role s arr) from (acc64 (j := 2) (by decide) (by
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
    rw [slots 16 (by decide), slots 10 (by decide), slots 15 (by decide), nm 10 (by decide), nm 15 (by decide)] at q
    have h : paidTo g.out.owed g.out.pay = 16 := ite_eq_right n
    rw [h] at dst
    exact LpCollected.usable_moved q (fun y my => (dst y my).symm) (a 16 (by decide))
  · have q := R.gain
    rw [rd] at q
    rw [q, show held z (role s arr (paidTo g.out.owed g.out.pay)) = held s (role s arr (paidTo g.out.owed g.out.pay)) from dst.word
      (a _ hd) (o := tokenAmount) (by decide)]
  · have q' := R.words q cq.1 g1 g2
    rw [r1] at q'
    exact q'.trans (word cq)
  · have q := R.closed n
    rwa [r14] at q
  · have q := R.receipt n
    rw [r14] at q
    exact ⟨q.1, q.2.1, q.2.2.1, fun o l n1 n2 => (q.2.2.2 o l n1 n2).trans (LpCollected.byte_at req (a 14 (by decide)) l)⟩
  · have q := R.empty n (by rw [r20, r14]; exact n')
    rwa [r20] at q
  · have q := R.lot n
    rw [r20, r1, word (by unfold Calm; decide), word (by unfold Calm; decide)] at q
    exact ⟨q.1, q.2.1, q.2.2.1, fun o l n1 n2 => (q.2.2.2 o l n1 n2).trans (LpCollected.byte_at lot (a 20 (by decide)) l)⟩
  · have no1 : x ≠ role s arr 1 := fun q => keys ⟨1, by decide, q⟩ 1 (by simp) (by rw [q])
    have k1 := k.spares x ax bx fun m j mj => keys m j (by revert j; simp +contextual)
    have k0 : Same x s (afterFees s (role s arr 1) (feePlan g.later g.reward g.lp g.buffer g.values)) := fun y my =>
      afterFees_far s _ p1 (inside_far (bx 1 (by decide)).1 no1 my)
    refine (k0.trans k1).trans (R.spares x ax (fun i l => by rw [slots i l]; exact bx i l) ?_)
    rintro ⟨i, l, q⟩ j mj
    rw [slots i l] at q
    have lj : j.toNat < 21 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hd | decide
    rw [slots j lj, nm j lj, k.names x ⟨i, l, q⟩]
    refine keys ⟨i, l, q⟩ j ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mj ⊢
    rcases mj with h | h | h | h | h | h | h | h <;> simp [h]
  · have q := R.heads.1
    rw [r1] at q
    refine Heading.trans (fun b l r _ => ?_) ((heading_of
      (k.spares _ p1 (fun i l => f.spaced i 1 l (by decide)) fun _ j mj => f.pool j (by
      revert j; simp))).trans q)
    exact afterFees_far s _ p1 (.inl (by omega))
  · have q := R.heads.2 n
    rw [r20] at q
    exact (heading_of lot).trans q
  · have all : Slots z arr 21 = Slots s arr 21 := funext fun x => propext (by
      constructor <;> rintro ⟨i, l, m⟩ <;> exact ⟨i, l, by first | exact m.trans (slots i l) | exact m.trans (slots i l).symm⟩)
    exact R.plain U x (all ▸ m) (by rw [r14]; exact x14) (by rw [r20]; exact x20) (by rw [all]; exact fair.of k.setting k.names)
      (k.plain U x m fair p)
end

section
variable {room : UInt64 → Nat} {s z t : SvmState} {arr way owed : UInt64} {f : LpCohortSettled.Plan}

/-- From the state `z` in which a return begins back to the entry. -/
theorem reverted_of (e : Start room s arr way) (k : Kept room s (afterFees s (role s arr 1) f) z arr) (iz : Input z arr 21)
    (slots : ∀ i : UInt64, i.toNat < 21 → role z arr i = role s arr i)
    (h : ∃ d y, Returning z t arr owed d y) (taker : owed ≠ sharesOf s arr → KeyApart s arr 17 [1, 3, 4, 7, 9, 14]) :
    Returned room s t arr owed Calm [3, 4, 7, 9] := by
  have q := e.front
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := e.input.acc j l
  have p1 := a 1 (by decide); have p14 := a 14 (by decide)
  have nm (j : UInt64) (l : j.toNat < 21) : readPubkey z (role s arr j + 8) = readPubkey s (role s arr j + 8) := k.names _ ⟨j, l,
    rfl⟩
  have ne {j i : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (m : i ∈ ks) : role s arr j ≠ role s arr i := fun q =>
    h i m (congrArg (fun x => readPubkey s (x + 8)) q)
  have key {j i : UInt64} (l : j.toNat < 21) (l' : i.toNat < 21) (h : readPubkey s (role s arr j + 8) ≠ readPubkey s
      (role s arr i + 8)) : readPubkey z (role z arr j + 8) ≠ readPubkey z (role z arr i + 8) := by
    rw [slots j l, slots i l', nm j l, nm i l']; exact h
  have stay {j : UInt64} (l : j.toNat < 21) (h : KeyApart s arr j [3, 4, 7, 9]) (n : role s arr j ≠ role s arr 1) :
    Same (role s arr j) s z :=
    Same.trans (fun y my => afterFees_far s _ p1 (inside_far (e.input.apart 1 j (by decide) l) n my)) (k.spares _ (a j l)
      (fun i l' => q.spaced i j l' l) fun _ => h)
  have req : Same (role s arr 14) s z := stay (by decide) (fun i m => q.request i (by revert i; simp)) (ne q.pool (by simp)).symm
  have r1 := slots 1 (by decide); have r14 := slots 14 (by decide); have r20 := slots 20 (by decide)
  have amount : z.readU64 (role s arr 14 + 88 + Req.amount) = sharesOf s arr := req.word p14 (by decide)
  have word {o : UInt64} (c : Calm o) : z.readU64 (role s arr 1 + 88 + o) = s.readU64 (role s arr 1 + 88 + o) :=
    ((k.spares _ p1 (fun i l => q.spaced i 1 l (by decide)) fun _ j mj => q.pool j (by revert j; simp)).word p1 c.1).trans
      (afterFees_word s _ p1 c)
  obtain ⟨d, y, h⟩ := h
  have roles (x : UInt64) : Roles z arr x ↔ Roles s arr x := by
    constructor <;> rintro ⟨i, l, m⟩ <;> exact ⟨i, l, by first | exact m.trans (slots i l) | exact m.trans (slots i l).symm⟩
  have same : Roles z arr = Roles s arr := funext fun x => propext (roles x)
  have R := returned_of iz h (by rw [same]; exact k.housed)
    (by rw [r14, LpCollected.byte_at req p14 (by decide)]; exact e.pending)
    (by rw [r14, r1]; exact (ne q.pool (by simp)).symm) (by rw [r20, r1]; exact (ne q.pool (by simp)).symm)
    (fun n i mi => by
      have t17 := taker (by rw [r14, amount] at n; exact n)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
      rcases mi with rfl | rfl
      · exact key (by decide) (by decide) (t17 1 (by simp))
      · exact key (by decide) (by decide) (t17 14 (by simp)))
    (fun i mi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
      rcases mi with rfl | rfl
      · exact key (by decide) (by decide) (q.pool 19 (by simp)).symm
      · exact key (by decide) (by decide) (q.request 19 (by simp)).symm)
  have w := R.whole; have u := R.usable; have p := R.pending; have o := R.owes; have c := R.closed; have g := R.receipt
  have lt := R.lot
  rw [r14, amount] at w u p
  rw [r1, word (by unfold Calm; decide)] at p o
  rw [r14] at c g lt
  rw [r20] at lt
  refine ⟨w, fun n => ?_, p, o, fun o co g1 g2 => ?_, c, fun n => ?_, lt, fun x ax bx x1 x14 x20 ks keys => ?_, ?_,
    fun U x m x14 x20 fair p => R.plain U x ((roles x).mpr m) (by rw [r14]; exact x14) (by rw [r20]; exact x20)
      (by rw [same]; exact fair.of k.setting k.names) (k.plain U x m fair p)⟩
  · have v := u n
    rw [slots 17 (by decide), slots 2 (by decide), slots 15 (by decide), nm 2 (by decide), nm 15 (by decide)] at v
    have t17 := taker n
    exact LpCollected.usable_moved v (fun y my => (stay (j := 17) (by decide) (fun i m => t17 i (by revert i; simp)) (ne t17 (by
      simp)) y my).symm) (a 17 (by decide))
  · have v := R.words o co.1 g1 g2
    rw [r1] at v
    exact v.trans (word co)
  · obtain ⟨g1, g2, g3, g4⟩ := g n
    exact ⟨g1, g2, g3, fun o l n1 n2 => (g4 o l n1 n2).trans (LpCollected.byte_at req p14 l)⟩
  · have k0 : Same x s (afterFees s (role s arr 1) f) := fun y my => afterFees_far s _ p1 (inside_far (bx 1 (by decide)).1 x1 my)
    refine (k0.trans (k.spares x ax bx ks)).trans (R.spares x ax (fun i l => by rw [slots i l]; exact bx i l) (by
      rw [r1]; exact x1) (by rw [r14]; exact x14) (by rw [r20]; exact x20) (fun _ _ no => nomatch no) fun n m j mj => ?_)
    have m' := (roles x).mp m
    have lj : j.toNat < 21 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj; rcases mj with rfl | rfl <;> decide
    rw [slots j lj, nm j lj, k.names x m']
    exact keys (by rw [r14, amount] at n; exact n) m' j mj
  · have v := R.head
    rw [r1] at v
    refine Heading.trans (fun b l r _ => ?_) ((heading_of
      (k.spares _ p1 (fun i l => q.spaced i 1 l (by decide)) fun _ j mj => q.pool j (by
      revert j; simp))).trans v)
    exact afterFees_far s _ p1 (.inl (by omega))
end

/-! ### The run -/

/-- What an accepted run has done under the plan `g`, with the pending profit `profit`. -/
def Result (room : UInt64 → Nat) (s t : SvmState) (arr : UInt64) (g : Plan) (profit : UInt64) : Prop :=
  g.out.returned = true ∧ (g.out.owed = 0 ∨ g.out.owed = sharesOf s arr) ∧
      ((g.out.owed ≠ sharesOf s arr → KeyApart s arr 17 [1, 3, 4, 7, 9, 14]) →
        Returned room s t arr g.out.owed Calm [3, 4, 7, 9]) ∨
    g.out.returned = false ∧ Worth s arr g profit ∧ (Payee s arr (paidTo g.out.owed g.out.pay) → Executed room s t arr g)

/-- **The execution of a request to redeem.** Under the premises of `Start`, whether it fails or not, it makes the orders of
    `execution` in this sequence and no other; a run that fails may stop early. An accepted run is `Traced`: the plan has the
    state in which this run read its values, and the outcome computed from them. It has either taken the return branch and left
    what `Returned` says, or paid and locked what `Worth` says for those values, and left what `Executed` says. `Returned` needs
    the keys of the owner's share account if shares are sent, `Executed` that the account that is paid is a `Payee`. -/
theorem execution_orders {room : UInt64 → Nat} {arr way clock : UInt64} {s : SvmState} (e : Start room s arr way) :
    ∃ g : Plan, Runs (execution (acct s (arr + 8)) (role s arr) (sharesOf s arr) g)
      (fun t => ∃ v z, Traced s t arr way clock g v z ∧ Result room s t arr g (z.readU64 (v + PoolVal.profit)))
      (executePriced arr way (role s arr 14 + 88) clock) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := e.input; have f := e.front; have stack := e.stack
  have h1 := i.low; have h2 := i.high; have h3 := e.party.low; have h4 := e.party.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have ac (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := i.acc j l
  haveI : Nonempty Outcome := ⟨⟨true, 0, 0, 0⟩⟩
  haveI : Nonempty Plan := ⟨⟨0, 0, 0, 0, 0, 0, ⟨true, 0, 0, 0⟩, s⟩⟩
  unfold executePriced
  refine Runs.pass fun v a al => Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 =>
    Runs.pass fun _ _ l5 => Runs.pass fun _ _ l6 =>
    Runs.pass fun _ _ l7 => Runs.pass fun _ _ l8 => ?_
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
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
  have a14 := (near (s := s) (ac 14 (by decide)) top).2
  have kinda : ¬ (a.readU8 (role s arr 14 + 88 + Req.kind) == 0) = true := by rw [us.byte a14 (by decide)]; simpa using e.kind
  rw [ite_eq_right kinda]
  have qa := us.room; have qa' := us.low
  have bs := block_of i (by decide)
  have sa (j : UInt64) (l : j.toNat < 13) : acct a (arr + 8) j = acct s (arr + 8) j := bs.same us.ran l
  have named (j : UInt64) (l : j.toNat < 13) : acct s (arr + 8) j = role s arr (j + 1) := acct_role s arr j
  obtain ⟨place, open'⟩ := refreshPool_runs (bs.keep us.ran) (by omega)
  rw [opening_same sa] at open'
  suffices ∃ g : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Outcome × SvmState,
      Runs (opening (acct s (arr + 8)) 0 place ++ (fees (acct s (arr + 8)) g.1 g.2.1 g.2.2.1 g.2.2.2.1 ++
        if g.2.2.2.2.2.1.returned then giving (role s arr) (sharesOf s arr - g.2.2.2.2.2.1.owed)
        else redemption (acct s (arr + 8)) (role s arr) g.2.2.2.2.1 (sharesOf s arr) g.2.2.2.2.2.1.pay g.2.2.2.2.2.1.owed))
      (fun t => ∃ v z, Traced s t arr way clock ⟨place, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1,
          g.2.2.2.2.2.2⟩ v z ∧ Result room s t arr ⟨place, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1,
          g.2.2.2.2.2.2⟩ (z.readU64 (v + PoolVal.profit)))
      (do
        refreshPool (arr + 8) 0
        settleFees (arr + 8) (← dataAt arr 1)
        readValues (arr + 8) v
        if (a.readU8 (role s arr 14 + 88 + Req.kind) == 0) = true then executeDeposit arr way (role s arr 14 + 88) v
        else executeRedemption arr way (role s arr 14 + 88) v) a by
    obtain ⟨g, k⟩ := this
    refine ⟨⟨place, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, g.2.2.2.2.2.2⟩, ?_⟩
    unfold execution
    rw [List.append_assoc]
    exact k
  haveI : Nonempty (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Outcome × SvmState) := ⟨0, 0, 0, 0, 0, ⟨true, 0, 0, 0⟩, s⟩
  refine Runs.pick open'.1 fun x1 r er => ?_
  have o := open'.2 _ _ er
  have rr := us.ran.trans o.ran
  have qr := rr.room; have qr' := rr.low
  have sr (j : UInt64) (l : j.toNat < 13) : acct r (arr + 8) j = acct s (arr + 8) j := bs.same rr l
  refine Runs.pass fun _ _ la => ?_
  obtain ⟨rfl, q⟩ := LpRuns.dataAt_ok la
  obtain rfl := q.symm
  obtain ⟨later, reward, lp, buffer, fr⟩ := fees_runs (bs.keep rr) (by omega)
  rw [fees_same sr, acct_role] at fr
  suffices ∃ g : UInt64 × Outcome × SvmState,
      Runs (fees (acct s (arr + 8)) later reward lp buffer ++
        if g.2.1.returned then giving (role s arr) (sharesOf s arr - g.2.1.owed)
        else redemption (acct s (arr + 8)) (role s arr) g.1 (sharesOf s arr) g.2.1.pay g.2.1.owed)
      (fun t => ∃ v z, Traced s t arr way clock ⟨place, later, reward, lp, buffer, g.1, g.2.1, g.2.2⟩ v z ∧
        Result room s t arr ⟨place, later, reward, lp, buffer, g.1, g.2.1, g.2.2⟩ (z.readU64 (v + PoolVal.profit)))
      (do
        settleFees (arr + 8) (AccountView.dataPtr (r.readU64 (arr + 8 * 1)))
        readValues (arr + 8) v
        if (a.readU8 (role s arr 14 + 88 + Req.kind) == 0) = true then executeDeposit arr way (role s arr 14 + 88) v
        else executeRedemption arr way (role s arr 14 + 88) v) r by
    obtain ⟨g, k⟩ := this
    exact ⟨⟨later, reward, lp, buffer, g.1, g.2.1, g.2.2⟩, k⟩
  haveI : Nonempty (UInt64 × Outcome × SvmState) := ⟨0, ⟨true, 0, 0, 0⟩, s⟩
  refine Runs.pick fr.1 fun x2 m em => ?_
  have reach : valued arr (role s arr 14 + 88) clock s = .ok (v, s.readU8 (role s arr 14 + 88 + Req.kind)) m := by
    unfold valued
    refine bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, l1, bind_ok.mpr ⟨_, _, l2, bind_ok.mpr ⟨_, _, l3, bind_ok.mpr ⟨_, _, l4,
      bind_ok.mpr ⟨_, _, l5, bind_ok.mpr ⟨_, _, l6, bind_ok.mpr ⟨_, _, l7, bind_ok.mpr ⟨_, _, l8, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rw [ite_eq_right kinda]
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
  rw [ite_eq_right kinda]
  have sm (j : UInt64) (l : j.toNat < 13) : acct m (arr + 8) j = role s arr (j + 1) := (bs.same rm l).trans (named j l)
  have ord := ordinary_ok rv (by omega)
  obtain ⟨wv, vc, ve, vl, vt, va, ⟨w, wm, wp⟩, fitE, fitT⟩ := values_ok rv (by omega) (by
    rw [sm _ (by decide)]; exact ac 4 (by decide))
  unfold capitalOf at vc ve va fitE
  simp only [sm Blk.portfolio (by decide), sm Blk.pool (by decide), sm Blk.shareMint (by decide)] at ord vc ve vl vt va fitE fitT
  rw [show Blk.portfolio + 1 = 4 from rfl] at vc ve va fitE
  rw [show Blk.pool + 1 = 1 from rfl] at vl vt fitT
  rw [show Blk.shareMint + 1 = 2 from rfl] at ord vt fitT
  have hz := setting_ok rv
  have low (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : z.mem y = m.mem y := wv.mem y (.inr (by omega))
  have keptz := kept.low hz low
  have spz := congrArg UInt64.toNat wv.sp
  have rz : Ran 4096 s z := ⟨fun y l l' => (wv.mem y (.inr (by omega))).trans (rm.mem y l l'), by omega, by omega⟩
  have slotz (j : UInt64) (l : j.toNat < 21) : role z arr j = role s arr j := i.same rz j l
  have ne {j k : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (mk : k ∈ ks) : role s arr j ≠ role s arr k := fun q =>
    h k mk (congrArg (fun x => readPubkey s (x + 8)) q)
  have p1 := ac 1 (by decide)
  have req : Same (role s arr 14) s z := Same.trans (fun y my => afterFees_far s _ p1 (inside_far (i.apart 1 14 (by decide) (by
    decide)) (ne f.pool (by simp)).symm my))
    (keptz.spares _ (ac 14 (by decide)) (fun j l => f.spaced j 14 l (by decide)) fun _ j mj => f.request j (by revert j; simp))
  have way0 : (z.readU64 way = s.readU64 way) := rz.r64 (by omega) (by omega)
  have wayz (o : UInt64) (l : o.toNat ≤ 32) : z.readU64 (way + o) = s.readU64 (way + o) := by
    have : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact rz.r64 (by omega) (by omega)
  have en : Entry z arr way v 0 := by
    refine ⟨i.keep rz, ⟨by omega, h4, ?_, ?_, ?_, ?_, ?_⟩, ⟨by omega, by omega⟩, by omega, ?_, ?_, ?_, ?_, fun n => absurd rfl n⟩
    · rw [way0, slotz 11 (by decide)]; exact e.party.token
    · rw [wayz _ (by decide), slotz 1 (by decide)]; exact e.party.pool
    · rw [wayz _ (by decide), slotz 15 (by decide)]; exact e.party.owner
    · rw [wayz _ (by decide), slotz 14 (by decide)]; exact e.party.request
    · rw [wayz _ (by decide), slotz 20 (by decide)]; exact e.party.lot
    · rw [slotz 14 (by decide), LpCollected.byte_at req (ac 14 (by decide)) (by decide)]; exact e.kind
    · rw [slotz 14 (by decide), LpCollected.byte_at req (ac 14 (by decide)) (by decide)]; exact e.pending
    · rw [slotz 14 (by decide), slotz 1 (by decide)]; exact (ne f.pool (by simp)).symm
    · rw [slotz 20 (by decide), slotz 1 (by decide)]; exact (ne f.pool (by simp)).symm
  have r64 (o : UInt64) (l : o.toNat ≤ 4096) : z.readU64 (role s arr 14 + 88 + o) = s.readU64 (role s arr 14 + 88 + o) :=
    req.word (ac 14 (by decide)) l
  have rfl' : z.readU8 (role s arr 14 + 88 + Req.flags) = s.readU8 (role s arr 14 + 88 + Req.flags) := LpCollected.byte_at req
    (ac 14 (by decide)) (by decide)
  obtain ⟨out, h⟩ := execute_runs en (by omega) (by rw [slotz 14 (by decide), slotz 20 (by decide), rfl']; exact e.own)
  have acz (j : UInt64) (l : j.toNat < 13) : acct z (arr + 8) j = acct s (arr + 8) j := bs.same rz l
  have giv : giving (role z arr) = giving (role s arr) := by
    funext x; unfold giving
    rw [slotz 11 (by decide), slotz 19 (by decide), slotz 2 (by decide), slotz 17 (by decide), slotz 1 (by decide)]
  have red (x y p o : UInt64) : redemption (acct z (arr + 8)) (role z arr) x y p o = redemption (acct s (arr + 8))
    (role s arr) x y p o := by
    unfold redemption
    rw [burns_same acz, slotz 19 (by decide), slotz _ (by unfold paidTo; split <;> decide), LpCohortSettled.withdrawals_same acz]
  rw [giv, red, slotz 14 (by decide), r64 _ (by decide)] at h
  refine ⟨⟨z.readU64 (v + PoolVal.positioned), out, m⟩, h.1, fun x t run => ?_⟩
  obtain ⟨cho, h2⟩ := h.2 x t run
  refine ⟨v, z, ⟨reach, rv, rfl, cho, run⟩, ?_⟩
  rcases h2 with ⟨back, z', us', hz', ret⟩ | ⟨go, dec, z', us', hz', en', chk, st⟩
  · have low' (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : z'.mem y = z.mem y := us'.mem y (by omega)
    have slot' (j : UInt64) (l : j.toNat < 21) : role z' arr j = role s arr j := (en.input.same us'.ran j l).trans (slotz j l)
    refine .inl ⟨back, ?_, fun taker => reverted_of e (keptz.low hz' low') (en.input.keep us'.ran) slot' ret taker⟩
    obtain ⟨d, y, ret⟩ := ret
    have q := ret.whole
    rw [slot' 14 (by decide)] at q
    have eq := (us'.word (near (s := z) (ac 14 (by decide)) (by omega)).2 (o := Req.amount) (by decide)).trans (r64 _ (by decide))
    rw [eq] at q
    exact q
  refine .inr ⟨go, ⟨⟨w, fun y l => wm y (.inr (by omega)), fun j l => ?_, wp⟩, ⟨?_, ?_⟩, ?_, fitE,
    fitT, ?_, chk.whole, ?_⟩, fun payee => ?_⟩
  · have ej : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
    have e9 : (arr + 8 + 8 * j).toNat = arr.toNat + 8 + 8 * j.toNat := by rw [plus (by omega), e8, ej]
    exact (read64_same (by omega) fun y b _ => wm y (.inr (by omega))).trans (bs.same rm l)
  · refine (Same.trans (fun y my => afterFees_far s _ p1 (inside_far (i.apart 1 2 (by decide) (by decide))
      (ne f.pool (by simp)).symm my))
      (kept.spares _ (ac 2 (by decide)) (fun j l => f.spaced j 2 l (by decide)) fun _ j mj => f.mint j (by revert j; simp))).word
        (ac 2 (by decide)) (o := mintSupply) (by decide)
  · exact fee_words (g := ⟨place, later, reward, lp, buffer, 0, out, m⟩) p1 kept f (by unfold Calm; decide)
  · exact fee_words (g := ⟨place, later, reward, lp, buffer, 0, out, m⟩) p1 kept f (by unfold Calm; decide)
  · rw [r64 Req.minOut (by decide), r64 Req.maxForfeit (by decide), rfl', ord, vt, ve, va] at dec
    exact dec
  · have l := chk.least
    have : (v + PoolVal.capital).toNat = v.toNat + 24 := plus (n := 24) (by simp; omega)
    rw [us'.r64 (by omega) (by omega), vc] at l
    exact l
  · have low' (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : z'.mem y = z.mem y := us'.mem y (by omega)
    have word' (o : UInt64) (l : o.toNat ≤ 64) : z'.readU64 (v + o) = z.readU64 (v + o) := by
      have : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
      exact us'.r64 (by omega) (by omega)
    exact executed_of (g := ⟨place, later, reward, lp, buffer, z.readU64 (v + PoolVal.positioned), out, m⟩) e (keptz.low hz' low')
      (fun j l => (en.input.same us'.ran j l).trans (slotz j l)) (fun y l => (low' y l).trans (low y l))
        ((word' _ (by decide)).trans ord) ((word' _ (by decide)).trans vc)
      en' chk st payee

end PerpUpG0004.LpExecuted
