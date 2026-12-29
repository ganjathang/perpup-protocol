/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The redemption of shares, `Wrapper.redeem`, for given values of the pool: the burn, the shares that go back, the payment out
  of the pool's capital, and what the run leaves behind in the pool and the request. Nothing is assumed about what the Token
  program or Core write. Where a statement says what stays, its premises are about the entry: the lengths that the state
  records (`Lengths`), and the layout and the keys of the accounts (`Layout`).
-/
import PerpUpG0004.LpRedeemSteps

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRedeemed

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages PerpUpG0004.LpRedeemSteps
open PerpUpG0004.LpAccounts (role held)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Lengths housed_slots Same Spaced Slots)

/-- What the redemption begins with: the 20 accounts at `arr`, the words at `way`, the values at `v` below them, and a pending
    request to redeem that is not the pool. -/
structure Entry (s : SvmState) (arr way v : UInt64) : Prop where
  input : Input s arr 20
  party : Party s arr way
  values : s.stackSp.toNat ≤ v.toNat ∧ v.toNat + 56 ≤ way.toNat
  stack : 1760 ≤ s.stackSp.toNat
  kind : s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0
  pending : s.readU8 (role s arr 14 + 88 + Req.state) = 0
  request : role s arr 14 ≠ role s arr 1

/-- The position of the account that the payment goes to: the deposit escrow if it stays owed, otherwise the owner's quote
    account. A payment of zero moves nothing; the position is then 18. -/
def paidTo (owed pay : UInt64) : UInt64 := if owed = pay then 18 else 16

/-- The order that gives shares back: `amount` shares out of the share escrow into the owner's share account. None goes out for
    zero shares. -/
def giving (a : UInt64 → UInt64) (amount : UInt64) : List Calls := if amount = 0 then [] else [Asks ⟨a 11, a 19, a 2, a 17, a 1,
    amount⟩]

/-- The orders of a redemption: the burn of the shares out of the share escrow, the shares that go back, and the payment. -/
def redemption (P a : UInt64 → UInt64) (positioned burned back pay owed : UInt64) : List Calls :=
  Placed (burns P (a 19) burned) :: (giving a back ++
    if pay = 0 then [] else [Placed (withdrawals P positioned (a (paidTo owed pay)) pay)])

/-- The shares that the request asks to redeem. -/
def askedFor (s : SvmState) (arr : UInt64) : UInt64 := s.readU64 (role s arr 14 + 88 + Req.amount)

/-- The states of an accepted run: `u` after the program's own words, `y` after the burn, `w` after the shares that go back, `x`
    after the payment. `left` of the shares that are not burned stay owed. -/
structure Stages (s t : SvmState) (arr v pay burned owed left : UInt64) (u y w x : SvmState) : Prop where
  noted : Noted s u (role s arr 1) (role s arr 14) owed left (askedFor s arr)
  burnt : Sent 416 (burns (acct s (arr + 8)) (role s arr 19) burned) u y
  burned_ : s.readU64 (v + PoolVal.total) - y.readU64 (role s arr 2 + 88 + mintSupply) = burned
  handed : Handing (role s arr 19) (role s arr 2) (role s arr 17) (role s arr 1) (askedFor s arr - burned - left) y w
  paid : pay = 0 ∧ x = w ∨ pay ≠ 0 ∧
    Withdrawn (acct s (arr + 8)) (s.readU64 (v + PoolVal.positioned)) (role s arr (paidTo owed pay))
      (s.readU64 (v + PoolVal.capital)) pay w x
  closed : Closing x t (role s arr 14) (role s arr 15)

/-- What an accepted run has checked, whatever the called programs did. -/
structure Granted (s : SvmState) (arr v pay burned owed left : UInt64) : Prop where
  /-- The payment stays owed as a whole or not at all, and it is not owed only if the owner's quote account can take it. -/
  whole : owed = 0 ∨ owed = pay
  usable : owed ≠ pay → Usable s (role s arr 16) (readPubkey s (role s arr 10 + 8)) (readPubkey s (role s arr 15 + 8))
  /-- The same holds for the shares that are not burned and the owner's share account. -/
  wholeLeft : left = 0 ∨ left = askedFor s arr - burned
  usableLeft : left ≠ askedFor s arr - burned → Usable s (role s arr 17) (readPubkey s (role s arr 2 + 8))
    (readPubkey s (role s arr 15 + 8))
  least : pay ≤ s.readU64 (v + PoolVal.capital)
  waits : askedFor s arr ≤ s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)
  owedFits : (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat + owed.toNat < 2 ^ 64
  leftFits : (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat + left.toNat < 2 ^ 64

section
variable {s t u y x : SvmState} {arr way v pay burned owed left shares : UInt64}

/-- The program's own words leave the used stack as it is. -/
theorem noted_low (e : Entry s arr way v) (n : Noted s u (role s arr 1) (role s arr 14) owed left shares)
    {p : UInt64} (h : p.toNat + 8 ≤ ACC_MEM_LO.toNat) : u.readU64 p = s.readU64 p := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := (e.input.acc 1 (by decide)).1; have a14 := (e.input.acc 14 (by decide)).1
  exact read64_same (by omega) fun b _ _ => n.far b (.inl (by unfold role; omega)) (.inl (by unfold role; omega))

theorem noted_slot (e : Entry s arr way v) (n : Noted s u (role s arr 1) (role s arr 14) owed left shares)
    (i : UInt64) (l : i.toNat < 20) :
    u.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  exact noted_low e n (by omega)

theorem noted_input (e : Entry s arr way v) (n : Noted s u (role s arr 1) (role s arr 14) owed left shares) : Input u arr 20 where
  low := by rw [n.sp]; exact e.input.low
  high := e.input.high
  acc i l := by rw [noted_slot e n i l]; exact e.input.acc i l
  apart i j l m := by rw [noted_slot e n i l, noted_slot e n j m]; exact e.input.apart i j l m

theorem withdrawn_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) {positioned dest free amount : UInt64}
    (k : Withdrawn P positioned dest free amount y x) :
    Withdrawn Q positioned dest free amount y x := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  rw [withdrawals_same h] at k1
  rw [h Blk.portfolio (by decide)] at k3
  exact ⟨k1, k2, k3, k4⟩

/-- The orders and the closing, behind the program's own words. -/
theorem tail_runs (e : Entry s arr way v) (n : Noted s u (role s arr 1) (role s arr 14) owed left (askedFor s arr))
    (whole : owed = 0 ∨ owed = pay) :
    Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned)) burned (askedFor s arr - burned - left)
        pay owed)
      (fun t => ∃ y w x, Stages s t arr v pay burned owed left u y w x) (do
        changeShares (arr + 8) (role s arr 19) 8 burned
        SolanaM.require ((← loadU64 v PoolVal.total) - (← supply (role s arr 2)) == burned) errAccounting
        payAsset way (role s arr 19) (role s arr 17) (role s arr 2) (askedFor s arr - burned - left)
        withdraw (arr + 8) v (if owed == 0 then role s arr 16 else role s arr 18) pay
        closeEnded way) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.low; have h2 := e.input.high; have h3 := e.party.high; have h4 := e.values; have h5 := e.stack
  have h6 := e.party.low
  have iu := noted_input e n
  have bu := block_of iu (by decide)
  have slotu := noted_slot e n
  have su := congrArg UInt64.toNat n.sp
  have a (j : UInt64) (l : j.toNat < 20) : Account (role s arr j) := e.input.acc j l
  have acctu (j : UInt64) (l : j.toNat < 13) : acct u (arr + 8) j = acct s (arr + 8) j := by
    have e1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [acct_role, acct_role]; exact slotu _ (by omega)
  have burn := burn_runs (tokens := role s arr 19) (amount := burned) bu (a 19 (by decide))
    (by rw [acctu _ (by decide), acct_role]; exact a 2 (by decide)) (by omega)
  rw [burns_same acctu] at burn
  unfold redemption
  refine Runs.part (k := [_]) burn.1 fun _ y ey => ?_
  have sent := burn.2 _ _ ey
  have ran := sent.ran
  have q1 := ran.room; have q2 := ran.low
  have low1 {p : UInt64} (g1 : u.stackSp.toNat ≤ p.toNat) (g2 : p.toNat + 8 ≤ ACC_MEM_LO.toNat) : y.readU64 p = s.readU64 p :=
    (ran.r64 g1 g2).trans (noted_low e n g2)
  have at' (o : UInt64) (l : o.toNat ≤ 48) : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
  have wy (o : UInt64) (l : o.toNat ≤ 24) : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
  refine next_load64 <| .next fun _ _ l2 => next_require fun good => ?_
  steps [supply] at l2
  obtain ⟨rfl, q⟩ := l2
  obtain rfl := q.symm
  rw [low1 (by have := at' PoolVal.total (by decide); omega) (by have := at' PoolVal.total (by decide); have : PoolVal.total.toNat = 0 := rfl; omega)] at good
  -- the shares that go back
  have back := asset_runs (token := role s arr 11) (pool := role s arr 1) (source := role s arr 19) (mint := role s arr 2)
    (dest := role s arr 17) (amount := askedFor s arr - burned - left) (way := way) (b := y)
    ((low1 (by omega) (by omega)).trans e.party.token)
    ((low1 (by have := wy Way.pool (by decide); omega) (by have := wy Way.pool (by decide); have : Way.pool.toNat = 8 := rfl; omega)).trans
      e.party.pool) (by omega) (by omega) (by omega) (a 19 (by decide)) (a 2 (by decide)) (a 17 (by decide)) (a 1 (by decide))
  refine .part back.1 fun _ w ew => ?_
  have hand := back.2 _ _ ew
  have ran2 := ran.trans hand.ran
  have q3 := ran2.room; have q4 := ran2.low
  have low2 {p : UInt64} (g1 : u.stackSp.toNat ≤ p.toNat) (g2 : p.toNat + 8 ≤ ACC_MEM_LO.toNat) : w.readU64 p = s.readU64 p :=
    (ran2.r64 g1 g2).trans (noted_low e n g2)
  have acctw (j : UInt64) (l : j.toNat < 13) : acct w (arr + 8) j = acct s (arr + 8) j := (bu.same ran2 l).trans (acctu j l)
  have dest : (if owed == 0 then role s arr 16 else role s arr 18) = role s arr (paidTo owed pay) ∨ pay = 0 := by
    unfold paidTo
    by_cases z : pay = 0
    · exact .inr z
    refine .inl ?_
    rcases whole with rfl | rfl
    · rw [ite_eq_left (show ((0 : UInt64) == 0) = true from rfl), ite_eq_right (Ne.symm z)]
    · rw [ite_eq_right (by simpa using z), ite_eq_left rfl]
  have adest : Account (if owed == 0 then role s arr 16 else role s arr 18) := by
    split
    · exact a 16 (by decide)
    · exact a 18 (by decide)
  have wd := withdraw_checked (v := v) (amount := pay) (block_of (iu.keep ran2) (by decide)) adest (by omega)
  rw [withdrawals_same acctw,
    low2 (p := v + PoolVal.positioned) (by have := at' PoolVal.positioned (by decide); omega)
      (by have := at' PoolVal.positioned (by decide); have : PoolVal.positioned.toNat = 40 := rfl; omega),
    low2 (p := v + PoolVal.capital) (by have := at' PoolVal.capital (by decide); omega)
      (by have := at' PoolVal.capital (by decide); have : PoolVal.capital.toNat = 8 := rfl; omega)] at wd
  have orders : (if pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) (s.readU64 (v + PoolVal.positioned))
    (if owed == 0 then role s arr 16 else role s arr 18) pay)]) =
      if pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) (s.readU64 (v + PoolVal.positioned))
        (role s arr (paidTo owed pay)) pay)] := by
    rcases dest with d | z
    · rw [d]
    · rw [ite_eq_left z, ite_eq_left z]
  rw [orders] at wd
  rw [← List.append_nil (if pay = 0 then _ else _)]
  refine .part wd.1 fun _ x ex => .done fun _ t et => ⟨y, w, x, n, sent, eq_of_beq good, hand, ?_, ?_⟩
  · rcases wd.2 _ _ ex with ⟨z, rfl⟩ | ⟨z, k⟩
    · exact .inl ⟨z, rfl⟩
    · rcases dest with d | z'
      · rw [d] at k; exact .inr ⟨z, withdrawn_same acctw k⟩
      · exact absurd z' z
  · have rx : Ran 776 w x := by
      rcases wd.2 _ _ ex with ⟨-, rfl⟩ | ⟨-, k⟩
      · exact Ran.wide (Uses.refl _).ran (by decide)
      · exact k.sent.ran
    have back {p : UInt64} (g1 : u.stackSp.toNat ≤ p.toNat) (g2 : p.toNat + 8 ≤ ACC_MEM_LO.toNat) : x.readU64 p = s.readU64 p :=
      ((ran2.trans rx).r64 g1 g2).trans (noted_low e n g2)
    exact ended_ok et
      ((back (by have := wy Way.request (by decide); omega)
        (by have := wy Way.request (by decide); have : Way.request.toNat = 24 := rfl; omega)).trans e.party.request)
      ((back (by have := wy Way.owner (by decide); omega)
        (by have := wy Way.owner (by decide); have : Way.owner.toNat = 16 := rfl; omega)).trans e.party.owner)
      (a 14 (by decide)) (a 15 (by decide)) (e.input.apart 14 15 (by decide) (by decide))
end

/-- **The run of a redemption.** -/
theorem redeem_runs {s : SvmState} {arr way v pay burned : UInt64} (e : Entry s arr way v) :
    ∃ owed left, Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned)) burned
        (askedFor s arr - burned - left) pay owed)
      (fun t => Granted s arr v pay burned owed left ∧ ∃ u y w x, Stages s t arr v pay burned owed left u y w x)
      (redeem arr way v pay burned) s := by
  have a (j : UInt64) (l : j.toNat < 20) : Account (role s arr j) := e.input.acc j l
  have a1 := a 1 (by decide); have a14 := a 14 (by decide)
  have d1 : Aside (role s arr 1) (role s arr 14) := e.input.apart 1 14 (by decide) (by decide)
  suffices all : ∃ g : UInt64 × UInt64, Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned)) burned
        (askedFor s arr - burned - g.2) pay g.1)
      (fun t => Granted s arr v pay burned g.1 g.2 ∧ ∃ u y w x, Stages s t arr v pay burned g.1 g.2 u y w x)
      (redeem arr way v pay burned) s by
    obtain ⟨g, k⟩ := all
    exact ⟨g.1, g.2, k⟩
  unfold redeem
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 => Runs.pass fun _ _ l5 =>
    Runs.pass fun _ _ l6 => Runs.pass fun _ _ l7 => ?_
  obtain ⟨rfl, q⟩ := LpRuns.dataAt_ok l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l4
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l5
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l6
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l7
  obtain rfl := q.symm
  dsimp only
  refine Runs.pass fun _ _ l8 => Runs.pass fun owed _ ow => Runs.pass fun left _ ow' => ⟨⟨owed, left⟩, ?_⟩
  obtain ⟨rfl, q⟩ := acc_ok.mp l8
  obtain rfl := q.symm
  obtain ⟨q, whole, good⟩ := owed_ok ow
  obtain rfl := q.symm
  obtain ⟨q, whole', good'⟩ := owed_ok ow'
  obtain rfl := q.symm
  rw [e.party.owner] at good good'
  refine .next fun _ u rec' => ?_
  obtain ⟨fit, fit', least, eu⟩ := record_ok rec' e.party.pool e.party.request a1 a14 d1 e.request e.kind
  have n : Noted s u (role s arr 1) (role s arr 14) owed left (askedFor s arr) := by
    rw [eu]; exact noted_of s a1 a14 d1 e.request
  have k := tail_runs (pay := pay) (burned := burned) e n whole
  refine ⟨k.1, fun x t run => ?_⟩
  obtain ⟨y, w, x', st⟩ := k.2 x t run
  refine ⟨⟨whole, good, whole', good', ?_, least, fit, fit'⟩, u, y, w, x', st⟩
  rcases st.paid with ⟨z, -⟩ | ⟨-, w⟩
  · rw [z]; exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  · exact w.least

/-! ### What the run leaves -/

theorem less_of {a b c : UInt64} (h : a - b = c) : b = a - c := by
  subst h
  have e : a = b + (a - b) := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
  exact (UInt64.add_sub_cancel b (a - b)).symm.trans (congrArg (· - (a - b)) e.symm)

theorem more_of {a b c : UInt64} (h : a - b = c) : a = b + c := by
  subst h
  rw [UInt64.add_comm, UInt64.sub_add_cancel]

/-- The premises about the accounts that no check gives: the accounts satisfy `Spaced`, and the listed keys differ. `d` is the
    position of the account that is paid, `back` the number of shares that go back: the owner's share account, 17, matters only
    if there are any. -/
structure Layout (room : UInt64 → Nat) (s : SvmState) (arr d back : UInt64) : Prop where
  spaced : Spaced room s arr 20
  pool : KeyApart s arr 1 [2, 4, 9, 14, 19, d]
  mint : KeyApart s arr 2 [4, 9, 14, 19, d]
  portfolio : KeyApart s arr 4 [14, 19]
  request : KeyApart s arr 14 [2, 4, 9, 19, d]
  paid : KeyApart s arr d [19]
  shares : back ≠ 0 → KeyApart s arr 17 [1, 2, 4, 14, d]

/-- The header of the account at `x` except the lamports: flags, key, owner and length are in `t` as in `s`. -/
def Heading (x : UInt64) (s t : SvmState) : Prop := ∀ b : UInt64, x.toNat ≤ b.toNat → b.toNat < x.toNat + 88 →
  ¬ (x.toNat + 72 ≤ b.toNat ∧ b.toNat < x.toNat + 80) → t.mem b = s.mem b

theorem heading_of {x : UInt64} {s t : SvmState} (h : Same x s t) : Heading x s t :=
  fun b l r n => h b ⟨l, by omega, by omega⟩

theorem Heading.trans {x : UInt64} {s t u : SvmState} (h : Heading x s t) (k : Heading x t u) : Heading x s u :=
  fun b l r n => (k b l r n).trans (h b l r n)

/-- What holds besides in an accepted run, if the state records the lengths of the accounts (`Lengths`) and they have the
    `Layout`. The words at `v` are supplied: that they are the supply and the capital of the accounts is not said here, it follows
    where `readValues` has written them (`LpExecuted`). -/
structure Redeemed (room : UInt64 → Nat) (s t : SvmState) (arr v pay burned owed left : UInt64) : Prop where
  /-- The supply is the shares that the run started from, less the burned ones, as a 64-bit word. -/
  supply : t.readU64 (role s arr 2 + 88 + mintSupply) = s.readU64 (v + PoolVal.total) - burned
  /-- A payment comes out of the pool's capital. Without one, the capital is as it was. -/
  capital : pay ≠ 0 → capitalOf t (role s arr 4) = s.readU64 (v + PoolVal.capital) - pay
  idle : pay = 0 → capitalOf t (role s arr 4) = capitalOf s (role s arr 4)
  /-- The balance of the account that is paid rises by the payment, as a 64-bit word. -/
  gain : held t (role s arr (paidTo owed pay)) = held s (role s arr (paidTo owed pay)) + pay
  pending : t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares) = s.readU64
    (role s arr 1 + 88 + Pool.pendingRedeemShares) - askedFor s arr
  owesQuote : t.readU64 (role s arr 1 + 88 + Pool.owedQuote) = s.readU64 (role s arr 1 + 88 + Pool.owedQuote) + owed
  owesShares : t.readU64 (role s arr 1 + 88 + Pool.owedShares) = s.readU64 (role s arr 1 + 88 + Pool.owedShares) + left
  /-- Every other word of the first 4,104 bytes of the pool. -/
  words : ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat) →
    t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)
  /-- The request is closed if nothing stays owed. Otherwise it is a receipt for the payment and the shares that stay owed, and
      the rest of it is as it was. -/
  closed : owed = 0 ∧ left = 0 → ClosedRequest t (role s arr 14)
  receipt : ¬ (owed = 0 ∧ left = 0) → t.readU8 (role s arr 14 + 88 + Req.state) = 3 ∧
    t.readU64 (role s arr 14 + 88 + Req.owedQuote) = owed ∧ t.readU64 (role s arr 14 + 88 + Req.owedShares) = left ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (role s arr 14 + 88 + q) = s.readU8
      (role s arr 14 + 88 + q)
  /-- Every account beside the 20 keeps the bytes `Inside` it. If the instruction names it, its key must be none of the listed
      ones; the owner's share account is among them only if shares go back. -/
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 20 → Beside room (role s arr i) x) →
    ((∃ i : UInt64, i.toNat < 20 ∧ x = role s arr i) → ∀ j ∈ [1, 2, 4, 9, 14, 19, paidTo owed pay], readPubkey s
      (x + 8) ≠ readPubkey s (role s arr j + 8)) →
    (askedFor s arr - burned - left ≠ 0 → (∃ i : UInt64, i.toNat < 20 ∧ x = role s arr i) →
      readPubkey s (x + 8) ≠ readPubkey s (role s arr 17 + 8)) → Same x s t
  /-- The pool keeps its owner and its length. -/
  head : Heading (role s arr 1) s t

/-- The accounts of the instruction, and those at the positions `js`. -/
abbrev Roles (s : SvmState) (arr : UInt64) : UInt64 → Prop := LpFigures.Roles 20 s arr
abbrev Among (s : SvmState) (arr : UInt64) (js : List UInt64) : UInt64 → Prop := LpFigures.Among s arr js

section
variable {room : UInt64 → Nat} {s t u y w x : SvmState} {arr way v pay burned owed left shares : UInt64}

/-- The program's own words leave the header of every account of the instruction, and so its key and length. -/
theorem noted_header (n : Noted s u (role s arr 1) (role s arr 14) owed left shares) {z : UInt64}
    (d : ∀ i : UInt64, i.toNat < 20 → Aside (role s arr i) z) (b : UInt64) (l : z.toNat ≤ b.toNat) (r : b.toNat < z.toNat + 88) :
      u.mem b = s.mem b := by
  have off (i : UInt64) (l' : i.toNat < 20) : b.toNat < (role s arr i).toNat + 88 ∨ (role s arr i).toNat + 10328 ≤ b.toNat := by
    rcases d i l' with q | q | q
    · rw [q]; omega
    · omega
    · omega
  exact n.far b (off 1 (by decide)) (off 14 (by decide))

theorem noted_housed (n : Noted s u (role s arr 1) (role s arr 14) owed left shares) (h : Housed room (Roles s arr) s) :
    Housed room (Roles s arr) u ∧ ∀ z, Roles s arr z → readPubkey u (z + 8) = readPubkey s (z + 8) := by
  have hd {z : UInt64} (m : Roles s arr z) := noted_header n (z := z) fun i l => (h.beside _ z ⟨i, l, rfl⟩ m).1
  refine ⟨h.moved n.setting fun z m => ?_, fun z m => address_same (h.accounts z m) fun b r => hd m b (by have := r.1; omega) (by
    have := r.2; omega)⟩
  have big := (h.accounts z m).2
  have e80 : (z + 80).toNat = z.toNat + 80 := plus (by simp; omega)
  exact read64_same (by omega) fun b l r => hd m b (by omega) (by omega)

/-- What the program's own words leave alone. -/
theorem noted_same (n : Noted s u (role s arr 1) (role s arr 14) owed left shares) {z : UInt64}
    (d : ∀ i : UInt64, i.toNat < 20 → Aside (role s arr i) z) (n1 : z ≠ role s arr 1) (n2 : z ≠ role s arr 14) : Same z s u :=
  fun b mb => n.far b (inside_far (d 1 (by decide)) n1 mb) (inside_far (d 14 (by decide)) n2 mb)

/-- **From the stages to the result.** -/
theorem redeemed_of (e : Entry s arr way v) (h : Stages s t arr v pay burned owed left u y w x) (lens : Lengths room s arr 20)
    (lay : Layout room s arr (paidTo owed pay) (askedFor s arr - burned - left)) :
    Redeemed room s t arr v pay burned owed left := by
  have housed : Housed room (Roles s arr) s := housed_slots e.input lay.spaced lens
  obtain ⟨hu, names⟩ := noted_housed h.noted housed
  have hd : (paidTo owed pay).toNat < 20 := by unfold paidTo; split <;> decide
  have acctOf (j : UInt64) : acct s (arr + 8) j = role s arr (j + 1) := acct_role s arr j
  have a (j : UInt64) (l : j.toNat < 20) : Account (role s arr j) := e.input.acc j l
  have nk {j k : UInt64} (kj : readPubkey s (role s arr j + 8) ≠ readPubkey s (role s arr k + 8)) : role s arr j ≠ role s arr k :=
    fun q => kj (congrArg (fun z => readPubkey s (z + 8)) q)
  have ne {j k : UInt64} {js : List UInt64} (kj : KeyApart s arr j js) (m : k ∈ js) : role s arr j ≠ role s arr k := nk (kj k m)
  generalize eb : askedFor s arr - burned - left = back at *
  -- the burn
  have l1 : Lets room (Roles s arr) (Among s arr [2, 19]) u y := by
    refine Lets.sent h.burnt hu ?_ ?_
    all_goals simp only [burns, acctOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨⟨19, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩
    · exact ⟨fun _ => ⟨19, by decide, rfl⟩, fun _ => ⟨2, by decide, rfl⟩, fun no => absurd rfl no⟩
  -- the shares that go back
  have l3 : Lets room (Roles s arr) (fun z => back ≠ 0 ∧ (z = role s arr 19 ∨ z = role s arr 17)) y w := by
    have k := h.handed
    rw [eb] at k
    refine k.lets room (Roles s arr) l1.housed ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨19, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨17, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩
  -- the payment
  have l2 : Lets room (Roles s arr) (Among s arr [4, 9, paidTo owed pay]) w x := by
    rcases h.paid with ⟨-, rfl⟩ | ⟨-, k⟩
    · exact Lets.low l3.housed rfl fun _ _ => rfl
    · refine Lets.sent k.sent l3.housed (fun z mz => ?_) fun z mz => ?_
      all_goals
        simp only [withdrawals, deposits, acctOf] at mz
        have mz := List.mem_append.mp mz
        rcases mz with mz | mz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mz
        rcases mz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨_, hd, rfl⟩ | exact ⟨_, by decide, rfl⟩
      · split at mz
        · cases mz
        · rw [List.mem_singleton] at mz; subst mz; exact ⟨_, by decide, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mz
        rcases mz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro no <;>
          first | exact absurd rfl no | exact ⟨4, by simp, rfl⟩ | exact ⟨9, by simp, rfl⟩ | exact ⟨paidTo owed pay, by simp, rfl⟩
      · split at mz
        · cases mz
        · rw [List.mem_singleton] at mz; subst mz; intro no; exact absurd rfl no
  have n1 := l1.names
  have n3 := l3.names
  have b1 {z : UInt64} (az : Account z) (bz : ∀ i : UInt64, i.toNat < 20 → Beside room (role s arr i) z) (kz : Roles s arr z →
    ∀ j ∈ [(2 : UInt64), 19], readPubkey s (z + 8) ≠ readPubkey s (role s arr j + 8)) :
      Same z u y := l1.spares z az (by rintro _ ⟨i, l, rfl⟩; exact bz i l) fun m => by
    rintro _ ⟨j, mj, rfl⟩
    have lj : j.toNat < 20 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at mj; rcases mj with rfl | rfl <;> decide
    rw [names z m, names _ ⟨j, lj, rfl⟩]; exact kz m j mj
  have b3 {z : UInt64} (az : Account z) (bz : ∀ i : UInt64, i.toNat < 20 → Beside room (role s arr i) z)
      (kz : back ≠ 0 → Roles s arr z → ∀ j ∈ [(17 : UInt64), 19], readPubkey s (z + 8) ≠ readPubkey s (role s arr j + 8)) :
      Same z y w := l3.spares z az (by rintro _ ⟨i, l, rfl⟩; exact bz i l) fun m => by
    rintro _ ⟨some', rfl | rfl⟩
    · rw [n1 z m, n1 _ ⟨19, by decide, rfl⟩, names z m, names _ ⟨19, by decide, rfl⟩]; exact kz some' m 19 (by simp)
    · rw [n1 z m, n1 _ ⟨17, by decide, rfl⟩, names z m, names _ ⟨17, by decide, rfl⟩]; exact kz some' m 17 (by simp)
  have b2 {z : UInt64} (az : Account z) (bz : ∀ i : UInt64, i.toNat < 20 → Beside room (role s arr i) z)
      (kz : Roles s arr z → ∀ j ∈ [(4 : UInt64), 9, paidTo owed pay], readPubkey s (z + 8) ≠ readPubkey s (role s arr j + 8)) :
      Same z w x := l2.spares z az (by rintro _ ⟨i, l, rfl⟩; exact bz i l) fun m => by
    rintro _ ⟨j, mj, rfl⟩
    have lj : j.toNat < 20 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj; rcases mj with rfl | rfl | rfl <;> first | exact hd | decide
    rw [n3 z m, n3 _ ⟨j, lj, rfl⟩, n1 z m, n1 _ ⟨j, lj, rfl⟩, names z m, names _ ⟨j, lj, rfl⟩]; exact kz m j mj
  have sp (j : UInt64) (l : j.toNat < 20) : ∀ i : UInt64, i.toNat < 20 → Beside room (role s arr i) (role s arr j) := fun i l' =>
    lay.spaced i j l' l
  have k1 {j : UInt64} {js : List UInt64} (l : j.toNat < 20) (kj : KeyApart s arr j js) (sub : ∀ k ∈ [(2 : UInt64), 19], k ∈ js) :=
    b1 (a j l) (sp j l) fun _ k m => kj k (sub k m)
  have k2 {j : UInt64} {js : List UInt64} (l : j.toNat < 20) (kj : KeyApart s arr j js) (sub : ∀ k ∈ [(4 : UInt64), 9,
    paidTo owed pay], k ∈ js) := b2 (a j l) (sp j l) fun _ k m => kj k (sub k m)
  have k3 {j : UInt64} (l : j.toNat < 20) (kj : readPubkey s (role s arr j + 8) ≠ readPubkey s (role s arr 19 + 8))
      (mj : j ∈ [1, 2, 4, 14, paidTo owed pay]) := b3 (a j l) (sp j l) fun some' _ k m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact (lay.shares some' j mj).symm
    · exact kj
  -- the closing
  have shut {z : UInt64} (d : ∀ i : UInt64, i.toNat < 20 → Aside (role s arr i) z)
      (q2 : x.readU8 (role s arr 14 + 88 + Req.state) = 0 → z ≠ role s arr 14) : Same z x t :=
    h.closed.same (d 14 (by decide)) (d 15 (by decide)) q2
  have asideOf (j : UInt64) (l : j.toNat < 20) : ∀ i : UInt64, i.toNat < 20 → Aside (role s arr i) (role s arr j) := fun i l' =>
    (lay.spaced i j l' l).1
  -- the pool and the request
  have pool : Same (role s arr 1) u t := (((k1 (by decide) lay.pool (by simp)).trans (k3 (by decide) (lay.pool _ (by simp)) (by
    simp))).trans (k2 (by decide) lay.pool (by simp))).trans (shut (asideOf 1 (by decide)) fun _ => ne lay.pool (by simp))
  have req : Same (role s arr 14) u x := ((k1 (by decide) lay.request (by simp)).trans (k3 (by decide) (lay.request _ (by simp)) (by
    simp))).trans (k2 (by decide) lay.request (by simp))
  have p1 := a 1 (by decide); have p14 := a 14 (by decide); have p2 := a 2 (by decide); have p4 := a 4 (by decide); have pd := a _ hd
  have mint : Same (role s arr 2) y t := ((k3 (by decide) (lay.mint _ (by simp)) (by simp)).trans (k2 (by decide) lay.mint (by
    simp))).trans (shut (asideOf 2 (by decide)) fun _ => ne lay.mint (by simp))
  have pf : Same (role s arr 4) x t := shut (asideOf 4 (by decide)) fun _ => ne lay.portfolio (by simp)
  have d14 : role s arr (paidTo owed pay) ≠ role s arr 14 := (ne lay.request (k := paidTo owed pay) (by simp)).symm
  have dest : Same (role s arr (paidTo owed pay)) x t := shut (asideOf _ hd) fun _ => d14
  have dest0 : Same (role s arr (paidTo owed pay)) s w := ((noted_same h.noted (asideOf _ hd) (ne lay.pool (k :=
    paidTo owed pay) (by simp)).symm d14).trans
    (b1 pd (sp _ hd) fun _ k m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact (lay.mint _ (by simp)).symm
      · exact lay.paid _ (by simp))).trans (k3 hd (lay.paid _ (by simp)) (by simp))
  refine ⟨?_, fun z => ?_, fun z => ?_, ?_, (pool.word p1 (by decide)).trans h.noted.pending,
    (pool.word p1 (by decide)).trans h.noted.owesQuote, (pool.word p1 (by decide)).trans h.noted.owesShares,
    fun q l g => (pool.word p1 l).trans (h.noted.words q l g), fun z => ?_, fun z => ?_, fun z az bz kz kz' => ?_,
    fun b l r n => (heading_of pool b l r n).trans (noted_header h.noted (asideOf 1 (by decide)) b l r)⟩
  · exact (mint.word p2 (o := mintSupply) (by decide)).trans (less_of h.burned_)
  · refine (pf.word p4 (o := Pfl.capital) (by decide)).trans ?_
    rcases h.paid with ⟨zero, -⟩ | ⟨-, k⟩
    · exact absurd zero z
    · have cap := k.capital
      rw [acctOf] at cap
      exact cap
  · refine (pf.word p4 (o := Pfl.capital) (by decide)).trans ?_
    rcases h.paid with ⟨-, rfl⟩ | ⟨some', -⟩
    · refine (((noted_same h.noted (asideOf 4 (by decide)) (ne lay.pool (by simp)).symm (ne lay.portfolio (by simp))).trans
        (b1 p4 (sp 4 (by decide)) fun _ k m => ?_)).trans (k3 (by decide) (lay.portfolio _ (by simp)) (by simp))).word p4
          (o := Pfl.capital) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact (lay.mint _ (by simp)).symm
      · exact lay.portfolio _ (by simp)
    · exact absurd z some'
  · have et : held t (role s arr (paidTo owed pay)) = held x (role s arr (paidTo owed pay)) := dest.word pd (o := tokenAmount) (by
      decide)
    have es : held w (role s arr (paidTo owed pay)) = held s (role s arr (paidTo owed pay)) := dest0.word pd (o := tokenAmount) (by
      decide)
    rw [et]
    rcases h.paid with ⟨zero, rfl⟩ | ⟨-, k⟩
    · rw [es, zero, UInt64.add_zero]
    · have gain := k.gain
      rw [es] at gain
      exact more_of gain
  · refine h.closed.request_ ?_
    rw [LpAccounts.byte_at req p14 (by decide), h.noted.kept z _ (by decide)]
    exact e.pending
  · obtain ⟨r1, r2, r3, r4⟩ := h.noted.receipt z
    have st : x.readU8 (role s arr 14 + 88 + Req.state) = 3 := (LpAccounts.byte_at req p14 (by decide)).trans r1
    have k : Same (role s arr 14) u t := req.trans (shut (asideOf 14 (by decide)) fun q =>
      absurd (st.symm.trans q) (by decide))
    exact ⟨(LpAccounts.byte_at k p14 (by decide)).trans r1, (k.word p14 (by decide)).trans r2, (k.word p14 (by decide)).trans r3,
      fun q l g1 g2 => (LpAccounts.byte_at k p14 l).trans (r4 q l g1 g2)⟩
  · have d (i : UInt64) (l : i.toNat < 20) := (bz i l).1
    have off (j : UInt64) (l : j.toNat < 20) (m : j ∈ [1, 2, 4, 9, 14, 19, paidTo owed pay]) : z ≠ role s arr j := fun q =>
      kz ⟨j, l, q⟩ j m (by rw [q])
    refine ((((noted_same h.noted d (off 1 (by decide) (by simp)) (off 14 (by decide) (by simp))).trans
      (b1 az bz fun m k mk => kz m k (by revert k; simp))).trans (b3 az bz fun some' m k mk => ?_)).trans
      (b2 az bz fun m k mk => kz m k (by revert k; simp))).trans (shut d fun _ => off 14 (by decide) (by simp))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mk
    rcases mk with rfl | rfl
    · exact kz' (by rw [eb]; exact some') m
    · exact kz m _ (by simp)
end

/-- **The redemption of shares.** Whether it fails or not, it makes the orders of `redemption` in this sequence and no other; a
    run that fails may stop early. An accepted run has checked what `Granted` says, whatever the called programs did. If the state
    also records the lengths of the accounts at the entry (`Lengths`) and they have the `Layout`, `Redeemed` holds too. -/
theorem redeem_orders {s : SvmState} {arr way v pay burned : UInt64} (room : UInt64 → Nat) (e : Entry s arr way v) :
    ∃ owed left, Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned)) burned
        (askedFor s arr - burned - left) pay owed)
      (fun t => Granted s arr v pay burned owed left ∧ (Lengths room s arr 20 →
        Layout room s arr (paidTo owed pay) (askedFor s arr - burned - left) → Redeemed room s t arr v pay burned owed left))
      (redeem arr way v pay burned) s := by
  obtain ⟨owed, left, h⟩ := redeem_runs (pay := pay) (burned := burned) e
  refine ⟨owed, left, h.1, fun x t run => ?_⟩
  obtain ⟨c, _, _, _, _, k⟩ := h.2 x t run
  exact ⟨c, redeemed_of e k⟩

/-! ### What follows for an accepted redemption -/

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr v pay burned owed left : UInt64}

/-- **No share is lost**: the shares that are burned, those that go back and those that stay owed to the holder are together the
    shares that the request asked to redeem, as natural numbers, if no more are burned than were asked for. -/
theorem Granted.shares (c : Granted s arr v pay burned owed left) (some' : burned ≤ askedFor s arr) :
    burned.toNat + (askedFor s arr - burned - left).toNat + left.toNat = (askedFor s arr).toNat := by
  have l := UInt64.le_iff_toNat_le.mp some'
  have e : (askedFor s arr - burned).toNat = (askedFor s arr).toNat - burned.toNat := UInt64.toNat_sub_of_le _ _ some'
  rcases c.wholeLeft with rfl | rfl
  · rw [UInt64.sub_zero, e]; simp; omega
  · rw [UInt64.sub_self, e]; simp; omega

/-- The burned shares leave the supply as natural numbers, if they were no more than the shares that the run started from. The
    program does not check this: it compares 64-bit words, and the Token program refuses to burn more than there are. -/
theorem Redeemed.supply_less (h : Redeemed room s t arr v pay burned owed left) (some' : burned ≤ s.readU64 (v + PoolVal.total)) :
    (t.readU64 (role s arr 2 + 88 + mintSupply)).toNat + burned.toNat = (s.readU64 (v + PoolVal.total)).toNat := by
  have l := UInt64.le_iff_toNat_le.mp some'
  rw [h.supply, UInt64.toNat_sub_of_le _ _ some']
  omega

/-- The counters of the pool, as natural numbers. -/
theorem Redeemed.counts (h : Redeemed room s t arr v pay burned owed left) (c : Granted s arr v pay burned owed left) :
    (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat + (askedFor s arr).toNat =
        (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat ∧
      (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat =
        (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat + owed.toNat ∧
      (t.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat =
        (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat + left.toNat := by
  have l := UInt64.le_iff_toNat_le.mp c.waits
  refine ⟨?_, ?_, ?_⟩
  · rw [h.pending, UInt64.toNat_sub_of_le _ _ c.waits]; omega
  · rw [h.owesQuote, UInt64.toNat_add]; exact Nat.mod_eq_of_lt c.owedFits
  · rw [h.owesShares, UInt64.toNat_add]; exact Nat.mod_eq_of_lt c.leftFits

/-- **What stays owed stays covered.** If the deposit escrow, account 18, held at least the pending deposits and what the pool
    owes in quote, it does so afterwards. The premise `sum` is that its balance and the payment fit 64 bits; the program compares
    words. -/
theorem Redeemed.escrowed (h : Redeemed room s t arr v pay burned owed left) (c : Granted s arr v pay burned owed left)
    (some' : owed ≠ 0) (sum : (held s (role s arr 18)).toNat + pay.toNat < 2 ^ 64)
    (enough : (s.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat +
      (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤ (held s (role s arr 18)).toNat) :
    (t.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat + (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤
      (held t (role s arr 18)).toNat := by
  have e : owed = pay := c.whole.resolve_left some'
  have g := h.gain
  rw [show paidTo owed pay = 18 from ite_eq_left e] at g
  rw [h.words Pool.pendingDepositQuote (by decide) (by decide), (h.counts c).2.1, g, UInt64.toNat_add, Nat.mod_eq_of_lt sum, e]
  omega
end

end PerpUpG0004.LpRedeemed
