/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The redemption of shares, `Wrapper.redeem`, for given values of the pool: the burn, the payment out of the pool's capital,
  the shares that are locked instead, and what the run leaves behind in the pool, the request and the lot. Nothing is assumed
  about what the Token program or Core write. Where a statement says what stays, its premises are about the entry: the lengths
  that the state records (`Lengths`), and the layout and the keys of the accounts (`Layout`).
-/
import PerpUpG0004.LpRedeemSteps
import PerpUpG0004.LpCohortSettled

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRedeemed

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages PerpUpG0004.LpRedeemSteps
open PerpUpG0004.LpCollected (role held unpaid Covered)
open PerpUpG0004.LpCohortSettled (withdrawals_same)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Lengths housed_slots Same Spaced Slots Harmless Plain)

/-- What the redemption begins with: the 21 accounts at `arr` (the last one is the lot, or the request again), the words at `way`,
    the values at `v` below them, a pending request to redeem, and records that are not the pool's own. -/
structure Entry (s : SvmState) (arr way v lock : UInt64) : Prop where
  input : Input s arr 21
  party : Party s arr way
  values : s.stackSp.toNat ≤ v.toNat ∧ v.toNat + 72 ≤ way.toNat
  stack : 1232 ≤ s.stackSp.toNat
  kind : s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0
  pending : s.readU8 (role s arr 14 + 88 + Req.state) = 0
  request : role s arr 14 ≠ role s arr 1
  lot : role s arr 20 ≠ role s arr 1
  /-- Shares are locked into a lot of their own. -/
  reserved : lock ≠ 0 → role s arr 20 ≠ role s arr 14

/-- The position of the account that the payment goes to: the deposit escrow if it stays owed, otherwise the owner's quote
    account. A payment of zero moves nothing; the position is then 18. -/
def paidTo (owed pay : UInt64) : UInt64 := if owed = pay then 18 else 16

/-- The orders of a redemption: the burn of the shares out of the share escrow, and the payment. -/
def redemption (P a : UInt64 → UInt64) (positioned shares pay owed : UInt64) : List Calls :=
  Placed (burns P (a 19) shares) :: if pay = 0 then [] else [Placed (withdrawals P positioned (a (paidTo owed pay)) pay)]

/-- The states of an accepted run: `u` after the program's own words, `y` after the burn, `x` after the payment. -/
structure Stages (s t : SvmState) (arr way v pay lock owed : UInt64) (u y x : SvmState) : Prop where
  noted : Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock (s.readU64 (role s arr 14 + 88 + Req.amount))
  burnt : Sent 416 (burns (acct s (arr + 8)) (role s arr 19) (s.readU64 (role s arr 14 + 88 + Req.amount))) u y
  burned : s.readU64 (v + PoolVal.ordinary) - y.readU64 (role s arr 2 + 88 + mintSupply) = s.readU64
    (role s arr 14 + 88 + Req.amount)
  paid : pay = 0 ∧ x = y ∨ pay ≠ 0 ∧
    Withdrawn (acct s (arr + 8)) (s.readU64 (v + PoolVal.positioned)) (role s arr (paidTo owed pay))
      (s.readU64 (v + PoolVal.capital)) pay y x
  closed : Closing x t (if lock = 0 then role s arr 20 else role s arr 14) (role s arr 14) (role s arr 15)

/-- What an accepted run has checked, whatever the called programs did. -/
structure Granted (s : SvmState) (arr v pay lock owed : UInt64) : Prop where
  /-- The payment stays owed as a whole or not at all, and it is not owed only if the owner's quote account can take it. -/
  whole : owed = 0 ∨ owed = pay
  usable : owed ≠ pay → Usable s (role s arr 16) (readPubkey s (role s arr 10 + 8)) (readPubkey s (role s arr 15 + 8))
  least : pay ≤ s.readU64 (v + PoolVal.capital)
  waits : s.readU64 (role s arr 14 + 88 + Req.amount) ≤ s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)
  lockFits : (s.readU64 (role s arr 1 + 88 + Pool.lockedShares)).toNat + lock.toNat < 2 ^ 64
  owedFits : (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat + owed.toNat < 2 ^ 64

section
variable {s t u y x : SvmState} {arr way v pay lock owed shares : UInt64}

/-- The words of the used stack that the program does not write. -/
theorem noted_low (e : Entry s arr way v lock) (n : Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock shares)
    {p : UInt64}
    (h : p.toNat + 8 ≤ ACC_MEM_LO.toNat) (h' : p.toNat + 8 ≤ way.toNat + 32 ∨ way.toNat + 40 ≤ p.toNat) : u.readU64 p =
      s.readU64 p := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := (e.input.acc 1 (by decide)).1; have a14 := (e.input.acc 14 (by decide)).1; have a20 := (e.input.acc 20 (by decide)).1
  exact read64_same (by omega) fun b _ _ => n.far b (.inl (by unfold role; omega)) (.inl (by unfold role; omega)) (fun _ =>
    .inl (by unfold role; omega)) fun _ => by omega

theorem noted_slot (e : Entry s arr way v lock) (n : Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock shares)
    (i : UInt64) (l : i.toNat < 21) :
    u.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.high; have h2 := e.party.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  exact noted_low e n (by omega) (.inr (by omega))

theorem noted_input (e : Entry s arr way v lock) (n : Noted s u (role s arr 1) (role s arr 20)
    (role s arr 14) way owed lock shares) : Input u arr 21 where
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
theorem tail_runs (e : Entry s arr way v lock) (n : Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock
    (s.readU64 (role s arr 14 + 88 + Req.amount)))
    (whole : owed = 0 ∨ owed = pay) :
    Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned))
      (s.readU64 (role s arr 14 + 88 + Req.amount)) pay owed)
      (fun t => ∃ y x, Stages s t arr way v pay lock owed u y x) (do
        changeShares (arr + 8) (← acc arr 19) 8 (s.readU64 (role s arr 14 + 88 + Req.amount))
        SolanaM.require ((← loadU64 v PoolVal.ordinary) - (← supply (← acc arr 2)) == s.readU64
          (role s arr 14 + 88 + Req.amount)) errAccounting
        withdraw (arr + 8) v (if owed == 0 then role s arr 16 else role s arr 18) pay
        closeEnded way) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.low; have h2 := e.input.high; have h3 := e.party.high; have h4 := e.values; have h5 := e.stack
  have iu := noted_input e n
  have bu := block_of iu (by decide)
  have slotu := noted_slot e n
  have su := congrArg UInt64.toNat n.sp
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := e.input.acc j l
  have acctu (j : UInt64) (l : j.toNat < 13) : acct u (arr + 8) j = acct s (arr + 8) j := by
    have e1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [acct_role, acct_role]; exact slotu _ (by omega)
  refine .next fun _ _ l1 => ?_
  obtain ⟨rfl, q⟩ := acc_ok.mp l1
  obtain rfl := q.symm
  rw [slotu 19 (by decide)]
  have burn := burn_runs (tokens := role s arr 19) (amount := s.readU64 (role s arr 14 + 88 + Req.amount)) bu (a 19 (by decide))
    (by rw [acctu _ (by decide), acct_role]; exact a 2 (by decide)) (by omega)
  rw [burns_same acctu] at burn
  refine Runs.part (k := [_]) (l := if pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8))
    (s.readU64 (v + PoolVal.positioned)) (role s arr (paidTo owed pay)) pay)]) burn.1 fun _ y ey => ?_
  have sent := burn.2 _ _ ey
  have ran := sent.ran
  have q1 := ran.room; have q2 := ran.low
  have vals (o : UInt64) (l : o.toNat ≤ 64) : y.readU64 (v + o) = s.readU64 (v + o) := by
    have ev : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
    exact (ran.r64 (by omega) (by omega)).trans (noted_low e n (by omega) (.inl (by omega)))
  have sloty (i : UInt64) (l : i.toNat < 21) : y.readU64 (arr + 8 * i) = role s arr i := (iu.same ran i l).trans (slotu i l)
  have accty (j : UInt64) (l : j.toNat < 13) : acct y (arr + 8) j = acct s (arr + 8) j := (bu.same ran l).trans (acctu j l)
  refine next_load64 <| next_acc <| .next fun _ _ l2 => next_require fun good => ?_
  steps [supply] at l2
  obtain ⟨rfl, q⟩ := l2
  obtain rfl := q.symm
  rw [sloty 2 (by decide), vals _ (by decide)] at good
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
  have wd := withdraw_checked (v := v) (amount := pay) (block_of (iu.keep ran) (by decide)) adest (by omega)
  rw [withdrawals_same accty, vals _ (by decide), vals _ (by decide)] at wd
  have orders : (if pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) (s.readU64 (v + PoolVal.positioned))
    (if owed == 0 then role s arr 16 else role s arr 18) pay)]) =
      if pay = 0 then [] else [Placed (withdrawals (acct s (arr + 8)) (s.readU64 (v + PoolVal.positioned))
        (role s arr (paidTo owed pay)) pay)] := by
    rcases dest with d | z
    · rw [d]
    · rw [ite_eq_left z, ite_eq_left z]
  rw [orders] at wd
  rw [← List.append_nil (if pay = 0 then _ else _)]
  refine .part wd.1 fun _ x ex => .done fun _ t et => ⟨y, x, n, sent, eq_of_beq good, ?_, ?_⟩
  · rcases wd.2 _ _ ex with ⟨z, rfl⟩ | ⟨z, k⟩
    · exact .inl ⟨z, rfl⟩
    · rcases dest with d | z'
      · rw [d] at k; exact .inr ⟨z, withdrawn_same accty k⟩
      · exact absurd z' z
  · have rx : Ran 776 y x := by
      rcases wd.2 _ _ ex with ⟨-, rfl⟩ | ⟨-, k⟩
      · exact Ran.wide (Uses.refl _).ran (by decide)
      · exact k.sent.ran
    have back {p : UInt64} (g1 : way.toNat ≤ p.toNat) (g2 : p.toNat + 8 ≤ way.toNat + 40) : x.readU64 p = u.readU64 p :=
      ((ran.trans rx).r64 (by omega) (by omega))
    have o8 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
    have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
    have o32 : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
    refine ended_ok et ((back (by omega) (by omega)).trans ((noted_low e n (by omega) (.inl (by omega))).trans e.party.request))
      ((back (by omega) (by omega)).trans ((noted_low e n (by omega) (.inl (by omega))).trans e.party.owner))
        ((back (by omega) (by omega)).trans n.last)
      ?_ (a 14 (by decide)) (a 15 (by decide)) ?_ (e.input.apart 14 15 (by decide) (by decide)) ?_
    all_goals split
    · exact a 20 (by decide)
    · exact a 14 (by decide)
    · exact e.input.apart 20 15 (by decide) (by decide)
    · exact e.input.apart 14 15 (by decide) (by decide)
    · exact e.input.apart 20 14 (by decide) (by decide)
    · exact .inl rfl
end

/-- **The run of a redemption.** -/
theorem redeem_runs {s : SvmState} {arr way v pay lock : UInt64} (e : Entry s arr way v lock) :
    ∃ owed, Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned))
      (s.readU64 (role s arr 14 + 88 + Req.amount)) pay owed)
      (fun t => Granted s arr v pay lock owed ∧ ∃ u y x, Stages s t arr way v pay lock owed u y x) (redeem arr way v pay lock) s :=
        by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.low; have h2 := e.input.high; have h3 := e.party.high
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := e.input.acc j l
  have a1 := a 1 (by decide); have a14 := a 14 (by decide); have a20 := a 20 (by decide)
  have d1 : Aside (role s arr 1) (role s arr 14) := e.input.apart 1 14 (by decide) (by decide)
  have d2 : Aside (role s arr 20) (role s arr 1) := e.input.apart 20 1 (by decide) (by decide)
  have d3 : Aside (role s arr 20) (role s arr 14) := e.input.apart 20 14 (by decide) (by decide)
  unfold redeem
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 => Runs.pass fun _ _ l5 =>
    Runs.pass fun owed _ ow => ⟨owed, ?_⟩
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
  obtain ⟨q, whole, good⟩ := owed_ok ow
  obtain rfl := q.symm
  rw [e.party.owner] at good
  -- behind the lock
  suffices next : ∀ b, b = (if lock = 0 then s else lockedAs s (role s arr 20) (role s arr 1) (role s arr 14) way lock) →
    (s.readU64 (role s arr 1 + 88 + Pool.lockedShares)).toNat + lock.toNat < 2 ^ 64 →
      Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned))
        (s.readU64 (role s arr 14 + 88 + Req.amount)) pay owed)
        (fun t => Granted s arr v pay lock owed ∧ ∃ u y x, Stages s t arr way v pay lock owed u y x) (do
          recordEnd way owed 0
          changeShares (arr + 8) (← acc arr 19) 8 (s.readU64 (role s arr 14 + 88 + Req.amount))
          SolanaM.require ((← loadU64 v PoolVal.ordinary) - (← supply (← acc arr 2)) == s.readU64
            (role s arr 14 + 88 + Req.amount)) errAccounting
          withdraw (arr + 8) v (if owed == 0 then role s arr 16 else role s arr 18) pay
          closeEnded way) b by
    by_cases z : lock = 0
    · subst z
      rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true by decide)]
      exact next s (ite_eq_left rfl).symm (by simpa using UInt64.toNat_lt _)
    · rw [ite_eq_left (show (lock != 0) = true by simpa using z)]
      refine .next fun _ b lk => ?_
      obtain ⟨fit, eb⟩ := lock_ok lk e.party.lot rfl rfl (by omega) a20 a1 d2 e.lot
      exact next b (eb.trans (ite_eq_right z).symm) fit
  intro b eb fit
  obtain ⟨keepB, wordB⟩ := locked_same (s := s) (lock := lock) (way := way) a1 a20 a14 (by
    omega) d1 e.request d2 e.lot d3 e.reserved
  rw [← eb] at keepB wordB
  have lowB {p : UInt64} (h : p.toNat + 8 ≤ way.toNat + 32) : b.readU64 p = s.readU64 p := by
    subst eb
    split
    · rfl
    have ew : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
    unfold lockedAs
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), low_word a1 (by decide) (by omega), low_word a20 (by decide) (by omega),
      low_word a20 (by decide) (by omega), low_word a20 (by decide) (by omega)]
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
  refine .next fun _ u rec' => ?_
  obtain ⟨fit', least, eu⟩ := record_ok rec' ((lowB (by omega)).trans e.party.pool)
    ((lowB (by omega)).trans e.party.request) a1 a14 d1 e.request
    (by rw [LpCollected.byte_at keepB a14 (by decide)]; exact e.kind)
  rw [keepB.word a14 (o := Req.amount) (by decide)] at least eu
  rw [wordB _ (by decide) (by decide)] at fit' least
  have n : Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock (s.readU64 (role s arr 14 + 88 + Req.amount)) :=
    by
    rw [eu, eb]
    exact noted_of ⟨a1, a20, a14, by omega, ⟨d1, e.request⟩, ⟨d2, e.lot⟩, aside_symm d3⟩ e.reserved e.party.lot
  have k := tail_runs (pay := pay) e n whole
  refine ⟨k.1, fun x t run => ?_⟩
  obtain ⟨y, x', st⟩ := k.2 x t run
  refine ⟨⟨whole, good, ?_, least, fit, fit'⟩, u, y, x', st⟩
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
    position of the account that is paid. -/
structure Layout (room : UInt64 → Nat) (s : SvmState) (arr d : UInt64) : Prop where
  spaced : Spaced room s arr 21
  pool : KeyApart s arr 1 [2, 4, 9, 14, 19, 20, d]
  mint : KeyApart s arr 2 [4, 9, 14, 20, d]
  portfolio : KeyApart s arr 4 [14, 19, 20]
  request : KeyApart s arr 14 [2, 4, 9, 19, d]
  lot : KeyApart s arr 20 [2, 4, 9, 19, d]
  paid : KeyApart s arr d [19]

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
structure Redeemed (room : UInt64 → Nat) (s t : SvmState) (arr v pay lock owed : UInt64) : Prop where
  /-- The supply is the ordinary shares that the run started from, less the redeemed ones, as a 64-bit word. -/
  supply : t.readU64 (role s arr 2 + 88 + mintSupply) = s.readU64 (v + PoolVal.ordinary) - s.readU64
    (role s arr 14 + 88 + Req.amount)
  /-- A payment comes out of the pool's capital. Without one, the capital is as it was. -/
  capital : pay ≠ 0 → capitalOf t (role s arr 4) = s.readU64 (v + PoolVal.capital) - pay
  idle : pay = 0 → capitalOf t (role s arr 4) = capitalOf s (role s arr 4)
  /-- The balance of the account that is paid rises by the payment, as a 64-bit word. -/
  gain : held t (role s arr (paidTo owed pay)) = held s (role s arr (paidTo owed pay)) + pay
  locked : t.readU64 (role s arr 1 + 88 + Pool.lockedShares) = s.readU64 (role s arr 1 + 88 + Pool.lockedShares) + lock
  pending : t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares) = s.readU64
    (role s arr 1 + 88 + Pool.pendingRedeemShares) - s.readU64 (role s arr 14 + 88 + Req.amount)
  owes : t.readU64 (role s arr 1 + 88 + Pool.owedQuote) = s.readU64 (role s arr 1 + 88 + Pool.owedQuote) + owed
  /-- Every other word of the first 4,104 bytes of the pool, the shares that are owed among them. -/
  words : ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 504 ∨ 512 ≤ q.toNat) → (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat ∨ q =
    Pool.owedShares) →
    t.readU64 (role s arr 1 + 88 + q) = s.readU64 (role s arr 1 + 88 + q)
  /-- The request is closed if nothing stays owed. Otherwise it is a receipt for the payment, and the rest of it is as it was. -/
  closed : owed = 0 → ClosedRequest t (role s arr 14)
  receipt : owed ≠ 0 → t.readU8 (role s arr 14 + 88 + Req.state) = 3 ∧ t.readU64 (role s arr 14 + 88 + Req.owedQuote) = owed ∧
    t.readU64 (role s arr 14 + 88 + Req.owedShares) = 0 ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → t.readU8 (role s arr 14 + 88 + q) = s.readU8
      (role s arr 14 + 88 + q)
  /-- A lot into which nothing goes is closed. Otherwise it holds the shares locked, the epoch, and as its start the shares that
      were locked before. -/
  empty : lock = 0 → role s arr 20 ≠ role s arr 14 → Closed t (role s arr 20)
  lot : lock ≠ 0 → t.readU64 (role s arr 20 + 88 + Lot.epoch) = s.readU64 (role s arr 1 + 88 + Pool.lockEpoch) ∧
    t.readU64 (role s arr 20 + 88 + Lot.start) = s.readU64 (role s arr 1 + 88 + Pool.lockedShares) ∧
      t.readU64 (role s arr 20 + 88 + Lot.lock) = lock ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat < 16 ∨ 24 ≤ q.toNat) → (q.toNat < 88 ∨ 104 ≤ q.toNat) →
      t.readU8 (role s arr 20 + 88 + q) = s.readU8 (role s arr 20 + 88 + q)
  /-- Every account beside the 21 keeps the bytes `Inside` it. If the instruction names it, its key must be none of the listed
      ones. -/
  spares : ∀ x : UInt64, Account x → (∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) x) →
    ((∃ i : UInt64, i.toNat < 21 ∧ x = role s arr i) → ∀ j ∈ [1, 2, 4, 9, 14, 19, 20, paidTo owed pay], readPubkey s
      (x + 8) ≠ readPubkey s (role s arr j + 8)) → Same x s t
  /-- The pool keeps its owner and its length, and so does the lot into which shares go. -/
  heads : Heading (role s arr 1) s t ∧ (lock ≠ 0 → Heading (role s arr 20) s t)
  /-- The program itself makes no account but the request and the lot a lot or an epoch record: if no call does (`Harmless`), an
      account that is none in `s` is none in `t`. -/
  plain : ∀ (U : Pubkey) (x : UInt64), Slots s arr 21 x → x ≠ role s arr 14 → x ≠ role s arr 20 → Harmless U (Slots s arr 21) s x →
    Plain U s x → Plain U t x

def Roles (s : SvmState) (arr y : UInt64) : Prop := ∃ i : UInt64, i.toNat < 21 ∧ y = role s arr i
def Among (s : SvmState) (arr : UInt64) (js : List UInt64) (y : UInt64) : Prop := ∃ j ∈ js, y = role s arr j

section
variable {room : UInt64 → Nat} {s t u y x : SvmState} {arr way v pay lock owed shares : UInt64}

/-- The program's own words leave the header of every account of the instruction, and so its key and length. -/
theorem noted_header (e : Entry s arr way v lock) (n : Noted s u (role s arr 1) (role s arr 20)
    (role s arr 14) way owed lock shares) {z : UInt64} (az : Account z)
    (d : ∀ i : UInt64, i.toNat < 21 → Aside (role s arr i) z) (b : UInt64) (l : z.toNat ≤ b.toNat) (r : b.toNat < z.toNat + 88) :
      u.mem b = s.mem b := by
  have h2 := e.input.high; have h3 := e.party.high; have z1 := az.1
  have off (i : UInt64) (l' : i.toNat < 21) : b.toNat < (role s arr i).toNat + 88 ∨ (role s arr i).toNat + 10328 ≤ b.toNat := by
    rcases d i l' with q | q | q
    · rw [q]; omega
    · omega
    · omega
  exact n.far b (off 1 (by decide)) (off 14 (by decide)) (fun _ => off 20 (by decide)) fun _ => .inr (by omega)

theorem noted_housed (e : Entry s arr way v lock) (n : Noted s u (role s arr 1) (role s arr 20)
    (role s arr 14) way owed lock shares) (h : Housed room (Roles s arr) s) :
    Housed room (Roles s arr) u ∧ ∀ z, Roles s arr z → readPubkey u (z + 8) = readPubkey s (z + 8) := by
  have hd {z : UInt64} (m : Roles s arr z) := noted_header e n (h.accounts z m) fun i l => (h.beside _ z ⟨i, l, rfl⟩ m).1
  refine ⟨h.moved n.setting fun z m => ?_, fun z m => address_same (h.accounts z m) fun b r => hd m b (by have := r.1; omega) (by
    have := r.2; omega)⟩
  have big := (h.accounts z m).2
  have e80 : (z + 80).toNat = z.toNat + 80 := plus (by simp; omega)
  exact read64_same (by omega) fun b l r => hd m b (by omega) (by omega)

/-- What the program's own words leave alone. -/
theorem noted_same (e : Entry s arr way v lock) (n : Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock shares)
    {z : UInt64} (az : Account z)
    (d : ∀ i : UInt64, i.toNat < 21 → Aside (role s arr i) z) (n1 : z ≠ role s arr 1) (n2 : z ≠ role s arr 14) (n3 :
      z ≠ role s arr 20) : Same z s u := fun b mb => by
  have h2 := e.input.high; have h3 := e.party.high; have z1 := az.1; have m1 := mb.1
  exact n.far b (inside_far (d 1 (by decide)) n1 mb) (inside_far (d 14 (by decide)) n2 mb) (fun _ =>
    inside_far (d 20 (by decide)) n3 mb) fun _ => .inr (by omega)

/-- **From the stages to the result.** -/
theorem redeemed_of (e : Entry s arr way v lock) (h : Stages s t arr way v pay lock owed u y x) (lens : Lengths room s arr 21)
    (lay : Layout room s arr (paidTo owed pay)) : Redeemed room s t arr v pay lock owed := by
  have housed : Housed room (Roles s arr) s := housed_slots e.input lay.spaced lens
  obtain ⟨hu, names⟩ := noted_housed e h.noted housed
  have hd : (paidTo owed pay).toNat < 21 := by unfold paidTo; split <;> decide
  have acctOf (j : UInt64) : acct s (arr + 8) j = role s arr (j + 1) := acct_role s arr j
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := e.input.acc j l
  have ne {j k : UInt64} {js : List UInt64} (kj : KeyApart s arr j js) (m : k ∈ js) : role s arr j ≠ role s arr k := fun q =>
    kj k m (congrArg (fun z => readPubkey s (z + 8)) q)
  -- the burn
  have l1 : Lets room (Roles s arr) (Among s arr [2, 19]) u y := by
    refine Lets.sent h.burnt hu ?_ ?_
    all_goals simp only [burns, acctOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨⟨19, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩
    · exact ⟨fun _ => ⟨19, by decide, rfl⟩, fun _ => ⟨2, by decide, rfl⟩, fun no => absurd rfl no⟩
  -- the payment
  have l2 : Lets room (Roles s arr) (Among s arr [4, 9, paidTo owed pay]) y x := by
    rcases h.paid with ⟨-, rfl⟩ | ⟨-, k⟩
    · exact Lets.low l1.housed rfl fun _ _ => rfl
    · refine Lets.sent k.sent l1.housed (fun z mz => ?_) fun z mz => ?_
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
  have b1 {z : UInt64} (az : Account z) (bz : ∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) z) (kz : Roles s arr z →
    ∀ j ∈ [(2 : UInt64), 19], readPubkey s (z + 8) ≠ readPubkey s (role s arr j + 8)) :
      Same z u y := l1.spares z az (by rintro _ ⟨i, l, rfl⟩; exact bz i l) fun m => by
    rintro _ ⟨j, mj, rfl⟩
    have lj : j.toNat < 21 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at mj; rcases mj with rfl | rfl <;> decide
    rw [names z m, names _ ⟨j, lj, rfl⟩]; exact kz m j mj
  have b2 {z : UInt64} (az : Account z) (bz : ∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) z)
      (kz : Roles s arr z → ∀ j ∈ [(4 : UInt64), 9, paidTo owed pay], readPubkey s (z + 8) ≠ readPubkey s (role s arr j + 8)) :
      Same z y x := l2.spares z az (by rintro _ ⟨i, l, rfl⟩; exact bz i l) fun m => by
    rintro _ ⟨j, mj, rfl⟩
    have lj : j.toNat < 21 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj; rcases mj with rfl | rfl | rfl <;> first | exact hd | decide
    rw [n1 z m, n1 _ ⟨j, lj, rfl⟩, names z m, names _ ⟨j, lj, rfl⟩]; exact kz m j mj
  have sp (j : UInt64) (l : j.toNat < 21) : ∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) (role s arr j) := fun i l' =>
    lay.spaced i j l' l
  have k1 {j : UInt64} {js : List UInt64} (l : j.toNat < 21) (kj : KeyApart s arr j js) (sub : ∀ k ∈ [(2 : UInt64), 19], k ∈ js) :=
    b1 (a j l) (sp j l) fun _ k m => kj k (sub k m)
  have k2 {j : UInt64} {js : List UInt64} (l : j.toNat < 21) (kj : KeyApart s arr j js) (sub : ∀ k ∈ [(4 : UInt64), 9,
    paidTo owed pay], k ∈ js) := b2 (a j l) (sp j l) fun _ k m => kj k (sub k m)
  -- the closing
  have shut {z : UInt64} (d : ∀ i : UInt64, i.toNat < 21 → Aside (role s arr i) z) (q1 : lock = 0 → role s arr 20 ≠ role s arr 14 →
    z ≠ role s arr 20)
      (q2 : x.readU8 (role s arr 14 + 88 + Req.state) = 0 → z ≠ role s arr 14) : Same z x t := by
    refine h.closed.same ?_ (d 14 (by decide)) (d 15 (by decide)) (fun q => ?_) q2
    · split
      · exact d 20 (by decide)
      · exact d 14 (by decide)
    · by_cases z' : lock = 0
      · rw [ite_eq_left z'] at q ⊢; exact q1 z' q
      · rw [ite_eq_right z'] at q; exact absurd rfl q
  have asideOf (j : UInt64) (l : j.toNat < 21) : ∀ i : UInt64, i.toNat < 21 → Aside (role s arr i) (role s arr j) := fun i l' =>
    (lay.spaced i j l' l).1
  -- the pool, the request and the lot
  have pool : Same (role s arr 1) u t := ((k1 (by decide) lay.pool (by simp)).trans (k2 (by decide) lay.pool (by simp))).trans
    (shut (asideOf 1 (by decide)) (fun _ _ => ne lay.pool (by simp)) fun _ => ne lay.pool (by simp))
  have req : Same (role s arr 14) u x := (k1 (by decide) lay.request (by simp)).trans (k2 (by decide) lay.request (by simp))
  have p1 := a 1 (by decide); have p14 := a 14 (by decide); have p20 := a 20 (by decide); have p2 := a 2 (by decide); have p4 :=
    a 4 (by decide); have pd := a _ hd
  have mint : Same (role s arr 2) y t := (k2 (by decide) lay.mint (by simp)).trans
    (shut (asideOf 2 (by decide)) (fun _ _ => ne lay.mint (by simp)) fun _ => ne lay.mint (by simp))
  have pf : Same (role s arr 4) x t := shut (asideOf 4 (by decide)) (fun _ _ => ne lay.portfolio (by simp)) fun _ =>
    ne lay.portfolio (by simp)
  have d14 : role s arr (paidTo owed pay) ≠ role s arr 14 := (ne lay.request (k := paidTo owed pay) (by simp)).symm
  have d20 : role s arr (paidTo owed pay) ≠ role s arr 20 := (ne lay.lot (k := paidTo owed pay) (by simp)).symm
  have dest : Same (role s arr (paidTo owed pay)) x t := shut (asideOf _ hd) (fun _ _ => d20) fun _ => d14
  have dest0 : Same (role s arr (paidTo owed pay)) s y := (noted_same e h.noted pd (asideOf _ hd) (ne lay.pool (k :=
    paidTo owed pay) (by simp)).symm d14 d20).trans
    (b1 pd (sp _ hd) fun _ k m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact (lay.mint _ (by simp)).symm
      · exact lay.paid _ (by simp))
  refine ⟨?_, fun z => ?_, fun z => ?_, ?_, (pool.word p1 (by decide)).trans h.noted.locked,
    (pool.word p1 (by decide)).trans h.noted.pending, (pool.word p1 (by decide)).trans h.noted.owes, fun q l g1 g2 => ?_, fun z =>
      ?_, fun z => ?_,
    fun z q => ?_, fun z => ?_, fun z az bz kz => ?_, ⟨?_, fun z => ?_⟩, fun U z m z14 z20 fair p => ?_⟩
  · exact (mint.word p2 (o := mintSupply) (by decide)).trans (less_of h.burned)
  · refine (pf.word p4 (o := Pfl.capital) (by decide)).trans ?_
    rcases h.paid with ⟨zero, -⟩ | ⟨-, k⟩
    · exact absurd zero z
    · have cap := k.capital
      rw [acctOf] at cap
      exact cap
  · refine (pf.word p4 (o := Pfl.capital) (by decide)).trans ?_
    rcases h.paid with ⟨-, rfl⟩ | ⟨some', -⟩
    · refine ((noted_same e h.noted p4 (asideOf 4 (by decide)) (ne lay.pool (by simp)).symm (ne lay.portfolio (by simp))
        (ne lay.portfolio (by simp))).trans
        (b1 p4 (sp 4 (by decide)) fun _ k m => ?_)).word p4 (o := Pfl.capital) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact (lay.mint _ (by simp)).symm
      · exact lay.portfolio _ (by simp)
    · exact absurd z some'
  · have et : held t (role s arr (paidTo owed pay)) = held x (role s arr (paidTo owed pay)) := dest.word pd (o := tokenAmount) (by
      decide)
    have es : held y (role s arr (paidTo owed pay)) = held s (role s arr (paidTo owed pay)) := dest0.word pd (o := tokenAmount) (by
      decide)
    rw [et]
    rcases h.paid with ⟨zero, rfl⟩ | ⟨-, k⟩
    · rw [es, zero, UInt64.add_zero]
    · have gain := k.gain
      rw [es] at gain
      exact more_of gain
  · exact (pool.word p1 l).trans (h.noted.words q l g1 (by rcases g2 with g | g | g <;> first | omega | (rw [g]; decide)) (by
      rcases g2 with g | g | g <;> first | exact .inr (.inr g) | omega))
  · refine h.closed.request_ ?_
    rw [LpCollected.byte_at req p14 (by decide), h.noted.kept z _ (by decide)]
    exact e.pending
  · obtain ⟨r1, r2, r3, r4⟩ := h.noted.receipt z
    have st : x.readU8 (role s arr 14 + 88 + Req.state) = 3 := (LpCollected.byte_at req p14 (by decide)).trans r1
    have k : Same (role s arr 14) u t := req.trans (shut (asideOf 14 (by decide)) (fun _ q => q.symm) fun q =>
      absurd (st.symm.trans q) (by decide))
    exact ⟨(LpCollected.byte_at k p14 (by decide)).trans r1, (k.word p14 (by decide)).trans r2, (k.word p14 (by decide)).trans r3,
      fun q l g1 g2 => (LpCollected.byte_at k p14 l).trans (r4 q l g1 g2)⟩
  · have k := h.closed.lot
    rw [ite_eq_left z] at k
    exact k q
  · obtain ⟨r1, r2, r3, r4⟩ := h.noted.lot_ z
    have k : Same (role s arr 20) u t := ((k1 (by decide) lay.lot (by simp)).trans (k2 (by decide) lay.lot (by simp))).trans
      (shut (asideOf 20 (by decide)) (fun q => absurd q z) fun _ => e.reserved z)
    exact ⟨(k.word p20 (by decide)).trans r1, (k.word p20 (by decide)).trans r2, (k.word p20 (by decide)).trans r3, fun q l g1 g2 =>
      (LpCollected.byte_at k p20 l).trans (r4 q l g1 g2)⟩
  · have d (i : UInt64) (l : i.toNat < 21) := (bz i l).1
    have off (j : UInt64) (l : j.toNat < 21) (m : j ∈ [1, 2, 4, 9, 14, 19, 20, paidTo owed pay]) : z ≠ role s arr j := fun q =>
      kz ⟨j, l, q⟩ j m (by rw [q])
    exact (((noted_same e h.noted az d (off 1 (by decide) (by simp)) (off 14 (by decide) (by simp)) (off 20 (by decide) (by
      simp))).trans
      (b1 az bz fun m k mk => kz m k (by revert k; simp))).trans (b2 az bz fun m k mk => kz m k (by revert k; simp))).trans
      (shut d (fun _ _ => off 20 (by decide) (by simp)) fun _ => off 14 (by decide) (by simp))
  · exact fun b l r n => (heading_of pool b l r n).trans (noted_header e h.noted p1 (asideOf 1 (by decide)) b l r)
  · have k : Same (role s arr 20) u t := ((k1 (by decide) lay.lot (by simp)).trans (k2 (by decide) lay.lot (by simp))).trans
      (shut (asideOf 20 (by decide)) (fun q => absurd q z) fun _ => e.reserved z)
    exact fun b l r n => (heading_of k b l r n).trans (noted_header e h.noted p20 (asideOf 20 (by decide)) b l r)
  · have az := housed.accounts z m
    have d (i : UInt64) (l : i.toNat < 21) : Aside (role s arr i) z := (housed.beside _ z ⟨i, l, rfl⟩ m).1
    have p0 : Plain U u z := by
      by_cases e1 : z = role s arr 1
      · subst e1
        have w := h.noted.words 0 (by decide) (.inl (by decide)) (.inl (by decide)) (.inl (by decide))
        rw [UInt64.add_zero] at w
        have hd := noted_header e h.noted az d
        have big := az.2
        have e40 : (role s arr 1 + 40).toNat = (role s arr 1).toNat + 40 := plus (by simp; omega)
        have e80 : (role s arr 1 + 80).toNat = (role s arr 1).toNat + 80 := plus (by simp; omega)
        exact p.words (key_same (by omega) fun b l g => hd b (by omega) (by omega))
          (read64_same (by omega) fun b l g => hd b (by omega) (by omega)) w
      · exact p.same az (noted_same e h.noted az d e1 z14 z20)
    have f1 := fair.of h.noted.setting names
    exact (l2.plain U z m id (f1.of l1.setting l1.names) (l1.plain U z m id f1 p0)).same az (shut d (fun _ _ => z20) fun _ => z14)
end

/-- **The redemption of shares.** Whether it fails or not, it makes the orders of `redemption` in this sequence and no other; a
    run that fails may stop early. An accepted run has checked what `Granted` says, whatever the called programs did. If the state
    also records the lengths of the accounts at the entry (`Lengths`) and they have the `Layout`, `Redeemed` holds too. -/
theorem redeem_orders {s : SvmState} {arr way v pay lock : UInt64} (room : UInt64 → Nat) (e : Entry s arr way v lock) :
    ∃ owed, Runs (redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned))
      (s.readU64 (role s arr 14 + 88 + Req.amount)) pay owed)
      (fun t => Granted s arr v pay lock owed ∧ (Lengths room s arr 21 → Layout room s arr (paidTo owed pay) →
        Redeemed room s t arr v pay lock owed))
      (redeem arr way v pay lock) s := by
  obtain ⟨owed, h⟩ := redeem_runs (pay := pay) e
  refine ⟨owed, h.1, fun x t run => ?_⟩
  obtain ⟨c, _, _, _, k⟩ := h.2 x t run
  exact ⟨c, redeemed_of e k⟩

/-! ### What follows for an accepted redemption -/

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr v pay lock owed : UInt64}

/-- The redeemed shares leave the supply as natural numbers, if they were no more than the ordinary shares that the run started
    from. The program does not check this: it compares 64-bit words, and the Token program refuses to burn more than there are. -/
theorem Redeemed.burned (h : Redeemed room s t arr v pay lock owed) (some' : s.readU64 (role s arr 14 + 88 + Req.amount) ≤ s.readU64
    (v + PoolVal.ordinary)) :
    (t.readU64 (role s arr 2 + 88 + mintSupply)).toNat + (s.readU64 (role s arr 14 + 88 + Req.amount)).toNat =
      (s.readU64 (v + PoolVal.ordinary)).toNat := by
  have l := UInt64.le_iff_toNat_le.mp some'
  rw [h.supply, UInt64.toNat_sub_of_le _ _ some']
  omega

/-- The counters of the pool, as natural numbers. -/
theorem Redeemed.counts (h : Redeemed room s t arr v pay lock owed) (c : Granted s arr v pay lock owed) :
    (t.readU64 (role s arr 1 + 88 + Pool.lockedShares)).toNat =
      (s.readU64 (role s arr 1 + 88 + Pool.lockedShares)).toNat + lock.toNat ∧
      (t.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat + (s.readU64 (role s arr 14 + 88 + Req.amount)).toNat =
        (s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)).toNat ∧
      (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat =
        (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat + owed.toNat := by
  have l := UInt64.le_iff_toNat_le.mp c.waits
  refine ⟨?_, ?_, ?_⟩
  · rw [h.locked, UInt64.toNat_add]; exact Nat.mod_eq_of_lt c.lockFits
  · rw [h.pending, UInt64.toNat_sub_of_le _ _ c.waits]; omega
  · rw [h.owes, UInt64.toNat_add]; exact Nat.mod_eq_of_lt c.owedFits

/-- The unpaid amount of settled epochs stays covered by an escrow that is none of the 21 accounts. -/
theorem Redeemed.covered (h : Redeemed room s t arr v pay lock owed) {escrow : UInt64} (a : Account escrow)
    (d : ∀ i : UInt64, i.toNat < 21 → Beside room (role s arr i) escrow ∧ escrow ≠ role s arr i) :
    unpaid t (role s arr 1) = unpaid s (role s arr 1) ∧ held t escrow = held s escrow ∧ (Covered s (role s arr 1) escrow →
      Covered t (role s arr 1) escrow) := by
  have e1 : unpaid t (role s arr 1) = unpaid s (role s arr 1) := h.words Pool.settledUnpaid (by decide) (by decide) (by decide)
  have e2 : held t escrow = held s escrow := (h.spares escrow a (fun i l => (d i l).1) fun ⟨i, l, e⟩ => absurd e (d i l).2).word a
    (o := tokenAmount) (by decide)
  exact ⟨e1, e2, fun c => by unfold Covered at c ⊢; rwa [e1, e2]⟩

/-- **What stays owed stays covered.** If the deposit escrow, account 18, held at least the pending deposits and what the pool
    owes in quote, it does so afterwards. The premise `sum` is that its balance and the payment fit 64 bits; the program compares
    words. -/
theorem Redeemed.escrowed (h : Redeemed room s t arr v pay lock owed) (c : Granted s arr v pay lock owed) (some' : owed ≠ 0)
    (sum : (held s (role s arr 18)).toNat + pay.toNat < 2 ^ 64)
    (enough : (s.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat +
      (s.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤ (held s (role s arr 18)).toNat) :
    (t.readU64 (role s arr 1 + 88 + Pool.pendingDepositQuote)).toNat + (t.readU64 (role s arr 1 + 88 + Pool.owedQuote)).toNat ≤
      (held t (role s arr 18)).toNat := by
  have e : owed = pay := c.whole.resolve_left some'
  have g := h.gain
  rw [show paidTo owed pay = 18 from ite_eq_left e] at g
  rw [h.words Pool.pendingDepositQuote (by decide) (by decide) (by decide), (h.counts c).2.2, g, UInt64.toNat_add,
    Nat.mod_eq_of_lt sum, e]
  omega
end

end PerpUpG0004.LpRedeemed
