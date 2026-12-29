/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The stages with calls that stand before the pool is valued: the claim of a resolved position or the refresh of an open
  one, and the fee settlement behind it. Each stage says what it leaves alone in a form that composes (`Keeps`).
-/
import PerpUpG0004.LpPoolBlock

set_option autoImplicit false

namespace PerpUpG0004.LpStages

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock
open PerpUpG0004.LpAccounts (role held write_same)
open PerpUpG0004.CallRules (address_same)
open PerpUpG0004.CallFrame (Housed Sized Same)

abbrev Beside := PerpUpG0004.CallFrame.Beside

/-! ### What stays, against a state with words changed by the program itself -/

/-- From `s` to `t` the called programs and the keys of the accounts of `K` are the same, and every account beside those of
    `K` ends with the bytes `Inside` it that `b` has: `s` with the words that the program itself wrote. If the account is one
    of `K`, this needs that its key is none of those of `W`. In `t` the accounts of `K` are `Housed`. -/
structure Keeps (room : UInt64 → Nat) (K W : UInt64 → Prop) (s b t : SvmState) : Prop where
  setting : settingOf t = settingOf s
  names : ∀ y, K y → readPubkey t (y + 8) = readPubkey s (y + 8)
  spares : ∀ x, Account x → (∀ y, K y → Beside room y x) → (K x → ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → Same x b t
  housed : Housed room K t

section
variable {room : UInt64 → Nat} {K W V : UInt64 → Prop} {s b t u : SvmState}

theorem Keeps.lets (h : Keeps room K W s b t) (l : Lets room K V t u) (sub : ∀ y, V y → W y) (mine : ∀ y, V y → K y) :
    Keeps room K W s b u :=
  ⟨l.setting.trans h.setting, fun y m => (l.names y m).trans (h.names y m), fun x ax bx keys =>
    (h.spares x ax bx keys).trans
      (l.spares x ax bx fun m y v => by rw [h.names x m, h.names y (mine y v)]; exact keys m y (sub y v)), l.housed⟩

theorem Keeps.start (l : Lets room K V s t) (sub : ∀ y, V y → W y) : Keeps room K W s s t :=
  ⟨l.setting, l.names, fun x ax bx keys => l.spares x ax bx fun m y v => keys m y (sub y v), l.housed⟩

/-- A word that the program writes into the data of an account of `K`. -/
theorem Keeps.put (h : Keeps room K W s b t) {p o v : UInt64} (kp : K p) (l : o.toNat ≤ 4096) :
    Keeps room K W s (b.writeU64 (p + 88 + o) v) (t.writeU64 (p + 88 + o) v) :=
  have far (a : UInt64) (m : a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat) := write_far t (v := v) (h.housed.accounts p kp)
      l m
  ⟨h.setting, fun y m => (address_same (h.housed.accounts y m) fun _ r => far _ (address_far (h.housed.beside p y kp m).1 r)).trans
      (h.names y m),
    fun x ax bx keys a r => write_same (h.spares x ax bx keys a r), h.housed.data kp rfl far⟩
end

theorem wide_trans {j k : Nat} {s t u : SvmState} (a : Ran j s t) (b : Ran k t u) {n : Nat} (h : j + k ≤ n) : Ran n s u := Ran.wide (a.trans b) h

instance (a : UInt64) : Silent (readClock a) := by silent [readClock]

/-! ### The claim or the refresh -/

/-- The first order: the claim of the pool's leg in a resolved market, the refresh of the portfolio in an open one. A pool
    without a leg in the market needs none. `place` is the place of the leg that goes into the order. -/
def opening (P : UInt64 → UInt64) (status place : UInt64) : List Calls :=
  if legCount ≤ place then [] else if status = 0 then [Placed (refreshes P)] else if status = 2 then [claims P place] else []

/-- `Opened` records the stack, the setting and the conditional preservation properties of the opening stage. -/
structure Opened (block : UInt64) (s r : SvmState) : Prop where
  ran : Ran 400 s r
  setting : settingOf r = settingOf s
  lets : ∀ (room : UInt64 → Nat) (K : UInt64 → Prop), Housed room K s → (∀ i ∈ used, K (acct s block i)) →
    Lets room K (fun y => y = acct s block Blk.market ∨ y = acct s block Blk.portfolio) s r

theorem Opened.none (block : UInt64) (s : SvmState) : Opened block s s :=
  ⟨Ran.wide (Uses.refl s).ran (by decide), rfl, fun _ _ housed _ => Lets.low housed rfl fun _ _ => rfl⟩

theorem Opened.sent {block : UInt64} {size : Nat} {o : Order} {s r : SvmState} (h : Sent size o s r) (l : size ≤ 400) (from' : ∀ a ∈ o.accounts, ∃ i ∈ used, a.1 = acct s block i)
    (writes : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → a.1 = acct s block Blk.market ∨ a.1 = acct s block Blk.portfolio) : Opened block s r :=
  ⟨Ran.wide h.ran l, h.setting, fun _ _ housed slots => Lets.sent h housed
      (fun a m => by obtain ⟨i, mi, e⟩ := from' a m; rw [e]; exact slots i mi) writes⟩

section
variable {block : UInt64} {s : SvmState}

theorem claimPool_runs {status : UInt64} (b : Block s block) (room : 272 ≤ s.stackSp.toNat) (known : marketStatus (acct s block Blk.market) (acct s block Blk.pool + 88) s = .ok status s)
    (late : status ≠ 0) : ∃ place, Runs (opening (acct s block) status place) (Opened block s) (claimPool block) s := by
  unfold claimPool
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨rfl, e⟩ := acc_ok.mp h
  obtain rfl := e.symm
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨rfl, e⟩ := LpRuns.dataAt_ok h
  obtain rfl := e.symm
  refine Runs.pass fun status' _ h => ?_
  obtain rfl := (reads h).symm
  obtain rfl : status' = status := by
    have k := h.symm.trans known
    cases k; rfl
  by_cases two : status' = 2
  · subst two
    rw [ite_eq_right (show ¬ ((2 : UInt64) != 2) = true by decide)]
    refine Runs.pass fun place _ h => ?_
    obtain rfl := (reads h).symm
    refine ⟨place, ?_⟩
    unfold opening
    by_cases full : legCount ≤ place
    · rw [ite_eq_left full, ite_eq_left full]
      exact .done fun _ _ h => by obtain ⟨-, rfl⟩ := pure_ok.mp h; exact Opened.none _ _
    · rw [ite_eq_right full, ite_eq_right full, ite_eq_right (by decide), ite_eq_left rfl]
      refine Runs.imp (claimed_runs b room) fun t sent => Opened.sent sent (by decide) ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨Blk.market, by decide, rfl⟩, ⟨Blk.portfolio, by decide, rfl⟩⟩
      · simp
  · rw [ite_eq_left (show (status' != 2) = true by simpa using two)]
    refine ⟨legCount, ?_⟩
    unfold opening
    rw [ite_eq_left (UInt64.le_refl _)]
    exact .done fun _ _ h => by obtain ⟨-, rfl⟩ := pure_ok.mp h; exact Opened.none _ _

theorem refreshPool_runs (b : Block s block) (room : 400 ≤ s.stackSp.toNat) : ∃ place, Runs (opening (acct s block) 0 place) (Opened block s) (refreshPool block 0) s := by
  unfold refreshPool
  rw [ite_eq_right (show ¬ (0 : UInt64) ≥ 2 by decide)]
  refine Runs.pass fun place _ h => ?_
  obtain rfl := (reads h).symm
  refine ⟨place, ?_⟩
  unfold opening
  by_cases full : legCount ≤ place
  · rw [ite_eq_left full, ite_eq_left full]
    exact .done fun _ _ h => by obtain ⟨-, rfl⟩ := pure_ok.mp h; exact Opened.none _ _
  · rw [ite_eq_right full, ite_eq_right full, ite_eq_left rfl]
    refine Runs.imp (refresh_runs b room) fun t sent => Opened.sent sent (by decide) ?_ ?_
    · simp only [refreshes, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨Blk.dex, by decide, rfl⟩, ⟨Blk.portfolio, by decide, rfl⟩, ⟨Blk.market, by decide, rfl⟩⟩
    · simp [refreshes]
end

/-! ### The fee settlement behind it -/

/-- The orders of the fee settlement; a market that is gone has none. -/
def fees (P : UInt64 → UInt64) (status reward lp buffer : UInt64) : List Calls :=
  if status = marketGone then [] else settlement P (P Blk.pool + 88) status reward lp buffer

/-- What the fee settlement from `r` to `m` has done: nothing for a market that is gone, otherwise what LpFeesSettled.lean says. -/
def Fees (block : UInt64) (r m : SvmState) (status reward lp buffer : UInt64) : Prop :=
  status = marketGone ∧ m = r ∨ status ≠ marketGone ∧ reward = r.readU64 (acct r block Blk.market + 88 + Mkt.rewardAccrued) ∧
      settingOf m = settingOf r ∧ Checked r m (acct r block) status reward lp buffer ∧
    ∀ room, (∀ i ∈ used, Sized room r (acct r block i)) → Distinct room r block → Booked room r m (acct r block)
        status reward lp buffer

theorem fees_runs {block : UInt64} {r : SvmState} (b : Block r block) (room : 3104 ≤ r.stackSp.toNat) :
    ∃ status reward lp buffer, Runs (fees (acct r block) status reward lp buffer) (fun m => Fees block r m status reward lp buffer) (settleFees block (acct r block Blk.pool + 88)) r := by
  by_cases gone : statusOf (acct r block Blk.market) (acct r block Blk.pool + 88) r = marketGone
  · refine ⟨marketGone, 0, 0, 0, ?_⟩
    unfold fees
    rw [ite_eq_left rfl]
    exact Runs.imp (settle_gone gone) fun m e => .inl ⟨rfl, e⟩
  · obtain ⟨lp, buffer, h⟩ := settle_orders b rfl room rfl gone rfl
    refine ⟨statusOf (acct r block Blk.market) (acct r block Blk.pool + 88) r, r.readU64 (acct r block Blk.market + 88 + Mkt.rewardAccrued), lp, buffer, ?_⟩
    unfold fees
    rw [ite_eq_right gone]
    exact ⟨h.1, fun x m run => .inr ⟨gone, rfl, h.1.setting run, (h.2 x m run).1, (h.2 x m run).2⟩⟩

theorem settlement_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (p status reward lp buffer : UInt64) :
    settlement P p status reward lp buffer = settlement Q p status reward lp buffer := by
  unfold settlement LpOrder BufferOrder
  rw [payouts_same h, deposits_same h, payouts_same h, deposits_same h, h Blk.reward (by decide), h Blk.pool (by decide), h Blk.feeEscrow (by decide), h Blk.market (by decide)]

theorem fees_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (status reward lp buffer : UInt64) :
    fees P status reward lp buffer = fees Q status reward lp buffer := by
  unfold fees
  rw [settlement_same h, h Blk.pool (by decide)]

theorem opening_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (status place : UInt64) : opening P status place = opening Q status place := by
  unfold opening refreshes claims
  rw [h Blk.core (by decide), h Blk.dex (by decide), h Blk.portfolio (by decide), h Blk.market (by decide)]

theorem withdrawals_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (positioned tokens amount : UInt64) :
    withdrawals P positioned tokens amount = withdrawals Q positioned tokens amount := by
  unfold withdrawals
  rw [deposits_same h, h Blk.market (by decide), h Blk.core (by decide)]

end PerpUpG0004.LpStages
