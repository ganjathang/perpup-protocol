/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The stages of `Wrapper.settleLocked` with their calls: the claim or the refresh with the fee settlement behind it, and
  the record of the epoch. Each stage says what it leaves alone in a form that composes (`Keeps`).
-/
import PerpUpG0004.LpCohortCalls

set_option autoImplicit false

namespace PerpUpG0004.LpCohortStages

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpCohortCalls
open PerpUpG0004.LpCollected (role held write_same)
open PerpUpG0004.CallRules (address_same)
open PerpUpG0004.CallFrame (Housed Sized Same Plain Harmless)

abbrev Beside := PerpUpG0004.CallFrame.Beside

/-! ### What stays, against a state with words changed by the program itself -/

/-- From `s` to `t` the called programs and the keys of the accounts of `K` are the same, and every account beside those of
    `K` ends with the bytes `Inside` it that `b` has: `s` with the words that the program itself wrote. If the account is one
    of `K`, this needs that its key is none of those of `W`. In `t` the accounts of `K` are `Housed`. As in `Lets`, the stretch
    itself makes none of them a lot or an epoch record, but those of `D`. -/
structure Keeps (room : UInt64 → Nat) (K W : UInt64 → Prop) (s b t : SvmState) (D : UInt64 → Prop := fun _ => False) : Prop where
  setting : settingOf t = settingOf s
  names : ∀ y, K y → readPubkey t (y + 8) = readPubkey s (y + 8)
  spares : ∀ x, Account x → (∀ y, K y → Beside room y x) → (K x → ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → Same x b t
  housed : Housed room K t
  plain : ∀ (U : Pubkey) (x : UInt64), K x → ¬ D x → Harmless U K s x → Plain U s x → Plain U t x

section
variable {room : UInt64 → Nat} {K W V D E : UInt64 → Prop} {s b t u : SvmState}

theorem Keeps.lets (h : Keeps room K W s b t D) (l : Lets room K V t u D) (sub : ∀ y, V y → W y) (mine : ∀ y, V y → K y) :
    Keeps room K W s b u D :=
  ⟨l.setting.trans h.setting, fun y m => (l.names y m).trans (h.names y m), fun x ax bx keys =>
    (h.spares x ax bx keys).trans
      (l.spares x ax bx fun m y v => by rw [h.names x m, h.names y (mine y v)]; exact keys m y (sub y v)), l.housed,
    fun U x m d f p => l.plain U x m d (f.of h.setting h.names) (h.plain U x m d f p)⟩

theorem Keeps.allow (h : Keeps room K W s b t D) (more : ∀ y, D y → E y) : Keeps room K W s b t E :=
  ⟨h.setting, h.names, h.spares, h.housed, fun U x m d => h.plain U x m fun q => d (more x q)⟩

theorem Keeps.start (l : Lets room K V s t D) (sub : ∀ y, V y → W y) : Keeps room K W s s t D :=
  ⟨l.setting, l.names, fun x ax bx keys => l.spares x ax bx fun m y v => keys m y (sub y v), l.housed, l.plain⟩

/-- A word behind the first one that the program writes into the data of an account of `K`. -/
theorem Keeps.put (h : Keeps room K W s b t D) {p o v : UInt64} (kp : K p) (l : o.toNat ≤ 4096) (l8 : 8 ≤ o.toNat := by decide) :
    Keeps room K W s (b.writeU64 (p + 88 + o) v) (t.writeU64 (p + 88 + o) v) D :=
  have far (a : UInt64) (m : a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat) := write_far t (v := v) (h.housed.accounts p kp)
      l m
  ⟨h.setting, fun y m => (address_same (h.housed.accounts y m) fun _ r => far _ (address_far (h.housed.beside p y kp m).1 r)).trans
      (h.names y m),
    fun x ax bx keys a r => write_same (h.spares x ax bx keys a r), h.housed.data kp rfl far,
    fun U x m d f q => (h.plain U x m d f q).data (h.housed.accounts x m) (h.housed.beside p x kp m).1 far (.inl (by
      have w := other_word t (o := o) (q := 0) (v := v) (h.housed.accounts p kp) l (by decide) (.inl (by simpa using l8))
      rwa [UInt64.add_zero] at w))⟩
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

/-- The two parts together, with the state `r` between them. -/
def Prepared (block : UInt64) (s m : SvmState) (status reward lp buffer : UInt64) : Prop :=
  ∃ q r, Uses 40 s q ∧ settingOf q = settingOf s ∧ Opened block q r ∧ Fees block r m status reward lp buffer

theorem Prepared.ran {block : UInt64} {s m : SvmState} {status reward lp buffer : UInt64} (h : Prepared block s m status reward lp buffer) : Ran 3544 s m := by
  obtain ⟨q, r, us, -, o, f⟩ := h
  have k := us.ran.trans o.ran
  rcases f with ⟨-, rfl⟩ | ⟨-, -, -, c, -⟩
  · exact Ran.wide k (by decide)
  · exact wide_trans k c.ran (by decide)

/-- **The preparation of a settlement:** at most one claim or refresh, then the fee settlement. -/
theorem prepare_runs {block : UInt64} {s : SvmState} (b : Block s block) (room : 3600 ≤ s.stackSp.toNat) :
    ∃ g : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64, Runs (opening (acct s block) g.1 g.2.1 ++ fees (acct s block) g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2)
      (fun m => Prepared block s m g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2) (prepareSettlement block (acct s block Blk.pool + 88)) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  -- the fee settlement, from the state `r` that the first order leaves, with a quiet rest `f`
  have rest {q r : SvmState} (us : Uses 40 s q) (hq : settingOf q = settingOf s) (o : Opened block q r)
      {f : Unit → SolanaM Unit} [∀ x, Silent (f x)]
      (still : ∀ {x a} {t u : SvmState}, f x t = .ok a u → u = t) :
      ∃ g : UInt64 × UInt64 × UInt64 × UInt64, Runs (fees (acct s block) g.1 g.2.1 g.2.2.1 g.2.2.2) (fun m => Prepared block s m g.1 g.2.1 g.2.2.1 g.2.2.2)
        (settleFees block (acct s block Blk.pool + 88) >>= f) r := by
    have k := us.ran.trans o.ran
    have same (i : UInt64) (l : i.toNat < 13) : acct r block i = acct s block i := b.same k l
    obtain ⟨status, reward, lp, buffer, h⟩ := fees_runs (b.keep k) (by have := k.room; omega)
    rw [fees_same same, same Blk.pool (by decide)] at h
    refine ⟨⟨status, reward, lp, buffer⟩, ?_⟩
    rw [← List.append_nil (fees _ _ _ _ _)]
    exact .part h.1 fun _ m e => .done fun _ t e' => by rw [still e']; exact ⟨q, r, us, hq, o, h.2 _ _ e⟩
  unfold prepareSettlement
  refine Runs.pass fun _ _ h => ?_
  obtain ⟨rfl, e⟩ := acc_ok.mp h
  obtain rfl := e.symm
  refine Runs.pass fun status _ known => ?_
  obtain rfl := (reads known).symm
  have read : marketStatus (acct s block Blk.market) (acct s block Blk.pool + 88) s = .ok status s := by
    unfold knownMarket at known
    obtain ⟨x, y, h, k⟩ := bind_ok.mp known
    obtain rfl := (reads h).symm
    obtain ⟨_, _, -, k⟩ := bind_ok.mp k
    obtain ⟨rfl, -⟩ := pure_ok.mp k
    exact h
  by_cases late : status ≥ 2
  · rw [ite_eq_left late]
    obtain ⟨place, h⟩ := claimPool_runs b (by omega) read (fun e => absurd late (by rw [e]; decide))
    suffices ∃ g : UInt64 × UInt64 × UInt64 × UInt64, Runs (opening (acct s block) status place ++ fees (acct s block) g.1 g.2.1 g.2.2.1 g.2.2.2)
        (fun m => Prepared block s m g.1 g.2.1 g.2.2.1 g.2.2.2) (claimPool block >>= fun _ => settleFees block (acct s block Blk.pool + 88) >>= fun _ =>
          marketSwept (acct s block Blk.market) (acct s block Blk.pool + 88) >>= fun ok => SolanaM.require ok errNotSwept) s by
      obtain ⟨g, k⟩ := this
      exact ⟨⟨status, place, g⟩, k⟩
    refine Runs.pick h.1 fun _ r e => rest ((Uses.refl s).more (by decide)) rfl (h.2 _ _ e) fun e' => ?_
    obtain ⟨_, _, k1, k2⟩ := bind_ok.mp e'
    exact (require_ok.mp k2).2.trans (reads k1)
  · rw [ite_eq_right late]
    refine Runs.pass fun clock s0 al => Runs.pass fun _ _ open' => Runs.pass fun _ s1 c1 => Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 =>
      Runs.pass fun _ _ fine => Runs.pass fun _ _ cv => ?_
    obtain ⟨zero, z1⟩ := require_ok.mp open'
    obtain rfl := z1.symm
    obtain rfl := (load64_ok.mp l1).2.symm
    obtain rfl := (load64_ok.mp l2).2.symm
    obtain rfl := (load64_ok.mp l3).2.symm
    obtain ⟨-, z2⟩ := require_ok.mp fine
    obtain rfl := z2.symm
    obtain rfl := (reads cv).symm
    obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
    have n : (40 : UInt64).toNat = 40 := rfl
    have hs : settingOf s1 = settingOf s := (setting_ok c1).trans (setting_ok al)
    have w : Wrote clock.toNat 40 s0 s1 := by
      steps [readClock] at c1
      obtain ⟨_, _, ck, -, -, rfl⟩ := c1
      exact clock_wrote ck (by omega)
    have us1 : Uses 40 s s1 := us.wrote w (by omega)
    have b1 := b.keep us1.ran
    have q := us1.room
    have same (i : UInt64) (l : i.toNat < 13) : acct s1 block i = acct s block i := b.same us1.ran l
    obtain ⟨place, h⟩ := refreshPool_runs b1 (by omega)
    rw [opening_same same] at h
    suffices ∃ g : UInt64 × UInt64 × UInt64 × UInt64, Runs (opening (acct s block) 0 place ++ fees (acct s block) g.1 g.2.1 g.2.2.1 g.2.2.2)
        (fun m => Prepared block s m g.1 g.2.1 g.2.2.1 g.2.2.2) (refreshPool block 0 >>= fun _ => settleFees block (acct s block Blk.pool + 88)) s1 by
      obtain ⟨g, k⟩ := this
      exact ⟨⟨0, place, g⟩, k⟩
    refine Runs.pick h.1 fun _ r e => ?_
    have k := rest us1 hs (h.2 _ _ e) (f := pure) fun e' => (pure_ok.mp e').2
    rwa [bind_pure] at k

/-! ### The record of the epoch -/

/-- `Recorded` describes the states around creation, `u` and `c`, and the subsequent record writes, from `c` to `w`. -/
structure Recorded (a : UInt64 → UInt64) (program pay : UInt64) (owner : Pubkey) (t u c w : SvmState) : Prop where
  before : Uses 232 t u
  handled : settingOf u = settingOf t
  made : Made (a 0) (a 15) u c
  owner_ : ∀ (room : UInt64 → Nat) (K : UInt64 → Prop), Housed room K u → K (a 0) → K (a 15) → Account program →
    (∀ y, K y → Beside room y program) → ¬ K program → owner = readPubkey t program
  setting : settingOf w = settingOf c
  wrote : Wrote ((a 15).toNat + 88) 32 c w
  record : EndWritten w (a 15) (t.readU64 (a 1 + 88 + Pool.lockEpoch)) (c.readU64 (a 1 + 88 + Pool.lockedShares)) pay

theorem Recorded.ran {a : UInt64 → UInt64} {program pay : UInt64} {owner : Pubkey} {t u c w : SvmState} (h : Recorded a program pay owner t u c w) (a1 : Account (a 15)) :
    Ran 712 t w := by
  have k := wide_trans h.before.ran h.made.ran (n := 712) (by decide)
  have x := a1.1
  have g := h.wrote
  exact ⟨fun y l l' => (g.mem y (by omega)).trans (k.mem y l l'), by rw [g.sp]; exact k.low, by rw [g.sp]; exact k.room⟩

theorem recorded_runs {arr program fund pay : UInt64} {bump : UInt8} {t : SvmState} (i : Input t arr 17) (room : 712 ≤ t.stackSp.toNat) (own : Near t program)
    (apart : role t arr 15 ≠ role t arr 1) :
    ∃ held owner, Runs (creation (role t arr 16) (role t arr 0) (role t arr 15) held fund epochEndSize owner)
      (fun w => ∃ u c, Recorded (role t arr) program pay owner t u c w) (writeEpochEnd arr program bump fund pay) t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : t.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  suffices ∃ g : UInt64 × Pubkey, Runs (creation (role t arr 16) (role t arr 0) (role t arr 15) g.1 fund epochEndSize g.2)
      (fun w => ∃ u c, Recorded (role t arr) program pay g.2 t u c w) (writeEpochEnd arr program bump fund pay) t by
    obtain ⟨g, h⟩ := this; exact ⟨g.1, g.2, h⟩
  haveI : Nonempty (UInt64 × Pubkey) := ⟨0, ⟨0, 0, 0, 0⟩⟩
  unfold writeEpochEnd dataAt keyAt epochEndSeeds recordSigner
  simp only [bind_next, pure_bind]
  refine Runs.pass fun b v0 al' => Runs.pass fun x1 v1 h1' => Runs.pass fun x2 v2 h2' => Runs.pass fun x3 v3 h3 => Runs.pass fun x4 v4 h4 => Runs.pass fun x5 v5 h5 =>
    Runs.pass fun x6 v6 h6 => Runs.pass fun x7 v7 h7 => Runs.pass fun x8 v8 h8 => Runs.pass fun x9 v9 h9 => Runs.pass fun x10 v10 h10 => Runs.pass fun x11 v11 h11 =>
    Runs.pass fun x12 v12 h12 => Runs.pass fun x13 v13 h13 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al' (by decide) (by change 232 ≤ _; omega)
  have n232 : recordBlock.toNat = 232 := rfl
  have bw : b.toNat + 232 < 2 ^ 64 := by omega
  obtain ⟨c1, rfl⟩ := acc_ok.mp h1'
  obtain ⟨c2, rfl⟩ := acc_ok.mp h2'
  obtain ⟨c3, rfl⟩ := load64_ok.mp h3
  obtain ⟨c4, rfl⟩ := acc_ok.mp h4
  obtain rfl := store64_ok.mp h5
  have w5 : Wrote b.toNat 232 v4 (v4.writeU64 (b + 208) x3) := in64 (by decide) bw
  have w7 := (w5.also (start_wrote h6 (by decide) bw)).also (part_in h7 (by decide) bw)
  obtain rfl := store8_ok.mp h8
  have w9 := (w7.also (in8 (p := b) (o := 4) (v := bump) (s := v7) (by decide) bw)).also (part_in h9 (by decide) bw)
  obtain rfl := store64_ok.mp h10
  obtain rfl := store64_ok.mp h11
  have w11 : Wrote b.toNat 232 v4 ((v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1)) :=
    (w9.also (in64 (by decide) bw)).also (in64 (by decide) bw)
  have use : Uses 232 t ((v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1)) := by
    have z := us.wrote w11 (by omega)
    rwa [n232] at z
  have hs : settingOf ((v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1)) = settingOf t :=
    (setting_ok h9).trans <| (setting_ok h7).trans <| (setting_ok h6).trans (show settingOf v4 = settingOf t from setting_ok al')
  generalize (v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1) = v at use h12 h13 hs ⊢
  obtain ⟨c12, rfl⟩ := acc_ok.mp h12
  obtain ⟨c13, rfl⟩ := acc_ok.mp h13
  have p1 : Account (role t arr 1) := i.acc 1 (by decide)
  have a15 : Account (role t arr 15) := i.acc 15 (by decide)
  obtain rfl : x1 = role t arr 1 := c1.trans (i.same us.ran 1 (by decide))
  obtain rfl : x2 = role t arr 15 := c2.trans (i.same us.ran 15 (by decide))
  obtain rfl : x12 = role t arr 0 := c12.trans (i.same use.ran 0 (by decide))
  obtain rfl : x13 = role t arr 16 := c13.trans (i.same use.ran 16 (by decide))
  obtain rfl : x3 = t.readU64 (role t arr 1 + 88 + Pool.lockEpoch) := c3.trans (us.word (near p1 top).2 (by decide))
  have q := use.room; have q' := use.low
  obtain ⟨owner, h⟩ := create_within (payer := role t arr 0) (system := role t arr 16) (target := role t arr 15) (program := program) (fund := fund) (size := epochEndSize)
    (seeds := b + 160) (s := v13) (by omega) (by omega) (i.acc 0 (by decide)) a15 ⟨by have := own.1; omega, own.2⟩
  refine ⟨⟨v13.readU64 (role t arr 15 + 72), owner⟩, ?_⟩
  rw [← List.append_nil (creation _ _ _ _ _ _ _)]
  refine .part h.1 fun _ c e' => ?_
  obtain ⟨made, own'⟩ := h.2 _ _ e'
  show Runs [] _ (endTail (role t arr 1 + 88) (role t arr 15 + 88) (t.readU64 (role t arr 1 + 88 + Pool.lockEpoch)) pay) c
  refine .done fun _ w ew => ?_
  obtain ⟨rec', wr⟩ := end_written ew a15 p1 (by
    rcases i.apart 15 1 (by decide) (by decide) with z | z
    · exact absurd z apart
    · exact z)
  exact ⟨v13, c, use, hs, made, fun room K housed k0 k15 ap bp no => (own' room K housed k0 k15 ap bp no).trans
      (use.key own.1 (by have := own.2; omega)),
    setting_ok (m := endTail (role t arr 1 + 88) (role t arr 15 + 88) (t.readU64 (role t arr 1 + 88 + Pool.lockEpoch)) pay) ew, wr,
        rec'⟩

end PerpUpG0004.LpCohortStages
