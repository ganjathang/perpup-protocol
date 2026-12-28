/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A withdrawal of the pool's capital is no mint. Core's WithdrawCollateral begins with 7, the byte with which the Token program's
  MintTo begins, so the data do not tell the two apart; the program that is called does. The Wrapper has checked that the account
  it calls is Core. Here it is proved that this account still has Core's name when the withdrawal goes out, for the four
  instructions that withdraw: `SettleLocked`, `RedeemResolved`, `RecoverOrphan` and the redemption of `ExecuteLpRequest`. The
  calls before it may do whatever the runtime lets them do.
-/
import PerpUpG0004.MintProofs
import PerpUpG0004.LpTerminal
import PerpUpG0004.LpRequested

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpWithdrawals

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.MintProofs PerpUpG0004.CallSends
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpCreated (Lets)
open PerpUpG0004.CallRules (KeyApart address_same)
open PerpUpG0004.CallFrame (Housed Spaced Lengths Slots housed_slots)

/-! ### The withdrawal itself -/

/-- A withdrawal makes no call that mints if Core's account of the block does not have the Token program's name. -/
theorem no_share_by_withdrawal {block v dest amount : UInt64} {s : SvmState} (i : Input s block 13)
    (else' : readPubkey s (role s block Blk.core + 8) ≠ tokenProgram) (stack : 776 ≤ s.stackSp.toNat) :
    Only NotMint (withdraw block v dest amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have a : Account (role s block Blk.core) := i.acc Blk.core (by decide)
  have a1 := a.1; have a2 := a.2
  have goes : Sends NotMint s 776 block Blk.core 7 := fun u m c hu hm key _ ⟨is, _⟩ => else' <| by
    have e : (block + 8 * Blk.core).toNat = block.toNat + 88 := plus (n := 88) (by simp; omega)
    have e8 : (role s block Blk.core + 8).toNat = (role s block Blk.core).toNat + 8 := plus (n := 8) (by simp; omega)
    have word : memReadU64 u (block + 8 * Blk.core) = role s block Blk.core :=
      read64_same (s := s) (t := { s with mem := u }) (by omega) fun x l _ => hu stack x (by omega)
    have name : memReadPubkey m (role s block Blk.core + 8) = readPubkey s (role s block Blk.core + 8) :=
      key_same (s := s) (t := { s with mem := m }) (by omega) fun x l _ => hm stack x (by omega)
    rw [← name, ← word, ← key]; exact is
  unfold withdraw
  split
  · exact NoMint.none _
  refine only_bind (NoMint.none _) fun _ _ r1 => only_bind (NoMint.none _) fun _ _ r2 => only_bind (NoMint.none _) fun _ _ r3 => ?_
  obtain rfl := (reads r1).symm
  obtain rfl := (reads r2).symm
  obtain rfl := (reads r3).symm
  split
  · exact only_bind (positioned_sends goes) fun _ _ _ => NoMint.none _
  · exact only_bind (collateral_sends goes) fun _ _ _ => NoMint.none _

/-! ### What the calls before it keep -/

/-- From `s` to `t` the accounts of `K` have kept their names, and they are still `Housed`. -/
structure Stays (k : Nat) (room : UInt64 → Nat) (K : UInt64 → Prop) (s t : SvmState) : Prop where
  ran : Ran k s t
  names : ∀ y, K y → readPubkey t (y + 8) = readPubkey s (y + 8)
  housed : Housed room K t

section
variable {j k n : Nat} {room : UInt64 → Nat} {K W : UInt64 → Prop} {s r t : SvmState} {block arr : UInt64}

theorem Stays.trans (a : Stays j room K s r) (b : Stays k room K r t) : Stays (j + k) room K s t :=
  ⟨a.ran.trans b.ran, fun y m => (b.names y m).trans (a.names y m), b.housed⟩

theorem Stays.lets {D : UInt64 → Prop} (ran : Ran k s t) (l : Lets room K W s t D) : Stays k room K s t := ⟨ran, l.names, l.housed⟩

theorem Stays.uses (housed : Housed room K s) (us : Uses k s t) (e : settingOf t = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Stays k room K s t :=
  .lets us.ran (Lets.uses (W := K) (D := fun _ => True) housed us e top)

/-- A write to stack that the run has taken before. -/
theorem Stays.below {a : Nat} (g : Stays k room K s r) (w : Wrote a n r t) (e : settingOf t = settingOf r) (l : a + n ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Stays k room K s t := by
  have m := Lets.low (W := K) (D := fun _ => True) g.housed e fun y (q : ACC_MEM_LO.toNat ≤ y.toNat) => w.mem y (by omega)
  exact ⟨⟨fun y h h' => (w.mem y (by omega)).trans (g.ran.mem y h h'), by rw [w.sp]; exact g.ran.low, by rw [w.sp]; exact g.ran.room⟩,
    fun y q => (m.names y q).trans (g.names y q), m.housed⟩

/-- A write of the program itself into the data of an account. -/
theorem Stays.data {p : UInt64} (housed : Housed room K s) (kp : K p) (e : settingOf t = settingOf s) (sp : t.stackSp = s.stackSp)
    (far : ∀ a : UInt64, a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a) : Stays 0 room K s t :=
  .lets ⟨fun y _ l => far y (.inl (by have := (housed.accounts p kp).1; omega)), by rw [sp]; exact Nat.le_refl _, by rw [sp]; exact Nat.le_refl _⟩
    (Lets.data (W := K) (D := fun _ => True) housed kp kp e far (.inr trivial))

theorem Stays.word {p o v : UInt64} (housed : Housed room K s) (kp : K p) (l : o.toNat ≤ 4096) :
    Stays 0 room K s (s.writeU64 (p + 88 + o) v) :=
  .data housed kp rfl rfl fun _ h => write_far s (housed.accounts p kp) l h

theorem Stays.fees {status reward lp buffer : UInt64} (housed : Housed room K s) (mine : ∀ i ∈ used, K (acct s block i))
    (f : Fees block s t status reward lp buffer) : Stays 3104 room K s t := by
  rcases f with ⟨-, rfl⟩ | ⟨-, -, -, c, -⟩
  · exact ⟨Ran.wide (Uses.refl _).ran (Nat.zero_le _), fun _ _ => rfl, housed⟩
  obtain ⟨there, still, -⟩ := c.steady K mine room housed
  exact ⟨c.ran, fun y m => address_same (housed.accounts y m) (still y m (housed.accounts y m)), there⟩

/-- **The claim or the refresh, and the fee settlement behind it.** -/
theorem Stays.settled (b : Block s block) (housed : Housed room K s) (mine : ∀ i ∈ used, K (acct s block i)) (o : Opened block s r)
    (settle : settleFees block (acct s block Blk.pool + 88) r = .ok () t) (stack : 3600 ≤ s.stackSp.toNat) :
    Stays 3504 room K s t := by
  have g : Stays 400 room K s r := .lets o.ran (o.lets room K housed mine)
  have same (i : UInt64) (q : i.toNat < 13) : acct r block i = acct s block i := b.same o.ran q
  have q := o.ran.room
  obtain ⟨_, _, _, _, fr⟩ := fees_runs (b.keep o.ran) (by omega)
  rw [same Blk.pool (by decide)] at fr
  exact g.trans (.fees g.housed (fun i m => by rw [same i (used_small i m)]; exact mine i m) (fr.2 _ _ settle))

/-- Of an account whose name has been checked, the withdrawal behind the stretch. -/
theorem Stays.elsewhere {name : Pubkey} (g : Stays k room K s t) (i : Input s block 13) (mine : K (role s block Blk.core))
    (core : readPubkey s (role s block Blk.core + 8) = name) (no : name ≠ tokenProgram) :
    readPubkey t (role t block Blk.core + 8) ≠ tokenProgram := by
  rw [show role t block Blk.core = role s block Blk.core from i.same g.ran Blk.core (by decide), g.names _ mine, core]; exact no
end

theorem core_else : coreProgram ≠ tokenProgram := by decide

/-- The claim of a market that is resolved or gone. -/
theorem claimed {block status : UInt64} {s t : SvmState} (b : Block s block) (stack : 272 ≤ s.stackSp.toNat)
    (known : knownMarket (acct s block Blk.market) (acct s block Blk.pool + 88) s = .ok status s) (late : status ≥ 2)
    (run : claimPool block s = .ok () t) : Opened block s t := by
  have read : marketStatus (acct s block Blk.market) (acct s block Blk.pool + 88) s = .ok status s := by
    unfold knownMarket at known
    obtain ⟨x, _, h, k⟩ := bind_ok.mp known
    obtain rfl := (reads h).symm
    obtain ⟨_, _, -, k⟩ := bind_ok.mp k
    obtain ⟨rfl, -⟩ := pure_ok.mp k
    exact h
  obtain ⟨_, op⟩ := claimPool_runs b stack read fun q => by rw [q] at late; exact absurd late (by decide)
  exact op.2 _ _ run

section
variable {room : UInt64 → Nat} {arr data program : UInt64} {s : SvmState}

/-! ### RecoverOrphan -/

/-- **`RecoverOrphan` makes no call that mints.** -/
theorem no_share_by_recovery (i : Input s arr 13) (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr 13)
    (lens : Lengths room s arr 13) : Only NotMint (recoverOrphan arr program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have slot (j : UInt64) (l : j.toNat < 13) : Slots s arr 13 (role s arr j) := ⟨j, l, rfl⟩
  unfold recoverOrphan
  refine only_bind (NoMint.none _) fun v s0 al => only_bind (NoMint.none _) fun _ _ bw => only_bind (NoMint.none _) fun _ _ l1 =>
    only_bind (NoMint.none _) fun _ z1 pl => only_bind (NoMint.none _) fun _ z2 bb => only_bind (NoMint.none _) fun _ _ ro =>
    only_bind (NoMint.none _) fun _ _ l2 => only_bind (NoMint.none _) fun status _ km => only_bind (NoMint.none _) fun _ _ lt =>
    only_bind (NoMint.none _) fun _ z3 cl => only_bind (NoMint.none _) fun _ z4 sf => only_bind (NoMint.none _) fun _ z5 rv => ?_
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  obtain rfl := (block_writable bw).symm
  obtain ⟨e1, e⟩ := acc_ok.mp l1
  obtain rfl := e.symm
  rw [e1, i.same us.ran Blk.pool (by decide)] at pl
  have q0 := us.room; have q0' := us.low
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have ua := us.trans u1
  have q1 := ua.room; have q1' := ua.low
  obtain ⟨u2, -, -, -, -, -, core⟩ := bindings_ok bb (LpTerminal.block_of (i.keep ua.ran)) (by omega)
  have ub := ua.trans u2
  have q2 := ub.room; have q2' := ub.low
  obtain rfl := (reads ro).symm
  obtain ⟨e2, e⟩ := acc_ok.mp l2
  obtain rfl := e.symm
  obtain rfl := (reads km).symm
  obtain ⟨late, e⟩ := require_ok.mp lt
  obtain rfl := e.symm
  have name : readPubkey s (role s arr Blk.core + 8) = coreProgram := by
    rw [← ua.name (near (i.acc Blk.core (by decide)) top).1 (by decide), ← i.same ua.ran Blk.core (by decide)]; exact core
  have g1 : Stays 440 room (Slots s arr 13) s z2 :=
    .uses (housed_slots i spaced lens) ub ((setting_ok bb).trans ((setting_ok pl).trans (setting_ok al))) top
  have at2 (j : UInt64) (l : j.toNat < 13) : acct z2 arr j = role s arr j := i.same ub.ran j l
  have b2 := LpTerminal.block_of (i.keep ub.ran)
  rw [e2] at km
  have o := claimed b2 (by omega) (by rw [at2 Blk.pool (by decide)]; exact km) (of_decide_eq_true late) cl
  have g2 := g1.trans (.settled b2 g1.housed (fun j m => by rw [at2 j (used_small j m)]; exact slot j (used_small j m)) o
    (by rw [at2 Blk.pool (by decide)]; exact sf) (by omega))
  have q3 := g2.ran.room; have q3' := g2.ran.low
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 arr Blk.portfolio = role s arr 3 from i.same g2.ran 3 (by decide)]; exact i.acc 3 (by decide))
  have g3 := g2.below vals.wrote (setting_ok rv) (by omega) top
  refine only_bind (NoMint.none _) fun amount _ l3 => only_bind (NoMint.none _) fun _ _ l4 => only_bind (NoMint.none _) fun _ z6 ct =>
    only_bind (NoMint.none _) fun _ _ l5 => ?_
  obtain rfl := (reads l3).symm
  obtain ⟨-, e⟩ := require_ok.mp l4
  obtain rfl := e.symm
  obtain ⟨-, e⟩ := acc_ok.mp l5
  obtain rfl := e.symm
  have g4 : Stays (440 + 3504) room (Slots s arr 13) s z6 := by
    unfold creditTreasury at ct
    obtain ⟨_, y1, r1, r2⟩ := bind_ok.mp ct
    steps [raise] at r1
    obtain ⟨-, rfl⟩ := r1
    obtain ⟨_, _, l, r3⟩ := bind_ok.mp r2
    obtain ⟨-, e4⟩ := load64_ok.mp l
    obtain rfl := e4.symm
    rw [store64_ok.mp r3]
    have g := g3.trans (.word (o := Pool.treasuryHeld) (v := z5.readU64 (role s arr 0 + 88 + Pool.treasuryHeld) + amount) g3.housed (slot 0 (by decide)) (by decide))
    exact g.trans (.word (o := Pool.treasuryAccrued) g.housed (slot 0 (by decide)) (by decide))
  have q4 := g4.ran.room
  exact only_bind (no_share_by_withdrawal (i.keep g4.ran) (g4.elsewhere i (slot _ (by decide)) name core_else) (by omega))
    fun _ _ _ => NoMint.none _

/-! ### RedeemResolved -/

/-- Where the checks of the holder succeed, the block has Core's program at its place. -/
theorem redeemer_core {p : UInt64} {t : SvmState} (i : Input s arr 16) (run : checkRedeemer arr data program s = .ok p t)
    (stack : 4096 ≤ s.stackSp.toNat) : readPubkey s (role s arr 12 + 8) = coreProgram := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  unfold checkRedeemer at run
  have a0 := LpPassing.past_acc run
  obtain ⟨_, _, sg, a1⟩ := bind_ok.mp a0
  rw [(LpSteps.signed_ok.mp sg).2] at a1
  have a3 := LpPassing.past_writable (LpPassing.past_acc a1)
  obtain ⟨_, _, bw, a4⟩ := bind_ok.mp a3
  rw [block_writable bw] at a4
  have a9 := LpPassing.past_acc (LpPassing.past_writable (LpPassing.past_acc (LpPassing.past_writable (LpPassing.past_acc a4))))
  obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp a9
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have q1 := u1.room
  obtain ⟨_, _, bb, -⟩ := bind_ok.mp b1
  have core := (bindings_ok bb (LpTerminal.block_behind (i.keep u1.ran)) (by omega)).2.2.2.2.2.2
  rw [show acct z1 (arr + 8) Blk.core = role s arr 12 from
    ((LpTerminal.behind (i.keep u1.ran) (by decide)).2 Blk.core (by decide)).trans (i.same u1.ran 12 (by decide)),
    u1.name (near (i.acc 12 (by decide)) top).1 (by decide)] at core
  exact core

/-- **`RedeemResolved` makes no call that mints.** -/
theorem no_share_by_resolved_redemption (i : Input s arr 16) (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr 16)
    (lens : Lengths room s arr 16) : Only NotMint (redeemResolved arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨ib, eb⟩ := LpTerminal.behind i (by decide)
  have slot (j : UInt64) (l : j.toNat < 16) : Slots s arr 16 (role s arr j) := ⟨j, l, rfl⟩
  have slots (j : UInt64) (l : j.toNat < 13) : Slots s arr 16 (role s (arr + 8) j) := by
    rw [eb j l]; exact slot _ (by rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega)
  unfold redeemResolved
  refine only_bind (NoMint.none _) fun p z1 ck => only_bind (NoMint.none _) fun _ z2 cl => only_bind (NoMint.none _) fun _ z3 sf =>
    only_bind (NoMint.none _) fun _ _ l1 => only_bind (NoMint.none _) fun _ _ ms => only_bind (NoMint.none _) fun _ _ r1 =>
    only_bind (NoMint.none _) fun v z4 al => only_bind (NoMint.none _) fun _ z5 rv => only_bind (NoMint.none _) fun pay _ tp =>
    only_bind (NoMint.none _) fun holder _ l2 => only_bind (NoMint.none _) fun dest _ l3 => only_bind (NoMint.none _) fun mint _ l4 =>
    only_bind (NoMint.none _) fun _ _ l5 => only_bind (NoMint.none _) fun _ _ us' => only_bind (NoMint.none _) fun _ _ r2 =>
    only_bind (NoMint.none _) fun shares _ l6 => only_bind (NoMint.none _) fun _ _ l7 => only_bind (NoMint.none _) fun _ _ l8 =>
    only_bind (NoMint.none _) fun _ z6 bn => only_bind (NoMint.none _) fun _ _ l9 => only_bind (NoMint.none _) fun _ _ sp =>
    only_bind (NoMint.none _) fun _ _ r3 => ?_
  have core := redeemer_core i ck (by omega)
  obtain ⟨rfl, u, set, -, -, -, status, known, late⟩ := LpTerminal.redeemer_ok i ck (by omega)
  have q1 := u.room; have q1' := u.low
  have g1 : Stays 368 room (Slots s arr 16) s z1 := .uses (housed_slots i spaced lens) u set top
  have at1 (j : UInt64) (l : j.toNat < 13) : acct z1 (arr + 8) j = role s (arr + 8) j := ib.same u.ran j l
  have b1 := LpTerminal.block_of (ib.keep u.ran)
  have e0 : acct z1 (arr + 8) Blk.pool = role s arr 1 := (at1 _ (by decide)).trans (eb _ (by decide))
  have e2 : acct z1 (arr + 8) Blk.market = role s arr 3 := (at1 _ (by decide)).trans (eb _ (by decide))
  have o := claimed b1 (by omega) (by rw [e0, e2]; exact known) late cl
  have g3 := g1.trans (.settled b1 g1.housed (fun j m => by rw [at1 j (used_small j m)]; exact slots j (used_small j m)) o
    (by rw [e0]; exact sf) (by omega))
  obtain rfl := (reads l1).symm
  obtain rfl := (reads ms).symm
  obtain ⟨-, e⟩ := require_ok.mp r1
  obtain rfl := e.symm
  have q3 := g3.ran.room; have q3' := g3.ran.low
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have g4 := g3.trans (.uses g3.housed us (setting_ok al) (by omega))
  have q4 := g4.ran.room; have q4' := g4.ran.low
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 (arr + 8) Blk.portfolio = role s (arr + 8) 3 from ib.same g4.ran 3 (by decide)]; exact ib.acc 3 (by decide))
  have g5 := g4.below vals.wrote (setting_ok rv) (by omega) top
  have q5 := g5.ran.room; have q5' := g5.ran.low
  obtain rfl := (reads tp).symm
  obtain ⟨e1, e⟩ := acc_ok.mp l2
  obtain rfl := e.symm
  obtain ⟨-, e⟩ := acc_ok.mp l3
  obtain rfl := e.symm
  obtain ⟨e3, e⟩ := acc_ok.mp l4
  obtain rfl := e.symm
  obtain ⟨-, e⟩ := acc_ok.mp l5
  obtain rfl := e.symm
  obtain rfl := (LpSteps.usable_ok us').1.symm
  obtain ⟨-, e⟩ := require_ok.mp r2
  obtain rfl := e.symm
  obtain rfl := (reads l6).symm
  obtain ⟨-, e⟩ := acc_ok.mp l7
  obtain rfl := e.symm
  obtain ⟨e8, e⟩ := acc_ok.mp l8
  obtain rfl := e.symm
  have at5 (j : UInt64) (l : j.toNat < 16) : z5.readU64 (arr + 8 * j) = role s arr j := i.same g5.ran j l
  rw [e1, e3, e8, at5 0 (by decide), at5 2 (by decide), at5 14 (by decide)] at bn
  have order := LpTerminal.burn_sent bn (by omega) (by omega) (i.acc 14 (by decide)) (i.acc 2 (by decide)) (i.acc 0 (by decide))
  have g6 := g5.trans (.lets order.ran (Lets.sent (W := Slots s arr 16) (D := fun _ => True) order g5.housed (by
    simp only [LpTerminal.burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨slot 14 (by decide), slot 2 (by decide), slot 0 (by decide)⟩) (by
    simp only [LpTerminal.burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ => slot 14 (by decide), fun _ => slot 2 (by decide), fun _ => slot 0 (by decide)⟩)))
  have q6 := g6.ran.room
  obtain rfl := (reads l9).symm
  obtain rfl := (reads sp).symm
  obtain ⟨-, e⟩ := require_ok.mp r3
  obtain rfl := e.symm
  exact no_share_by_withdrawal (ib.keep g6.ran) (g6.elsewhere ib (slots _ (by decide)) (by rw [eb _ (by decide)]; exact core) core_else)
    (by omega)

/-! ### SettleLocked -/

/-- **`SettleLocked` makes no call that mints.** -/
theorem no_share_by_settlement (i : Input s arr 17) (own : Near s program) (stack : 8192 ≤ s.stackSp.toNat)
    (spaced : Spaced room s arr 17) (lens : Lengths room s arr 17) : Only NotMint (settleLocked arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨ib, eb⟩ := LpTerminal.behind i (by decide)
  have slot (j : UInt64) (l : j.toNat < 17) : Slots s arr 17 (role s arr j) := ⟨j, l, rfl⟩
  have slots (j : UInt64) (l : j.toNat < 13) : Slots s arr 17 (role s (arr + 8) j) := by
    rw [eb j l]; exact slot _ (by rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega)
  unfold settleLocked
  refine only_bind (NoMint.none _) fun p s1 c1 => only_bind (NoMint.none _) fun bump s2 c2 => only_bind (NoMint.none _) fun _ _ l1 =>
    only_bind (NoMint.none _) fun _ _ r1 => only_bind (NoMint.none _) fun _ m pr => only_bind (NoMint.none _) fun v z4 al =>
    only_bind (NoMint.none _) fun _ z5 rv => only_bind (NoMint.none _) fun pay _ cp => only_bind (NoMint.none _) fun _ z6 rs =>
    only_bind (NoMint.none _) fun _ _ l2 => only_bind (NoMint.none _) fun _ _ r2 => only_bind (NoMint.none _) fun fund _ l3 =>
    only_bind (NoMint.none _) fun _ _ l4 => only_bind (NoMint.none _) fun _ _ rf => only_bind (NoMint.none _) fun _ w we =>
    only_bind (NoMint.none _) fun _ _ l5 => ?_
  obtain ⟨rfl, us1, settler⟩ := settler_ok c1 i (by omega)
  have i1 := i.keep us1.ran
  obtain ⟨us2, empty, -⟩ := epoch_free c2 i1 (by decide) (by have := us1.room; omega)
  have us := us1.trans us2
  rw [show s1.readU64 (arr + 8 * 15) = role s arr 15 from i.same us1.ran 15 (by decide),
    us1.word (near (i.acc 15 (by decide)) top).1 (by decide)] at empty
  have apart : role s arr 15 ≠ role s arr 1 := fun e => by
    have z := settler.pool.2.1
    rw [← e, empty] at z
    exact absurd z (by decide)
  obtain rfl := (reads l1).symm
  obtain ⟨-, e⟩ := require_ok.mp r1
  obtain rfl := e.symm
  have g1 : Stays 600 room (Slots s arr 17) s s2 :=
    .uses (housed_slots i spaced lens) us ((setting_ok c2).trans (setting_ok c1)) top
  have q1 := g1.ran.room; have q1' := g1.ran.low
  have at1 (j : UInt64) (l : j.toNat < 13) : acct s2 (arr + 8) j = role s (arr + 8) j := ib.same us.ran j l
  have b1 := LpTerminal.block_of (ib.keep us.ran)
  have e0 : acct s2 (arr + 8) Blk.pool = role s arr 1 := (at1 _ (by decide)).trans (eb _ (by decide))
  obtain ⟨_, pre⟩ := prepare_runs b1 (by omega)
  rw [e0] at pre
  obtain ⟨z2, z3, u2, h2', o, f⟩ := pre.2 _ _ pr
  have g2 := g1.trans (.uses g1.housed u2 h2' (by omega))
  have q2 := g2.ran.room; have q2' := g2.ran.low
  have at2 (j : UInt64) (l : j.toNat < 13) : acct z2 (arr + 8) j = role s (arr + 8) j := ib.same g2.ran j l
  have g3 := g2.trans (.lets o.ran (o.lets room _ g2.housed fun j m => by
    rw [at2 j (used_small j m)]; exact slots j (used_small j m)))
  have at3 (j : UInt64) (l : j.toNat < 13) : acct z3 (arr + 8) j = role s (arr + 8) j := ib.same g3.ran j l
  have g4 := g3.trans (.fees g3.housed (fun j m => by rw [at3 j (used_small j m)]; exact slots j (used_small j m)) f)
  have q4 := g4.ran.room; have q4' := g4.ran.low
  obtain ⟨ev, sv, u5⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have g5 := g4.trans (.uses g4.housed u5 (setting_ok al) (by omega))
  have q5 := g5.ran.room; have q5' := g5.ran.low
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 (arr + 8) Blk.portfolio = role s (arr + 8) 3 from ib.same g5.ran 3 (by decide)]; exact ib.acc 3 (by decide))
  have g6 := g5.below vals.wrote (setting_ok rv) (by omega) top
  obtain rfl := (reads cp).symm
  have g7 : Stays (600 + 40 + 400 + 3104 + 72) room (Slots s arr 17) s z6 := by
    steps [raise] at rs
    obtain ⟨-, rfl⟩ := rs
    exact g6.trans (.word (o := Pool.settledUnpaid) g6.housed (slot 1 (by decide)) (by decide))
  have q7 := g7.ran.room; have q7' := g7.ran.low
  obtain rfl := (reads l2).symm
  obtain ⟨-, e⟩ := require_ok.mp r2
  obtain rfl := e.symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  obtain rfl := (reads rf).symm
  have at7 (j : UInt64) (l : j.toNat < 17) : role z6 arr j = role s arr j := i.same g7.ran j l
  obtain ⟨_, _, hw⟩ := recorded_runs (i.keep g7.ran) (by omega) ⟨by have := own.1; omega, own.2⟩
    (by rw [at7 15 (by decide), at7 1 (by decide)]; exact apart)
  obtain ⟨y, c, rec'⟩ := hw.2 _ _ we
  have rec' := LpCohortSettled.recorded_same (b := role s arr) rec' (at7 0 (by decide)) (at7 1 (by decide)) (at7 15 (by decide))
  have g8 := g7.trans (.uses g7.housed rec'.before rec'.handled (by omega))
  have g9 := g8.trans (.lets rec'.made.ran (rec'.made.lets room _ g8.housed (slot 0 (by decide)) (slot 15 (by decide))))
  have a15 : Account (role s arr 15) := i.acc 15 (by decide)
  have e88 : (role s arr 15 + 88).toNat = (role s arr 15).toNat + 88 := plus (n := 88) (by have := a15.2; simp; omega)
  have g10 := g9.trans (.data g9.housed (slot 15 (by decide)) rec'.setting rec'.wrote.sp fun x h => rec'.wrote.mem x (by omega))
  have q10 := g10.ran.room
  obtain ⟨-, e⟩ := acc_ok.mp l5
  obtain rfl := e.symm
  exact only_bind (no_share_by_withdrawal (ib.keep g10.ran)
    (g10.elsewhere ib (slots _ (by decide)) (by rw [eb _ (by decide)]; exact settler.core) core_else) (by omega)) fun _ _ _ => NoMint.none _
end

/-! ### The redemption of ExecuteLpRequest -/

section
variable {room : UInt64 → Nat} {arr way v pay lock clock program count : UInt64} {s u : SvmState}

/-- The words that a redemption writes itself lie in the data of three of its accounts and on the stack, so the names stay. -/
theorem noted_names {owed shares : UInt64} (e : LpRedeemed.Entry s arr way v lock)
    (n : LpRedeemSteps.Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock shares) (housed : Housed room (Slots s arr 21) s) :
    (∀ y, Slots s arr 21 y → readPubkey u (y + 8) = readPubkey s (y + 8)) ∧ Housed room (Slots s arr 21) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h2 := e.input.high; have h3 := e.party.high
  have slot (j : UInt64) (l : j.toNat < 21) : Slots s arr 21 (role s arr j) := ⟨j, l, rfl⟩
  have still (y : UInt64) (m : Slots s arr 21 y) (a : UInt64) (h : y.toNat ≤ a.toNat ∧ a.toNat < y.toNat + 88) : u.mem a = s.mem a := by
    have ay := (housed.accounts y m).1
    have far (j : UInt64) (l : j.toNat < 21) : a.toNat < (role s arr j).toNat + 88 ∨ (role s arr j).toNat + 10328 ≤ a.toNat := by
      rcases (housed.beside _ y (slot j l) m).1 with q | q | q
      · rw [q]; omega
      · omega
      · omega
    exact n.far a (far 1 (by decide)) (far 14 (by decide)) (fun _ => far 20 (by decide)) fun _ => by omega
  refine ⟨fun y m => ?_, housed.moved n.setting fun y m => ?_⟩
  · have ay := (housed.accounts y m).2
    have e8 : (y + 8).toNat = y.toNat + 8 := plus (n := 8) (by simp; omega)
    exact key_same (by omega) fun a l r => still y m a ⟨by omega, by omega⟩
  · have ay := (housed.accounts y m).2
    have e80 : (y + 80).toNat = y.toNat + 80 := plus (n := 80) (by simp; omega)
    exact read64_same (by omega) fun a l r => still y m a ⟨by omega, by omega⟩

/-- From the decision on: the lock, the record of the end, the burn, and then the payment. -/
theorem no_share_by_payment (e : LpRedeemed.Entry s arr way v lock) (housed : Housed room (Slots s arr 21) s)
    (core : readPubkey s (role s arr 12 + 8) = coreProgram) : Only NotMint (redeem arr way v pay lock) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.low; have h2 := e.input.high; have h3 := e.party.high; have h5 := e.stack
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := e.input.acc j l
  have a1 := a 1 (by decide); have a14 := a 14 (by decide); have a20 := a 20 (by decide)
  have d1 : Aside (role s arr 1) (role s arr 14) := e.input.apart 1 14 (by decide) (by decide)
  have d2 : Aside (role s arr 20) (role s arr 1) := e.input.apart 20 1 (by decide) (by decide)
  have d3 : Aside (role s arr 20) (role s arr 14) := e.input.apart 20 14 (by decide) (by decide)
  have slot (j : UInt64) (l : j.toNat < 21) : Slots s arr 21 (role s arr j) := ⟨j, l, rfl⟩
  unfold redeem
  refine only_bind (NoMint.none _) fun _ _ l1 => only_bind (NoMint.none _) fun shares _ l2 => only_bind (NoMint.none _) fun _ _ l3 =>
    only_bind (NoMint.none _) fun _ _ l4 => only_bind (NoMint.none _) fun _ _ l5 => only_bind (NoMint.none _) fun owed _ ow => ?_
  obtain ⟨rfl, q⟩ := LpRuns.dataAt_ok l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l4
  obtain rfl := q.symm
  obtain ⟨-, q⟩ := acc_ok.mp l5
  obtain rfl := q.symm
  obtain ⟨q, -⟩ := LpRedeemSteps.owed_ok ow
  obtain rfl := q.symm
  suffices next : ∀ b, b = (if lock = 0 then s else LpRedeemSteps.lockedAs s (role s arr 20) (role s arr 1) (role s arr 14) way lock) →
      Only NotMint (do
        recordEnd way owed 0
        changeShares (arr + 8) (← acc arr 19) 8 (s.readU64 (role s arr 14 + 88 + Req.amount))
        SolanaM.require ((← loadU64 v PoolVal.ordinary) - (← supply (← acc arr 2)) == s.readU64
          (role s arr 14 + 88 + Req.amount)) errAccounting
        withdraw (arr + 8) v (if owed == 0 then role s arr 16 else role s arr 18) pay
        closeEnded way) b by
    by_cases z : lock = 0
    · subst z
      rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true by decide)]
      exact next s (ite_eq_left rfl).symm
    · rw [ite_eq_left (show (lock != 0) = true by simpa using z)]
      refine only_bind (NoMint.none _) fun _ b lk => ?_
      exact next b ((LpRedeemSteps.lock_ok lk e.party.lot rfl rfl (by omega) a20 a1 d2 e.lot).2.trans (ite_eq_right z).symm)
  intro b eb
  obtain ⟨keepB, -⟩ := LpRedeemSteps.locked_same (s := s) (lock := lock) (way := way) a1 a20 a14 (by
    omega) d1 e.request d2 e.lot d3 e.reserved
  rw [← eb] at keepB
  have lowB {p : UInt64} (h : p.toNat + 8 ≤ way.toNat + 32) : b.readU64 p = s.readU64 p := by
    subst eb
    split
    · rfl
    have ew : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
    unfold LpRedeemSteps.lockedAs
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), LpRedeemSteps.low_word a1 (by decide) (by omega),
      LpRedeemSteps.low_word a20 (by decide) (by omega), LpRedeemSteps.low_word a20 (by decide) (by omega),
      LpRedeemSteps.low_word a20 (by decide) (by omega)]
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
  refine only_bind (NoMint.none _) fun _ u re => only_bind (NoMint.none _) fun _ _ l6 => only_bind (NoMint.none _) fun _ y bn =>
    only_bind (NoMint.none _) fun _ _ l7 => only_bind (NoMint.none _) fun _ _ l8 => only_bind (NoMint.none _) fun _ _ l9 =>
    only_bind (NoMint.none _) fun _ _ r1 => ?_
  obtain ⟨-, -, eu⟩ := LpRedeemSteps.record_ok re ((lowB (by omega)).trans e.party.pool)
    ((lowB (by omega)).trans e.party.request) a1 a14 d1 e.request
    (by rw [LpCollected.byte_at keepB a14 (by decide)]; exact e.kind)
  have n : LpRedeemSteps.Noted s u (role s arr 1) (role s arr 20) (role s arr 14) way owed lock (b.readU64 (role s arr 14 + 88 + Req.amount)) := by
    rw [eu, eb]
    exact LpRedeemSteps.noted_of ⟨a1, a20, a14, by omega, ⟨d1, e.request⟩, ⟨d2, e.lot⟩, LpRedeemSteps.aside_symm d3⟩ e.reserved e.party.lot
  obtain ⟨names, there⟩ := noted_names e n housed
  have iu := LpRedeemed.noted_input e n
  have slotu (j : UInt64) (l : j.toNat < 21) : role u arr j = role s arr j := LpRedeemed.noted_slot e n j l
  obtain ⟨ib, eb'⟩ := LpTerminal.behind iu (by decide)
  have bu := LpTerminal.block_of ib
  have su := congrArg UInt64.toNat n.sp
  have low (j : UInt64) (l : j.toNat < 13) : acct u (arr + 8) j = role s arr (j + 1) := (eb' j l).trans (slotu _ (by
    rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega))
  obtain ⟨e6, q⟩ := acc_ok.mp l6
  obtain rfl := q.symm
  rw [e6, show u.readU64 (arr + 8 * 19) = role s arr 19 from slotu 19 (by decide)] at bn
  have burn := (LpRedeemSteps.burn_runs bu (a 19 (by decide)) (by rw [low _ (by decide)]; exact a 2 (by decide)) (by omega)).2 _ _ bn
  have seats : ∀ x ∈ (LpRedeemSteps.burns (acct u (arr + 8)) (role s arr 19) (s.readU64 (role s arr 14 + 88 + Req.amount))).accounts,
      Slots s arr 21 x.1 := by
    simp only [LpRedeemSteps.burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> first | exact slot 19 (by decide) | (rw [low _ (by decide)]; exact slot _ (by decide))
  have g : Stays 416 room (Slots s arr 21) u y :=
    .lets burn.ran (Lets.sent (W := Slots s arr 21) (D := fun _ => True) burn there seats fun x m _ => seats x m)
  have qy := g.ran.room
  obtain rfl := (reads l7).symm
  obtain rfl := (reads l8).symm
  obtain rfl := (reads l9).symm
  obtain ⟨-, q⟩ := require_ok.mp r1
  obtain rfl := q.symm
  have twelve : role u (arr + 8) Blk.core = role s arr 12 := low _ (by decide)
  exact only_bind (no_share_by_withdrawal (ib.keep g.ran) (g.elsewhere ib (by rw [twelve]; exact slot 12 (by decide))
    (by rw [twelve, names _ (slot 12 (by decide))]; exact core) core_else) (by omega)) fun _ _ _ => NoMint.none _

/-- The execution of a request to redeem, behind the checks. -/
theorem no_share_by_priced_redemption (e : LpExecuted.Start room s arr way) (core : readPubkey s (role s arr 12 + 8) = coreProgram) :
    Only NotMint (executePriced arr way (role s arr 14 + 88) clock) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := e.input; have f := e.front; have stack := e.stack
  have h1 := i.low; have h2 := i.high; have h3 := e.party.low; have h4 := e.party.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have ac (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := i.acc j l
  have slot (j : UInt64) (l : j.toNat < 21) : Slots s arr 21 (role s arr j) := ⟨j, l, rfl⟩
  unfold executePriced
  refine only_bind (NoMint.none _) fun v a al => only_bind (NoMint.none _) fun _ _ l1 => only_bind (NoMint.none _) fun _ _ l2 =>
    only_bind (NoMint.none _) fun _ _ l3 => only_bind (NoMint.none _) fun _ _ l4 => only_bind (NoMint.none _) fun _ _ l5 =>
    only_bind (NoMint.none _) fun _ _ l6 => only_bind (NoMint.none _) fun _ _ l7 => only_bind (NoMint.none _) fun _ _ l8 => ?_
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
  refine only_bind (NoMint.none _) fun _ r rp => only_bind (NoMint.none _) fun _ _ l9 => only_bind (NoMint.none _) fun _ m sf =>
    only_bind (NoMint.none _) fun _ z rv => ?_
  rw [ite_eq_right kinda]
  have qa := us.room; have qa' := us.low
  have bs := LpCohortCalls.block_of i (by decide)
  obtain ⟨_, op⟩ := refreshPool_runs (bs.keep us.ran) (by omega)
  have o := op.2 _ _ rp
  have rr := us.ran.trans o.ran
  have qr := rr.room; have qr' := rr.low
  obtain ⟨rfl, q⟩ := LpRuns.dataAt_ok l9
  obtain rfl := q.symm
  obtain ⟨later, reward, lp, buffer, fr⟩ := fees_runs (bs.keep rr) (by omega)
  rw [acct_role] at fr
  have fe := fr.2 _ _ sf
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
  have kept := LpExecuted.kept_fees i f us hs o fe
  have vals := values_ok rv (by omega) (by
    rw [show acct m (arr + 8) Blk.portfolio = role s arr 4 from (acct_role m arr _).trans (i.same rm 4 (by decide))]; exact ac 4 (by decide))
  have wv := vals.wrote
  have hz := setting_ok rv
  have low (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : z.mem y = m.mem y := wv.mem y (.inr (by omega))
  have keptz := kept.low hz low
  have spz := congrArg UInt64.toNat wv.sp
  have rz : Ran 4096 s z := ⟨fun y l l' => (wv.mem y (.inr (by omega))).trans (rm.mem y l l'), by omega, by omega⟩
  have slotz (j : UInt64) (l : j.toNat < 21) : role z arr j = role s arr j := i.same rz j l
  have ne {j k : UInt64} {ks : List UInt64} (h : KeyApart s arr j ks) (mk : k ∈ ks) : role s arr j ≠ role s arr k := fun q =>
    h k mk (congrArg (fun x => readPubkey s (x + 8)) q)
  have p1 := ac 1 (by decide)
  have req : CallFrame.Same (role s arr 14) s z := CallFrame.Same.trans (fun y my => LpCohortSettled.afterFees_far s _ p1 (inside_far (i.apart 1 14 (by decide) (by
    decide)) (ne f.pool (by simp)).symm my))
    (keptz.spares _ (ac 14 (by decide)) (fun j l => f.spaced j 14 l (by decide)) fun _ j mj => f.request j (by revert j; simp))
  have way0 : (z.readU64 way = s.readU64 way) := rz.r64 (by omega) (by omega)
  have wayz (o : UInt64) (l : o.toNat ≤ 32) : z.readU64 (way + o) = s.readU64 (way + o) := by
    have : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact rz.r64 (by omega) (by omega)
  have en : LpRedeemed.Entry z arr way v 0 := by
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
  have flg : z.readU8 (role s arr 14 + 88 + Req.flags) = s.readU8 (role s arr 14 + 88 + Req.flags) := LpCollected.byte_at req
    (ac 14 (by decide)) (by decide)
  -- the decision, from the values on
  unfold executeRedemption
  refine only_bind (NoMint.none _) fun shares _ l1 => only_bind (NoMint.none _) fun _ _ l2 => only_bind (NoMint.none _) fun _ _ l3 =>
    only_bind (NoMint.none _) fun _ _ l4 => only_bind (NoMint.none _) fun _ _ l5 => only_bind (NoMint.none _) fun paid x eq =>
    only_bind (NoMint.none _) fun _ _ l6 => only_bind (NoMint.none _) fun _ _ l7 => only_bind (NoMint.none _) fun _ _ l8 =>
    only_bind (NoMint.none _) fun _ _ l9 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  obtain rfl := (reads l5).symm
  obtain rfl := (reads l6).symm
  obtain ⟨rfl, q⟩ := load8_ok.mp l7
  obtain rfl := q.symm
  obtain rfl := (reads l8).symm
  obtain rfl := (reads l9).symm
  have ux := LpExecuteSteps.payable_uses eq (by omega)
  have ex := LpExecuteSteps.entry_uses en ux (by omega)
  have rx := rz.trans ux.ran
  have slotx (j : UInt64) (l : j.toNat < 21) : role x arr j = role s arr j := i.same rx j l
  have lowx (y : UInt64) (l : ACC_MEM_LO.toNat ≤ y.toNat) : x.mem y = z.mem y := ux.mem y (by omega)
  have keptx := keptz.low (setting_ok eq) lowx
  split
  · exact NoMint.none _
  rename_i go
  obtain ⟨-, -, -, f4⟩ := LpModel.executed_redemption _ _ _ _ _ _ (Bool.not_eq_true _ ▸ go)
  have a14z := (near (s := z) (ac 14 (by decide)) (by omega)).2
  have same : Slots x arr 21 = Slots s arr 21 := funext fun y => propext (by
    constructor <;> rintro ⟨j, l, m⟩ <;> exact ⟨j, l, by first | exact m.trans (slotx j l) | exact m.trans (slotx j l).symm⟩)
  refine no_share_by_payment (room := room) { ex with reserved := fun n => ?_ } (same ▸ keptx.housed) ?_
  · rw [slotx 20 (by decide), slotx 14 (by decide)]
    refine e.own ?_
    have g := f4 n
    rw [ux.byte a14z (by decide), flg] at g
    exact g
  · rw [slotx 12 (by decide), keptx.names _ (slot 12 (by decide))]; exact core

/-- **`ExecuteLpRequest` for a redemption** makes no call that mints. -/
theorem no_share_by_whole_redemption (h : LpRequested.Entry room s arr program count) :
    Only NotMint (executeLpRequest arr program count) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := h.input; have stack := h.stack
  have h1 := i.low; have h2 := i.high
  rw [LpRequestSteps.request_split]
  refine only_bind ((quiet _ _).only _) fun ⟨way, r, clock, priced⟩ e op => ?_
  obtain ⟨rfl, -⟩ := LpRequestSteps.opened_ok op i (by omega) h.own
  dsimp only
  split
  · obtain ⟨st, us, -, c⟩ := h.start op
    have r (j : UInt64) (l : j.toNat < 21) : role e arr j = role s arr j := i.same us.ran j l
    rw [← r 14 (by decide)]
    refine no_share_by_priced_redemption st ?_
    rw [r 12 (by decide), us.name (near (i.acc 12 (by decide)) (by omega)).1 (by decide)]
    exact c.accounts.core
  · exact NoMint.none _
end

end PerpUpG0004.LpWithdrawals
