/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What `RedeemResolved` and `RecoverOrphan` write. Both claim the pool's leg in a resolved market, settle the fees and pay out of the
  capital of the pool; `RedeemResolved` burns shares of the holder besides.
-/
import PerpUpG0004.LpCancelled

set_option autoImplicit false

namespace PerpUpG0004.LpTerminal

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpPassing
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpCreated (Lets)
open PerpUpG0004.LpRedeemed (Heading heading_of)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots)

instance (d v : UInt64) : Reads (terminalPayment d v) := by only_reads [terminalPayment]
instance (a : UInt64) : Reads (requirePortfolio a) := by
  have : ∀ q x y z w, Reads (keyIs q x y z w) := fun q x y z w => by only_reads [keyIs]
  have : ∀ x, Reads (ownedByCore x) := fun x => by only_reads [ownedByCore]
  only_reads [requirePortfolio]
instance (b p : UInt64) : Reads (requireOwnerless b p) := by only_reads [requireOwnerless]

section
variable {room : UInt64 → Nat} {K V : UInt64 → Prop} {block : UInt64} {s r t : SvmState}

/-- **The claim or the refresh, and the fee settlement behind it.** Of the accounts of the block they write market, portfolio, fee
    escrow and vault, and counters of the pool. -/
theorem settled_goes (b : Block s block) (o : Opened block s r)
    (settle : settleFees block (acct s block Blk.pool + 88) r = .ok () t) (stack : 3600 ≤ s.stackSp.toNat)
    (housed : Housed room K s) (mine : ∀ i ∈ used, K (acct s block i))
    (writes : ∀ i ∈ [Blk.pool, Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], V (acct s block i)) (sub : ∀ y, V y → K y)
    (kp : KeyApart s block Blk.pool [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault])
    (km : KeyApart s block Blk.market [Blk.portfolio, Blk.feeEscrow, Blk.vault])
    (kf : KeyApart s block Blk.portfolio [Blk.market, Blk.feeEscrow, Blk.vault]) :
    Goes 3504 room K V (acct s block Blk.pool) s t := by
  have k0 := mine Blk.pool (by decide)
  have a := housed.accounts _ k0
  have l := o.lets room K housed mine
  have pool : Same (acct s block Blk.pool) s r := l.spares _ a (fun y m => housed.beside y _ m k0) fun _ y m => by
    rcases m with rfl | rfl
    · exact kp Blk.market (by simp)
    · exact kp Blk.portfolio (by simp)
  have g1 : Goes 400 room K V (acct s block Blk.pool) s r := .same o.ran (l.more fun y m => by
    rcases m with rfl | rfl
    · exact writes Blk.market (by simp)
    · exact writes Blk.portfolio (by simp)) pool a
  have b' := b.keep o.ran
  have same (i : UInt64) (q : i.toNat < 12) : acct r block i = acct s block i := b.same o.ran q
  have q := o.ran.room
  obtain ⟨status', reward, lp, buffer, fr⟩ := fees_runs b' (by omega)
  rw [same Blk.pool (by decide)] at fr
  have names (i : UInt64) (m : i ∈ used) : readPubkey r (r.readU64 (block + 8 * i) + 8) = readPubkey s (acct s block i + 8) := by
    rw [show r.readU64 (block + 8 * i) = acct s block i from same i (used_small i m)]; exact l.names _ (mine i m)
  have move {x : UInt64} {js : List UInt64} (mx : x ∈ used) (h : KeyApart s block x js)
      (mj : ∀ j ∈ js, j = Blk.market ∨ j = Blk.portfolio ∨ j = Blk.feeEscrow ∨ j = Blk.vault) :
      KeyApart r block x js := fun j m => by
    rw [names x mx, names j (by rcases mj j m with rfl | rfl | rfl | rfl <;> simp [used])]; exact h j m
  have g2 := Goes.fees (room := room) (K := K) (V := V) (fr.2 _ _ settle) g1.lets.housed
    (fun i m => by rw [same i (used_small i m)]; exact mine i m) (fun i m => by
      rw [same i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl
        <;> decide)]
      exact writes i m) (move (by decide) kp (by simp)) (move (by decide) km (by simp)) (move (by decide) kf (by simp))
  rw [same Blk.pool (by decide)] at g2
  exact g1.trans g2 sub

/-- A write to stack that the stretch has taken itself. -/
theorem goes_below {k a n : Nat} {p : UInt64} (g : Goes k room K V p s r) (w : Wrote a n r t) (e : settingOf t = settingOf r)
    (l : a + n ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (kp : K p)
    (sub : ∀ y, V y → K y) : Goes k room K V p s t := by
  have same (y : UInt64) (q : ACC_MEM_LO.toNat ≤ y.toNat) : t.mem y = r.mem y := w.mem y (by omega)
  have pool : Same p r t := fun y h => same y (by have := (g.lets.housed.accounts _ kp).1; have := h.1; omega)
  exact ⟨⟨fun y h h' => (w.mem y (by omega)).trans (g.ran.mem y h h'), by rw [w.sp]; exact g.ran.low,
      by rw [w.sp]; exact g.ran.room⟩,
    g.lets.trans (Lets.low g.lets.housed e same) sub, g.head.trans (heading_of pool),
    fun q h => (pool.word (g.lets.housed.accounts _ kp) h.small).trans (g.words q h)⟩

/-- **A withdrawal** of the pool's capital writes portfolio, vault and the destination. -/
theorem withdraw_goes {v dest amount : UInt64} (b : Block s block) (h : withdraw block v dest amount s = .ok () t)
    (stack : 776 ≤ s.stackSp.toNat) (housed : Housed room K s) (mine : ∀ i ∈ used, K (acct s block i)) (kd : K dest)
    (writes : ∀ i ∈ [Blk.portfolio, Blk.vault], V (acct s block i)) (vd : V dest)
    (kp : KeyApart s block Blk.pool [Blk.portfolio, Blk.vault])
    (kq : readPubkey s (acct s block Blk.pool + 8) ≠ readPubkey s (dest + 8)) : Goes 776 room K V (acct s block Blk.pool) s t := by
  have k0 := mine Blk.pool (by decide)
  rcases (withdraw_checked b (housed.accounts _ kd) stack).2 _ _ h with ⟨-, rfl⟩ | ⟨-, w⟩
  · exact .same (Ran.wide (Uses.refl _).ran (Nat.zero_le _)) (Lets.low housed rfl fun _ _ => rfl) (Same.refl _ _)
      (housed.accounts _ k0)
  have list {P : Seat → Prop} (d : P (acct s block Blk.dex, 0, 0)) (p : P (acct s block Blk.portfolio, 1, 0))
      (o : P (acct s block Blk.pool, 0, 1)) (x : P (dest, 1, 0)) (q : P (acct s block Blk.quote, 0, 0))
      (y : P (acct s block Blk.vault, 1, 0)) (z : P (acct s block Blk.token, 0, 0)) (m : P (acct s block Blk.market, 0, 0)) :
      ∀ a ∈ (withdrawals (acct s block) (s.readU64 (v + PoolVal.positioned)) dest amount).accounts, P a := by
    intro a h
    rcases List.mem_append.mp h with h | h
    · simp only [deposits, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · split at h
      · exact absurd h List.not_mem_nil
      · rw [List.mem_singleton.mp h]; exact m
  have no {a : UInt64} {g : UInt8} {Q : Prop} : ((a, (0 : UInt8), g) : Seat).2.1 ≠ 0 → Q := fun n => absurd rfl n
  refine .sent w.sent housed k0 (list (mine _ (by decide)) (mine _ (by decide)) k0 kd (mine _ (by decide)) (mine _ (by decide))
    (mine _ (by decide)) (mine _ (by decide))) (list no (fun _ => writes _ (by simp)) no (fun _ => vd) no
      (fun _ => writes _ (by simp)) no no) (list no (fun _ => kp _ (by simp)) no (fun _ => kq) no (fun _ => kp _ (by simp)) no no)
end

/-! ### The two stages, seen from the entry of an instruction

    `block` is the place of thirteen accounts in its list, `z` a later state of the run. -/

section
variable {k : Nat} {room : UInt64 → Nat} {K V : UInt64 → Prop} {block : UInt64} {s z r t : SvmState}

theorem small {n : Nat} {js : List UInt64} (h : js.all (fun j => decide (j.toNat < n)) = true) : ∀ j ∈ js, j.toNat < n :=
  fun j m => of_decide_eq_true (List.all_eq_true.mp h j m)

theorem block_of (i : Input s block 12) : Block s block :=
  ⟨i.low, i.high, fun j m => i.acc j (used_small j m), fun j m l h => i.apart j l (used_small j m) (used_small l h)⟩

theorem keys_from (i : Input s block 12) (g : Goes k room K V (role s block 0) s z) (slots : ∀ j : UInt64, j.toNat < 12 →
    K (role s block j)) {x : UInt64} {js : List UInt64} (lx : x.toNat < 12) (lj : ∀ j ∈ js, j.toNat < 12)
    (h : KeyApart s block x js) : KeyApart z block x js := fun j m => by
  rw [i.same g.ran x lx, i.same g.ran j (lj j m), g.lets.names _ (slots x lx), g.lets.names _ (slots j (lj j m))]
  exact h j m

theorem settled_from (i : Input s block 12) (g : Goes k room K V (role s block 0) s z)
    (slots : ∀ j : UInt64, j.toNat < 12 → K (role s block j)) (writes : ∀ j ∈ [(0 : UInt64), 2, 3, 6, 8], V (role s block j))
    (sub : ∀ y, V y → K y) (opened : Opened block z r) (settle : settleFees block (role s block 0 + 88) r = .ok () t)
    (stack : 3600 ≤ z.stackSp.toNat)
    (kp : KeyApart s block 0 [2, 3, 6, 8]) (km : KeyApart s block 2 [3, 6, 8]) (kf : KeyApart s block 3 [2, 6, 8]) :
    Goes (k + 3504) room K V (role s block 0) s t ∧ Ran 3504 z t := by
  have e (j : UInt64) (l : j.toNat < 12) : acct z block j = role s block j := i.same g.ran j l
  have e0 := e 0 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide); have e6 := e 6 (by decide)
  have e8 := e 8 (by decide)
  have two := settled_goes (room := room) (K := K) (V := V) (block_of (i.keep g.ran)) opened (by rw [e0]; exact settle) stack
    g.lets.housed
    (fun j m => by rw [e j (used_small j m)]; exact slots j (used_small j m)) (fun j m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl
      · rw [e0]; exact writes 0 (by simp)
      · rw [e2]; exact writes 2 (by simp)
      · rw [e3]; exact writes 3 (by simp)
      · rw [e6]; exact writes 6 (by simp)
      · rw [e8]; exact writes 8 (by simp)) sub (keys_from i g slots (by decide) (small rfl) kp)
    (keys_from i g slots (by decide) (small rfl) km) (keys_from i g slots (by decide) (small rfl) kf)
  rw [e0] at two
  exact ⟨g.trans two sub, two.ran⟩

theorem claimed_from {status : UInt64} (i : Input s block 12) (g : Goes k room K V (role s block 0) s z)
    (slots : ∀ j : UInt64, j.toNat < 12 → K (role s block j)) (writes : ∀ j ∈ [(0 : UInt64), 2, 3, 6, 8], V (role s block j))
    (sub : ∀ y, V y → K y) (claim : claimPool block z = .ok () r) (settle : settleFees block (role s block 0 + 88) r = .ok () t)
    (known : knownMarket (role s block 2) (role s block 0 + 88) z = .ok status z) (late : status ≥ 2)
        (stack : 3600 ≤ z.stackSp.toNat)
    (kp : KeyApart s block 0 [2, 3, 6, 8]) (km : KeyApart s block 2 [3, 6, 8]) (kf : KeyApart s block 3 [2, 6, 8]) :
    Goes (k + 3504) room K V (role s block 0) s t := by
  have e0 : acct z block Blk.pool = role s block 0 := i.same g.ran 0 (by decide)
  have e2 : acct z block Blk.market = role s block 2 := i.same g.ran 2 (by decide)
  have read : marketStatus (role s block 2) (role s block 0 + 88) z = .ok status z := by
    unfold knownMarket at known
    obtain ⟨x, _, h, k⟩ := bind_ok.mp known
    obtain rfl := (reads h).symm
    obtain ⟨_, _, -, k⟩ := bind_ok.mp k
    obtain ⟨rfl, -⟩ := pure_ok.mp k
    exact h
  obtain ⟨_, op⟩ := claimPool_runs (block_of (i.keep g.ran)) (by omega) (by rw [e0, e2]; exact read) fun q => by
    rw [q] at late; exact absurd late (by decide)
  exact (settled_from i g slots writes sub (op.2 _ _ claim) settle stack kp km kf).1

/-- A call that names the pool only where it may not write. -/
theorem sent_from {m : Nat} {o : Order} {p : UInt64} (g : Goes k room K V p s z) (h : Sent m o z t) (kp : K p)
    (names : ∀ a ∈ o.accounts, K a.1) (writes : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → V a.1) (sub : ∀ y, V y → K y)
    (away : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → readPubkey s (p + 8) ≠ readPubkey s (a.1 + 8)) : Goes (k + m) room K V p s t :=
  g.trans (.sent h g.lets.housed kp names writes fun a m w => by
    rw [g.lets.names _ kp, g.lets.names _ (names a m)]; exact away a m w) sub

theorem withdrawn_from {v dest amount : UInt64} (i : Input s block 12) (g : Goes k room K V (role s block 0) s z)
    (slots : ∀ j : UInt64, j.toNat < 12 → K (role s block j)) (writes : ∀ j ∈ [(3 : UInt64), 8], V (role s block j))
    (sub : ∀ y, V y → K y) (vd : V dest) (run : withdraw block v dest amount z = .ok () t) (stack : 776 ≤ z.stackSp.toNat)
    (kp : KeyApart s block 0 [2, 3, 6, 8]) (kd : readPubkey s (role s block 0 + 8) ≠ readPubkey s (dest + 8)) :
    Goes (k + 776) room K V (role s block 0) s t := by
  have e (j : UInt64) (l : j.toNat < 12) : acct z block j = role s block j := i.same g.ran j l
  have e0 := e 0 (by decide); have e3 := e 3 (by decide); have e8 := e 8 (by decide)
  have kz := keys_from i g slots (x := 0) (by decide) (small rfl) kp
  have two := withdraw_goes (room := room) (K := K) (V := V) (block_of (i.keep g.ran)) run stack g.lets.housed
    (fun j m => by rw [e j (used_small j m)]; exact slots j (used_small j m)) (sub _ vd) (fun j m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · rw [e3]; exact writes 3 (by simp)
      · rw [e8]; exact writes 8 (by simp)) vd (fun j m => kz j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> simp)) (by
      rw [show acct z block Blk.pool = _ from e0, g.lets.names _ (slots 0 (by decide)), g.lets.names _ (sub _ vd)]; exact kd)
  rw [show acct z block Blk.pool = _ from e0] at two
  exact g.trans two sub

/-- A counter of the pool that no request reads: treasury, unowned capital. -/
theorem counted (g : Goes k room K V (role s block 0) s z) (housed : K (role s block 0)) (writes : V (role s block 0))
    (sub : ∀ y, V y → K y) {o : UInt64} (x : UInt64) (l : 536 ≤ o.toNat ∧ o.toNat ≤ 552 ∨ o.toNat = 624) :
    Goes k room K V (role s block 0) s (z.writeU64 (role s block 0 + 88 + o) x) :=
  g.trans (.put g.lets.housed housed writes (by omega) fun q h => by unfold LpPassing.Kept at h; omega) sub

theorem credited {amount : UInt64} (g : Goes k room K V (role s block 0) s z) (housed : K (role s block 0))
    (writes : V (role s block 0)) (sub : ∀ y, V y → K y) (run : creditTreasury (role s block 0 + 88) amount z = .ok () t) :
    Goes k room K V (role s block 0) s t := by
  unfold creditTreasury at run
  obtain ⟨_, y1, r1, r2⟩ := bind_ok.mp run
  steps [raise] at r1
  have e1 := r1.2
  obtain ⟨_, _, l, r3⟩ := bind_ok.mp r2
  obtain ⟨e3, e4⟩ := load64_ok.mp l
  rw [e3, e4] at r3
  have e2 := store64_ok.mp r3
  have g1 := counted g housed writes sub (o := Pool.treasuryHeld) (z.readU64 (role s block 0 + 88 + Pool.treasuryHeld) + amount)
    (by decide)
  rw [← e1] at g1
  have g2 := counted g1 housed writes sub (o := Pool.treasuryAccrued)
      (y1.readU64 (role s block 0 + 88 + Pool.treasuryAccrued) + amount)
    (by decide)
  rw [← e2] at g2
  exact g2
end

/-! ### RecoverOrphan -/

/-- A recovery that passes its checks has seen the pool's account as a portfolio. -/
theorem ownerless_portfolio {block p : UInt64} {s t : SvmState} (run : requireOwnerless block p s = .ok () t) :
    ∃ a, requirePortfolio a t = .ok () t := by
  unfold requireOwnerless at run
  iterate 9 (obtain ⟨_, _, _, run⟩ := bind_ok.mp run)
  obtain ⟨_, _, _, last⟩ := bind_ok.mp run
  have same := reads last
  exact ⟨_, same ▸ (same ▸ last : _)⟩

/-- **`RecoverOrphan`** writes market, portfolio, fee escrow and vault, and counters of the pool. -/
theorem orphan_pass {arr program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 12) (own : Near s program)
    (stack : 8192 ≤ s.stackSp.toNat) (run : recoverOrphan arr program s = .ok () t) (spaced : Spaced room s arr 12)
    (lens : Lengths room s arr 12) (kp : KeyApart s arr 0 [2, 3, 6, 8]) (km : KeyApart s arr 2 [3, 6, 8])
    (kf : KeyApart s arr 3 [2, 6, 8]) : IsPool s (role s arr 0) program ∧ Passes s t arr 12 0 [] [2, 3, 6, 8] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have p0 : Account (role s arr 0) := i.acc 0 (by decide)
  unfold recoverOrphan at run
  obtain ⟨v, s0, al, a1⟩ := bind_ok.mp run
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 56 ≤ _; omega)
  have n56 : PoolVal.block.toNat = 56 := rfl
  obtain ⟨_, _, bw, a2⟩ := bind_ok.mp a1
  obtain rfl := (block_writable bw).symm
  have a3 := past_acc a2
  rw [i.same us.ran 0 (by decide)] at a3
  obtain ⟨_, z1, pl, a4⟩ := bind_ok.mp a3
  have q0 := us.room; have q0' := us.low
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have q1 := u1.room; have q1' := u1.low
  have ua := us.trans u1
  obtain ⟨_, z2, bb, a5⟩ := bind_ok.mp a4
  have u2 := (bindings_ok bb (block_of (i.keep ua.ran)) (by omega)).1
  have ub := ua.trans u2
  have q2 := u2.room; have q2' := u2.low
  obtain ⟨_, _, ro, a6⟩ := bind_ok.mp a5
  obtain rfl := (reads ro).symm
  have a7 := past_acc a6
  rw [i.same ub.ran Blk.market (by decide)] at a7
  obtain ⟨status, _, km', a8⟩ := bind_ok.mp a7
  obtain rfl := (reads km').symm
  obtain ⟨late, a9⟩ := past_require a8
  obtain ⟨_, z3, cl, b1⟩ := bind_ok.mp a9
  obtain ⟨_, z4, sf, b2⟩ := bind_ok.mp b1
  have sl (j : UInt64) (l : j.toNat < 12) : Slots s arr 12 (role s arr j) := ⟨j, l, rfl⟩
  have sub : ∀ y, Opens s arr 0 [2, 3, 6, 8] y → Slots s arr 12 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact sl 0 (by decide)
    · exact sl j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> decide)
  have g1 : Goes 440 room (Slots s arr 12) (Opens s arr 0 [2, 3, 6, 8]) (role s arr 0) s z2 :=
    .uses (ub.more (by omega)) ((setting_ok bb).trans ((setting_ok pl).trans (setting_ok al))) (housed_slots i spaced lens) top p0
  have wr (j : UInt64) (m : j ∈ [(2 : UInt64), 3, 6, 8]) : Opens s arr 0 [2, 3, 6, 8] (role s arr j) := .inr ⟨j, m, rfl⟩
  have g3 := claimed_from i g1 sl (fun j m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl rfl
    · exact wr j m) sub cl sf km' (of_decide_eq_true late) (by omega) kp km kf
  clear g1
  obtain ⟨_, z5, rv, b3⟩ := bind_ok.mp b2
  have q3 := g3.ran.room; have q3' := g3.ran.low
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 arr Blk.portfolio = role s arr 3 from i.same g3.ran 3 (by decide)]; exact i.acc 3 (by decide))
  have g4 := goes_below g3 vals.wrote (setting_ok rv) (by omega) top (sl 0 (by decide)) sub
  have q4 := g4.ran.room
  have b4 := (past_require (past_load b3)).2
  generalize z5.readU64 _ = amount at b4
  obtain ⟨_, z6, ct, b5⟩ := bind_ok.mp b4
  have g5 := credited g4 (sl 0 (by decide)) (.inl rfl) sub ct
  have b6 := past_acc b5
  rw [show z6.readU64 (arr + 8 * Blk.feeEscrow) = role s arr 6 from i.same g5.ran 6 (by decide)] at b6
  obtain ⟨_, z7, wd, b7⟩ := bind_ok.mp b6
  have g6 := withdrawn_from i g5 sl (fun j m => wr j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl <;> decide)) sub (wr 6 (by simp)) wd (by have := g5.ran.room; omega) kp (kp 6 (by simp))
  obtain ⟨_, _, l, b8⟩ := bind_ok.mp b7
  obtain ⟨l1, l2⟩ := load64_ok.mp l
  rw [l1, l2] at b8
  have b9 := store64_ok.mp b8
  have g7 := counted g6 (sl 0 (by decide)) (.inl rfl) sub (o := Pool.ownerlessAccrued)
      (z7.readU64 (s.readU64 (arr + 8 * 0) + 88 + Pool.ownerlessAccrued) + amount)
    (by decide)
  rw [b9]
  exact ⟨pool_back isPool us (near p0 top) own, g7.passes i spaced⟩

/-! ### RedeemResolved -/

/-- The token program's order to burn `amount` of `account` (8). It names the holder as signer. -/
def burns (token account mint holder amount : UInt64) : Order where
  program := token
  accounts := [(account, 1, 0), (mint, 1, 0), (holder, 0, 1)]
  op := 8
  amount := some amount

/-- Three entries, three descriptions and the head of the call, as the token program's burn lays them out in its block. -/
theorem three_seats {b x y z program data len : UInt64} {w1 g1 w2 g2 w3 g3 : UInt8} {o1 o2 o3 o4 o5 o6 o7 : Unit}
    {s s3 s4 s5 s6 s7 s8 u : SvmState} (room : b.toNat + 272 < 2 ^ 64)
    (m1 : writeMeta (b + 40) x w1 g1 s = .ok o1 s3) (m2 : writeMeta (b + 40 + 16) y w2 g2 s3 = .ok o2 s4)
    (m3 : writeMeta (b + 40 + 32) z w3 g3 s4 = .ok o3 s5) (i1 : writeAccountInfo (b + 88) x s5 = .ok o4 s6)
    (i2 : writeAccountInfo (b + 88 + 56) y s6 = .ok o5 s7) (i3 : writeAccountInfo (b + 88 + 112) z s7 = .ok o6 s8)
    (hd : writeInstruction b (program + 8) (b + 40) 3 data len s8 = .ok o7 u) :
    Rows u (b + 40) (b + 88) [(x, w1, g1), (y, w2, g2), (z, w3, g3)] ∧ Wrote b.toNat 256 s u ∧
      Head u b (program + 8) (b + 40) 3 data len := by
  have ad (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n ≤ 271) : (b + o).toNat = b.toNat + n := by rw [← e]; exact plus (by omega)
  have n1 := ad 40 40 rfl (by decide); have n2 := ad 56 56 rfl (by decide); have n3 := ad 72 72 rfl (by decide)
  have n4 := ad 88 88 rfl (by decide); have n5 := ad 144 144 rfl (by decide); have n6 := ad 200 200 rfl (by decide)
  have o1 : (b + 88 + 8).toNat = b.toNat + 96 := by rw [UInt64.add_assoc]; exact ad 96 96 rfl (by decide)
  have o2 : (b + 144 + 8).toNat = b.toNat + 152 := by rw [UInt64.add_assoc]; exact ad 152 152 rfl (by decide)
  have o3 : (b + 200 + 8).toNat = b.toNat + 208 := by rw [UInt64.add_assoc]; exact ad 208 208 rfl (by decide)
  have j2 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc]; rfl
  have j3 : b + 40 + 32 = b + 72 := by rw [UInt64.add_assoc]; rfl
  have j4 : b + 56 + 16 = b + 72 := by rw [UInt64.add_assoc]; rfl
  have j5 : b + 88 + 56 = b + 144 := by rw [UInt64.add_assoc]; rfl
  have j6 : b + 88 + 112 = b + 200 := by rw [UInt64.add_assoc]; rfl
  have j7 : b + 144 + 56 = b + 200 := by rw [UInt64.add_assoc]; rfl
  rw [j2] at m2
  rw [j3] at m3
  rw [j5] at i2
  rw [j6] at i3
  have k1 := entry_ok m1 (by omega); have k2 := entry_ok m2 (by omega); have k3 := entry_ok m3 (by omega)
  have k4 := info_ok i1 (by omega); have k5 := info_ok i2 (by omega); have k6 := info_ok i3 (by omega)
  obtain ⟨head, w9⟩ := head_ok hd (by omega)
  have wide {a n : Nat} {v w : SvmState} (h : Wrote a n v w) (l : b.toNat ≤ a) (r : a + n ≤ b.toNat + 256) :
      Wrote b.toNat 256 v w := h.wide l r
  have t6 := k6.2.touched.trans w9.touched
  have t5 := k5.2.touched.trans t6
  have t4 := k4.2.touched.trans t5
  have t3 := k3.2.touched.trans t4
  have t2 := k2.2.touched.trans t3
  refine ⟨⟨⟨k1.1.keep t2 (by omega) fun x h => by omega, t5.word k4.1 (by omega) fun x h => by omega⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩,
    (wide k1.2 (by omega) (by omega)).also <| (wide k2.2 (by omega) (by omega)).also <| (wide k3.2 (by omega) (by omega)).also <|
      (wide k4.2 (by omega) (by omega)).also <| (wide k5.2 (by omega) (by omega)).also <| (wide k6.2 (by omega) (by omega)).also <|
      wide w9 (by omega) (by omega), head⟩
  · rw [j2]; exact k2.1.keep t3 (by omega) fun x h => by omega
  · rw [j5]; exact t6.word k5.1 (by omega) fun x h => by omega
  · rw [j2, j4]; exact k3.1.keep t4 (by omega) fun x h => by omega
  · rw [j5, j7]; exact w9.touched.word k6.1 (by omega) fun x h => by omega

/-- **The burn of a holder's shares** is one order to the Token program, for exactly this amount out of this token account. `c`
    is what holds of the order and of the memory in which it goes out. -/
theorem burned_runs {token account mint holder amount : UInt64} {c : Calls} {s : SvmState} (room : 272 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account account) (a2 : Account mint) (a3 : Account holder)
    (seen : ∀ m j, Unwritten s m → Placed (burns token account mint holder amount) m j → c m j) :
    Runs [c] (Sent 272 (burns token account mint holder amount) s) (tokenBurn token account mint holder amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold tokenBurn
  refine .next fun b s0 al => .next fun _ s1 d1 => .next fun _ s2 d2 => .next fun _ s3 m1 => .next fun _ s4 m2 =>
    .next fun _ s5 m3 => .next fun _ s6 i1 => .next fun _ s7 i2 => .next fun _ s8 i3 => .next fun _ u hd => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (272 : UInt64).toNat = 272 := rfl
  have set : settingOf u = settingOf s := (setting_ok hd).trans <| (setting_ok i3).trans <| (setting_ok i2).trans <|
    (setting_ok i1).trans <| (setting_ok m3).trans <| (setting_ok m2).trans <| (setting_ok m1).trans <|
    (setting_ok d2).trans <| (setting_ok d1).trans (setting_ok al)
  have n7 : (b + 256).toNat = b.toNat + 256 := plus (n := 256) (by simp; omega)
  have n8 : (b + 256 + 1).toNat = b.toNat + 257 := by rw [UInt64.add_assoc]; exact plus (n := 257) (by simp; omega)
  have x1 := store8_ok.mp d1
  rw [UInt64.add_zero] at x1
  have x2 := store64_ok.mp d2
  have w1 : Wrote b.toNat 272 s0 s1 := by rw [x1]; exact (wrote8 _).wide (by omega) (by omega)
  have w2' := wrote64 s1 (p := b + 256 + 1) (v := amount) (by omega)
  rw [← x2] at w2'
  obtain ⟨rows, w3, head⟩ := three_seats (by omega) m1 m2 m3 i1 i2 i3 hd
  have use : Uses 272 s u := us.wrote ((w1.also (w2'.wide (by omega) (by omega))).also (w3.wide (by omega) (by omega))) (by omega)
  have high : ∀ a ∈ (burns token account mint holder amount).accounts, Account a.1 := by
    simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨a1, a2, a3⟩
  have op : u.mem (b + 256) = 8 := by
    rw [w3.mem _ (by omega), w2'.mem _ (by omega), x1]
    simp [SvmState.writeU8]
  have am : u.readU64 (b + 256 + 1) = amount := by
    rw [w3.r64 (by omega) (by omega), x2]
    exact SvmState.readU64_writeU64_same ..
  exact ⟨(sent_as (o := burns token account mint holder amount) use e top rows head rfl op ⟨rfl, am⟩ (by simp [burns]) high
      seen).1, (LpCreated.raw_runs (o := burns token account mint holder amount) (data := fun _ _ => True) use set e top rows
      head rfl trivial (by simp [burns]) high).2⟩

/-- An accepted burn is one call that keeps what `Sent` says. -/
theorem burn_sent {token account mint holder amount : UInt64} {s t : SvmState}
    (h : tokenBurn token account mint holder amount s = .ok () t) (room : 272 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account account) (a2 : Account mint) (a3 : Account holder) :
    Sent 272 (burns token account mint holder amount) s t :=
  (burned_runs (c := fun _ _ => True) room top a1 a2 a3 fun _ _ _ _ => trivial).2 _ _ h

/-- The pool block begins at the second account. -/
theorem behind {s : SvmState} {arr : UInt64} {n : Nat} (i : Input s arr n) (more : 13 ≤ n) : Input s (arr + 8) 12 ∧
    ∀ j : UInt64, j.toNat < 12 → role s (arr + 8) j = role s arr (j + 1) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have n8 : (arr + 8).toNat = arr.toNat + 8 := plus (n := 8) (by simp; omega)
  have e (j : UInt64) : role s (arr + 8) j = role s arr (j + 1) := by
    show s.readU64 _ = s.readU64 _
    rw [UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm 8]
    rfl
  have n (j : UInt64) (l : j.toNat < 12) : (j + 1).toNat = j.toNat + 1 := plus (n := 1) (by simp; omega)
  refine ⟨⟨by omega, by omega, fun j l => ?_, fun j k lj lk => ?_⟩, fun j _ => e j⟩
  · show Account (role s (arr + 8) j)
    rw [e]; exact i.acc _ (by rw [n j l]; omega)
  · show Aside (role s (arr + 8) j) (role s (arr + 8) k)
    rw [e, e]; exact i.apart _ _ (by rw [n j lj]; omega) (by rw [n k lk]; omega)

/-- The keys of pool, market and portfolio, at their places in the block. -/
theorem keys_behind {s : SvmState} {arr : UInt64} {n : Nat} (i : Input s arr n) (more : 13 ≤ n) (kp : KeyApart s arr 1 [3, 4, 7, 9])
    (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9]) :
    KeyApart s (arr + 8) 0 [2, 3, 6, 8] ∧ KeyApart s (arr + 8) 2 [3, 6, 8] ∧ KeyApart s (arr + 8) 3 [2, 6, 8] := by
  have eb := (behind i more).2
  have key {x : UInt64} {js : List UInt64} (lx : x.toNat < 12) (lj : ∀ j ∈ js, j.toNat < 12)
      (h : KeyApart s arr (x + 1) (js.map (· + 1))) : KeyApart s (arr + 8) x js := fun j m => by
    have a := h (j + 1) (List.mem_map_of_mem m)
    change readPubkey s (role s arr (x + 1) + 8) ≠ readPubkey s (role s arr (j + 1) + 8) at a
    rw [← eb x lx, ← eb j (lj j m)] at a
    exact a
  exact ⟨key (by decide) (small rfl) kp, key (by decide) (small rfl) km, key (by decide) (small rfl) kf⟩

/-- An account that belongs to the Token program after a stretch did so before, with the same authority, unless its key is one of
    those that the stretch may write. -/
theorem owned_before {k n : Nat} {room : UInt64 → Nat} {s z : SvmState} {arr p x : UInt64} {js : List UInt64} (i : Input s arr n)
    (spaced : Spaced room s arr n) (lx : x.toNat < n) (g : Goes k room (Slots s arr n) (Opens s arr p js) (role s arr p) s z)
    {o : Pubkey} (np : nameOf s arr x ≠ nameOf s arr p) (own : Purse z (role s arr x) o) :
    Purse s (role s arr x) o ∨ ∃ j ∈ js, nameOf s arr x = nameOf s arr j := by
  by_cases w : ∃ j ∈ js, nameOf s arr x = nameOf s arr j
  · exact .inr w
  have keep : Same (role s arr x) s z := g.lets.spares _ (i.acc x lx) (fun y ⟨j, lj, e⟩ => e ▸ spaced j x lj lx) fun _ y m => by
    rcases m with rfl | ⟨j, m, rfl⟩
    · exact np
    · exact fun e => w ⟨j, m, e⟩
  exact .inl ⟨(keep.key (i.acc x lx) (o := 40) (by decide)).symm.trans own.1,
    (LpAccounts.name_at keep (i.acc x lx) (by decide)).symm.trans own.2⟩

theorem block_behind {s : SvmState} {arr : UInt64} (i : Input s arr 15) : Block s (arr + 8) := block_of (behind i (by decide)).1

/-- The checks of the holder: they use stack only. -/
theorem redeemer_ok {arr data program p : UInt64} {s t : SvmState} (i : Input s arr 15)
    (run : checkRedeemer arr data program s = .ok p t) (stack : 4096 ≤ s.stackSp.toNat) :
    p = role s arr 1 + 88 ∧ Uses 368 s t ∧ settingOf t = settingOf s ∧ IsPool s (role s arr 1) program ∧
      (s.readU8 (role s arr 0 + 1) ≠ 0 ∧ nameOf s arr 10 = quoteMint) ∧
      Purse t (role s arr 13) (nameOf s arr 0) ∧
      requirePortfolio (role s arr 4) t = .ok () t ∧
      ∃ status, knownMarket (role s arr 3) (role s arr 1 + 88) t = .ok status t ∧ status ≥ 2 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n8 : (arr + 8).toNat = arr.toNat + 8 := plus (n := 8) (by simp; omega)
  unfold checkRedeemer at run
  have a0 := past_acc run
  obtain ⟨_, _, sg, a1⟩ := bind_ok.mp a0
  obtain ⟨signed, same⟩ := signed_ok.mp sg
  rw [same] at a1
  have a2 := past_acc a1
  have a3 := past_writable a2
  obtain ⟨_, _, bw, a4⟩ := bind_ok.mp a3
  rw [block_writable bw] at a4
  have a5 := past_acc a4
  have a6 := past_writable a5
  have a7 := past_acc a6
  have a8 := past_writable a7
  have a9 := past_acc a8
  obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp a9
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have q1 := u1.room; have q1' := u1.low
  obtain ⟨_, z2, bb, b2⟩ := bind_ok.mp b1
  obtain ⟨u2, -, quote, -⟩ := bindings_ok bb (block_behind (i.keep u1.ran)) (by omega)
  have u := u1.trans u2
  have nine : acct z1 (arr + 8) Blk.quote = role s arr 10 :=
    ((behind (i.keep u1.ran) (by decide)).2 9 (by decide)).trans (i.same u1.ran 10 (by decide))
  rw [nine, u1.name (near (i.acc 10 (by decide)) top).1 (by decide)] at quote
  have at_ (j : UInt64) (l : j.toNat < 15) : z2.readU64 (arr + 8 * j) = role s arr j := i.same u.ran j l
  have named : readPubkey z2 (z2.readU64 (arr + 8 * 0) + 8) = nameOf s arr 0 := by
    rw [at_ 0 (by decide)]; exact u.name (near (i.acc 0 (by decide)) top).1 (by decide)
  have b3 := past_acc b2
  rw [at_ 13 (by decide)] at b3
  have b4 := past_acc b3
  obtain ⟨_, _, ka, b5⟩ := bind_ok.mp b4
  steps [keyAt, acc_ok] at ka
  obtain ⟨rfl, ek⟩ := ka
  rw [ek] at b5
  obtain ⟨own', _, tk, b6⟩ := bind_ok.mp b5
  obtain ⟨rfl, k⟩ := tokens_ok tk
  obtain ⟨yes, b7⟩ := past_require b6
  have b8 := past_load b7
  have b9 := past_balance b8
  have c1 := (past_require b9).2
  have c2 := past_acc c1
  rw [at_ 3 (by decide)] at c2
  obtain ⟨status, _, km, c3⟩ := bind_ok.mp c2
  obtain rfl := (reads km).symm
  obtain ⟨late, c4⟩ := past_require c3
  have c5 := past_acc c4
  have four :=
    ((behind (i.keep u.ran) (by decide)).2 3 (by decide)).trans (i.same u.ran 4 (by decide))
  obtain ⟨_, _, pf, c6⟩ := bind_ok.mp c5
  have same := reads pf
  rw [same] at pf c6
  obtain ⟨rfl, rfl⟩ := pure_ok.mp c6
  refine ⟨rfl, u, (setting_ok bb).trans (setting_ok pl), isPool, ⟨signed, quote⟩, ⟨(k yes).1, (k yes).2.2.2.trans named⟩, ?_,
    status, km, of_decide_eq_true late⟩
  have e : t.readU64 (arr + 8 + 8 * Blk.portfolio) = role s arr 4 := four
  rw [e] at pf
  exact pf

/-- After the checks, the claim and the fee settlement, market, portfolio, fee escrow and vault may have been written, and
    counters of the pool. -/
theorem swept_goes {arr data program p : UInt64} {s z1 z2 z3 : SvmState} {room : UInt64 → Nat} (i : Input s arr 15)
    (stack : 8192 ≤ s.stackSp.toNat) (ck : checkRedeemer arr data program s = .ok p z1) (cl : claimPool (arr + 8) z1 = .ok () z2)
    (sf : settleFees (arr + 8) p z2 = .ok () z3) (spaced : Spaced room s arr 15)
    (lens : Lengths room s arr 15) (kp : KeyApart s arr 1 [3, 4, 7, 9]) (km : KeyApart s arr 3 [4, 7, 9])
    (kf : KeyApart s arr 4 [3, 7, 9]) :
    Goes (368 + 3504) room (Slots s arr 15) (Opens s arr 1 [3, 4, 7, 9]) (role s (arr + 8) 0) s z3 := by
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨ib, eb⟩ := behind i (by decide)
  have e0 : role s (arr + 8) 0 = role s arr 1 := eb 0 (by decide)
  have sl (j : UInt64) (l : j.toNat < 15) : Slots s arr 15 (role s arr j) := ⟨j, l, rfl⟩
  have slots (j : UInt64) (l : j.toNat < 12) : Slots s arr 15 (role s (arr + 8) j) := by
    rw [eb j l]; exact sl _ (by rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega)
  have sub : ∀ y, Opens s arr 1 [3, 4, 7, 9] y → Slots s arr 15 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact sl 1 (by decide)
    · exact sl j ((small rfl : ∀ j ∈ [(3 : UInt64), 4, 7, 9], j.toNat < 15) j m)
  have wr (j : UInt64) (m : j ∈ [(3 : UInt64), 4, 7, 9]) : Opens s arr 1 [3, 4, 7, 9] (role s arr j) := .inr ⟨j, m, rfl⟩
  obtain ⟨kp', km', kf'⟩ := keys_behind i (by decide) kp km kf
  obtain ⟨rfl, u, set, -, -, -, -, status, known, late⟩ := redeemer_ok i ck (by omega)
  have q1 := u.room
  have g1 : Goes 368 room (Slots s arr 15) (Opens s arr 1 [3, 4, 7, 9]) (role s (arr + 8) 0) s z1 :=
    .uses u set (housed_slots i spaced lens) top (by rw [e0]; exact i.acc 1 (by decide))
  rw [← e0] at known sf
  have known3 : knownMarket (role s (arr + 8) 2) (role s (arr + 8) 0 + 88) z1 = .ok status z1 := by
    rw [eb 2 (by decide)]; exact known
  exact claimed_from ib g1 slots (fun j m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · rw [e0]; exact .inl rfl
    · rw [eb 2 (by decide)]; exact wr 3 (by simp)
    · rw [eb 3 (by decide)]; exact wr 4 (by simp)
    · rw [eb 6 (by decide)]; exact wr 7 (by simp)
    · rw [eb 8 (by decide)]; exact wr 9 (by simp)) sub cl sf known3 late (by omega) kp' km' kf'

/-- **`RedeemResolved`** writes share mint, market, portfolio, fee escrow, vault, the holder's shares (13) and the destination
    (15), and counters of the pool. -/
theorem terminal_pass {arr data program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 15)
    (stack : 8192 ≤ s.stackSp.toNat) (run : redeemResolved arr data program s = .ok () t) (spaced : Spaced room s arr 15)
    (lens : Lengths room s arr 15) (kp : KeyApart s arr 1 [2, 3, 4, 7, 9, 13, 14]) (km : KeyApart s arr 3 [4, 7, 9])
    (kf : KeyApart s arr 4 [3, 7, 9]) :
    IsPool s (role s arr 1) program ∧ Purse s (role s arr 13) (nameOf s arr 0) ∧
      (Purse s (role s arr 14) (nameOf s arr 0) ∨ ∃ j ∈ [(3 : UInt64), 4, 7, 9], nameOf s arr 14 = nameOf s arr j) ∧
          Passes s t arr 15 1 [] [2, 3, 4, 7, 9, 13, 14] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨ib, eb⟩ := behind i (by decide)
  have e0 : role s (arr + 8) 0 = role s arr 1 := eb 0 (by decide)
  have sl (j : UInt64) (l : j.toNat < 15) : Slots s arr 15 (role s arr j) := ⟨j, l, rfl⟩
  have slots (j : UInt64) (l : j.toNat < 12) : Slots s arr 15 (role s (arr + 8) j) := by
    rw [eb j l]; exact sl _ (by rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega)
  have sub {js : List UInt64} (l : ∀ j ∈ js, j.toNat < 15) : ∀ y, Opens s arr 1 js y → Slots s arr 15 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact sl 1 (by decide)
    · exact sl j (l j m)
  have wr (j : UInt64) (m : j ∈ [(3 : UInt64), 4, 7, 9]) : Opens s arr 1 [3, 4, 7, 9] (role s arr j) := .inr ⟨j, m, rfl⟩
  obtain ⟨kp', -, -⟩ := keys_behind i (by decide) (fun j m => kp j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl <;> simp)) km kf
  unfold redeemResolved at run
  obtain ⟨p, z1, ck, a1⟩ := bind_ok.mp run
  obtain ⟨_, z2, cl, a2⟩ := bind_ok.mp a1
  obtain ⟨_, z3, sf, a3⟩ := bind_ok.mp a2
  have g3 := swept_goes i stack ck cl sf spaced lens (fun j m => kp j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl <;> simp)) km kf
  obtain ⟨rfl, u, -, isPool, -, tok, -⟩ := redeemer_ok i ck (by omega)
  have a4 := past_acc a3
  obtain ⟨_, _, ms, a5⟩ := bind_ok.mp a4
  obtain rfl := (reads ms).symm
  have a6 := (past_require a5).2
  obtain ⟨v, z4, al, a7⟩ := bind_ok.mp a6
  have q3 := g3.ran.room; have q3' := g3.ran.low
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 56 ≤ _; omega)
  have n56 : PoolVal.block.toNat = 56 := rfl
  have g4 := g3.trans (.uses us (setting_ok al) g3.lets.housed (by omega) (by rw [e0]; exact i.acc 1 (by decide))) (sub (small rfl))
  have q4 := g4.ran.room; have q4' := g4.ran.low
  obtain ⟨_, z5, rv, a8⟩ := bind_ok.mp a7
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 (arr + 8) Blk.portfolio = role s (arr + 8) 3 from ib.same g4.ran 3 (by decide)]; exact ib.acc 3 (by decide))
  have g5 := goes_below g4 vals.wrote (setting_ok rv) (by omega) top (by rw [e0]; exact sl 1 (by decide)) (sub (small rfl))
  clear g3 g4 vals
  have q5 := g5.ran.room; have q5' := g5.ran.low
  have at5 (j : UInt64) (l : j.toNat < 15) : z5.readU64 (arr + 8 * j) = role s arr j := i.same g5.ran j l
  obtain ⟨pay, _, tp, b1⟩ := bind_ok.mp a8
  obtain rfl := (reads tp).symm
  have b2 := past_acc b1
  rw [at5 0 (by decide)] at b2
  have b3 := past_acc b2
  rw [at5 14 (by decide)] at b3
  have b4 := past_acc b3
  rw [at5 2 (by decide)] at b4
  have b5 := past_acc b4
  obtain ⟨good, _, us', b6⟩ := bind_ok.mp b5
  obtain ⟨eu, ok⟩ := usable_ok us'
  rw [eu] at b6
  obtain ⟨yes, b7⟩ := past_require b6
  have b8 := past_load b7
  have b9 := past_acc b8
  have c1 := past_acc b9
  rw [at5 13 (by decide)] at c1
  obtain ⟨_, z6, bn, c2⟩ := bind_ok.mp c1
  have c3 := past_load c2
  obtain ⟨_, _, sp, c4⟩ := bind_ok.mp c3
  obtain rfl := (reads sp).symm
  have c5 := (past_require c4).2
  have order := burn_sent bn (by omega) (by omega) (i.acc 13 (by decide)) (i.acc 2 (by decide)) (i.acc 0 (by decide))
  have wide : ∀ y, Opens s arr 1 [3, 4, 7, 9] y → Opens s arr 1 [2, 3, 4, 7, 9, 13, 14] y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨j, by 
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl <;> simp, rfl⟩
  have g5' : Goes _ room (Slots s arr 15) (Opens s arr 1 [2, 3, 4, 7, 9, 13, 14]) (role s (arr + 8) 0) s z5 :=
    ⟨g5.ran, g5.lets.more wide, g5.head, g5.words⟩
  have wr' (j : UInt64) (m : j ∈ [(2 : UInt64), 3, 4, 7, 9, 13, 14]) : Opens s arr 1 [2, 3, 4, 7, 9, 13, 14] (role s arr j) :=
    .inr ⟨j, m, rfl⟩
  have g6 := sent_from g5' order (by rw [e0]; exact sl 1 (by decide)) (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨sl 13 (by decide), sl 2 (by decide), sl 0 (by decide)⟩) (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ => wr' 13 (by simp), fun _ => wr' 2 (by simp), fun n => absurd rfl n⟩) (sub (small rfl)) (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [e0]
      exact ⟨fun _ => kp 13 (by simp), fun _ => kp 2 (by simp), fun n => absurd rfl n⟩)
  have q6 := g6.ran.room
  have g7 := withdrawn_from ib g6 slots (fun j m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [eb 3 (by decide)]; exact wr' 4 (by simp)
    · rw [eb 8 (by decide)]; exact wr' 9 (by simp)) (sub (small rfl)) (wr' 14 (by simp)) c5 (by omega) kp'
    (by rw [e0]; exact kp 14 (by simp))
  rw [e0] at g7
  have n14 := near (i.acc 13 (by decide)) top
  rw [e0] at g5
  exact ⟨isPool, tok.back u n14, owned_before i spaced (by decide) g5 (kp 14 (by simp)).symm
    ⟨(ok yes).1, (ok yes).2.2.2.1.trans (g5.lets.names _ (sl 0 (by decide)))⟩,
    g7.passes i spaced⟩

end PerpUpG0004.LpTerminal
