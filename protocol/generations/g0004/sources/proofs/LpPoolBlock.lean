/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the instructions share that value the pool or pay out of it: what the checks of the pool block establish, the claim
  of a resolved position, the withdrawal of the pool's capital, and the values that they compute with. Nothing is assumed
  about what Core writes.
-/
import PerpUpG0004.LpCreated

set_option autoImplicit false

namespace PerpUpG0004.LpPoolBlock

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated
open PerpUpG0004.LpAccounts (role held)

instance (a : UInt64) : Silent (blockWritable a) := by silent [blockWritable]
instance (a b c : UInt64) (d : UInt64) : Silent (addressDiff a b c d) := by silent [addressDiff]
instance (a : UInt64) : Silent (requirePortfolio a) := by silent [requirePortfolio]
instance (a b : UInt64) : Silent (requirePoolPortfolio a b) := by silent [requirePoolPortfolio]
instance (a b : UInt64) : Silent (marketBindings a b) := by silent [marketBindings]
instance (a : UInt64) : Silent (requireCore a) := by silent [requireCore]
instance (a b c : UInt64) : Silent (paymentBindings a b c) := by silent [paymentBindings]
instance (a b c : UInt64) : Silent (blockBindings a b c) := by silent [blockBindings]
instance (a : UInt64) : Silent (supply a) := by silent [supply]
instance (a b : UInt64) : Silent (sum64 a b) := by silent [sum64]
instance (a b c d : UInt64) : Silent (seePlace a b c d) := by silent [seePlace]
instance (a : UInt64) : Silent (poolPlace a) := by silent [poolPlace]
instance (a b : UInt64) : Silent (legAt a b) := by silent [legAt]
instance (a : UInt64) : Silent (pendingProfit a) := by silent [pendingProfit]
instance (a : UInt64) : Silent (holdsPosition a) := by silent [holdsPosition]
instance (a b : UInt64) : Silent (poolBuffer a b) := by silent [poolBuffer]
instance (a b : UInt64) : Silent (heldContracts a b) := by silent [heldContracts]
instance (a : UInt64) : Silent (positionValue a) := by silent [positionValue]
instance (a : UInt64) : Silent (poolReserve a) := by silent [poolReserve]
instance (a : UInt64) : Silent (checkOpenMark a) := by silent [checkOpenMark]
instance (a b : UInt64) : Silent (readValues a b) := by silent [readValues]
instance (a b : UInt64) : Silent (needsLook a b) := by silent [needsLook]
instance (a : UInt64) : Silent (lookMove a) := by silent [lookMove]
instance (a : UInt64) : Silent (lookGains a) := by silent [lookGains]
instance (a b : UInt64) : Silent (checkLook a b) := by silent [checkLook]
instance (a b : UInt64) : Silent (readLook a b) := by silent [readLook]
instance (a b c : UInt64) : Silent (readPriced a b c) := by silent [readPriced]
instance (a b : UInt64) : Silent (marketSwept a b) := by silent [marketSwept]
instance (a b : UInt64) : Silent (evidenceUsable a b) := by silent [evidenceUsable]
instance (a b c : UInt64) (d : Bool) : Silent (checkValuation a b c d) := by silent [checkValuation]

instance (a : UInt64) : Reads (supply a) := by only_reads [supply]
instance (a b : UInt64) : Reads (sum64 a b) := by only_reads [sum64]
instance (a : UInt64) : Reads (pendingProfit a) := by only_reads [pendingProfit]
instance (a b : UInt64) : Reads (poolBuffer a b) := by only_reads [poolBuffer]
instance (a b : UInt64) : Reads (heldContracts a b) := by only_reads [heldContracts]
instance (a : UInt64) : Reads (positionValue a) := by only_reads [positionValue]
instance (a : UInt64) : Reads (poolReserve a) := by only_reads [poolReserve]
instance (a b : UInt64) : Reads (needsLook a b) := by only_reads [needsLook]
instance (a : UInt64) : Reads (lookMove a) := by only_reads [lookMove]
instance (a : UInt64) : Reads (lookGains a) := by only_reads [lookGains]
instance (a b : UInt64) : Reads (checkLook a b) := by only_reads [checkLook]
instance (a b : UInt64) : Reads (marketSwept a b) := by only_reads [marketSwept]

/-! ### The checks -/

abbrev coreProgram : Pubkey := ⟨CORE_PROGRAM_0, CORE_PROGRAM_1, CORE_PROGRAM_2, CORE_PROGRAM_3⟩

theorem shift (arr j : UInt64) : arr + 8 + 8 * j = arr + 8 * (j + 1) := by
  rw [UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm (8 * j)]; rfl

/-- The pool block of the instruction begins at its account 1. -/
theorem acct_role (s : SvmState) (arr j : UInt64) : acct s (arr + 8) j = s.readU64 (arr + 8 * (j + 1)) := by unfold acct; rw [shift]

theorem block_of {s : SvmState} {arr : UInt64} {n : Nat} (i : Input s arr n) (big : 12 < n) : Block s (arr + 8) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have small (j : UInt64) (m : j ∈ used) : (j + 1).toNat < n := by
    have l := used_small j m
    have : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    omega
  exact ⟨by omega, by omega, fun j m => by rw [acct_role]; exact i.acc _ (small j m), fun j m k l => by
    rw [acct_role, acct_role]; exact i.apart _ _ (small j m) (small k l)⟩

theorem block_writable {b : UInt64} {u : Unit} {s t : SvmState} (h : blockWritable b s = .ok u t) : t = s := by
  steps [blockWritable, acc_ok] at h
  obtain ⟨_, _, a1, _, _, a2, _, _, a3, _, _, a4, _, _, a5, a6⟩ := h
  exact (writes_ok a6).trans <| (writes_ok a5).trans <| (writes_ok a4).trans <| (writes_ok a3).trans <| (writes_ok a2).trans (writes_ok a1)

theorem address_uses {m key program target r : UInt64} {s t : SvmState} (h : addressDiff m key program target s = .ok r t) (room : 184 ≤ s.stackSp.toNat) :
    Uses 184 s t := by
  steps [addressDiff] at h
  obtain ⟨b, v, al, _, _, h1, h2⟩ := h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : seedBlock.toNat = 184 := rfl
  have w : b.toNat + 176 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  exact us.wrote ((start_wrote h1 (by decide) w).also (diff_wrote h2 (by decide) w)) (by omega)

/-- The check of the pool's account only reads. -/
theorem poolPortfolio_same {block p : UInt64} {u : Unit} {s t : SvmState} (h : requirePoolPortfolio block p s = .ok u t) : t = s := by
  have : ∀ q a b c d, Reads (keyIs q a b c d) := fun q a b c d => by only_reads [keyIs]
  have : ∀ a, Reads (ownedByCore a) := fun a => by only_reads [ownedByCore]
  have : ∀ a, Reads (requirePortfolio a) := fun a => by only_reads [requirePortfolio]
  have : Reads (requirePoolPortfolio block p) := by only_reads [requirePoolPortfolio]
  exact reads h

theorem bindings_ok {block p program : UInt64} {u : Unit} {s t : SvmState} (h : blockBindings block p program s = .ok u t) (b : Block s block)
    (room : 184 ≤ s.stackSp.toNat) :
    Uses 184 s t ∧ readPubkey s (acct s block Blk.shareMint + 8) = readPubkey s (p + Pool.shareMint) ∧
      readPubkey s (acct s block Blk.quote + 8) = quoteMint ∧ readPubkey s (acct s block Blk.token + 8) = tokenProgram ∧
      readPubkey s (acct s block Blk.market + 8) = readPubkey s (p + Pool.market) ∧
      readPubkey s (acct s block Blk.portfolio + 8) = readPubkey s (p + Pool.portfolio) ∧
      readPubkey s (acct s block Blk.core + 8) = coreProgram := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := b.low; have := b.high; omega
  steps [blockBindings, marketBindings, paymentBindings, acc_ok, keyAt, key_ok, requireQuoteMint, requireTokenProgram, requireCore, is_ok] at h
  obtain ⟨share, mk, pf, _, w, held, -, _, v, d, -, -, -, -, quote, token, core, fin⟩ := h
  have same : w = s := poolPortfolio_same held
  subst w
  have us := address_uses d room
  have name (i : UInt64) (m : i ∈ used) : readPubkey v (v.readU64 (block + 8 * i) + 8) = readPubkey s (acct s block i + 8) := by
    rw [b.same us.ran (used_small i m)]
    exact us.name (near (b.acc i m) top).1 (by decide)
  exact ⟨by rw [fin]; exact us, share, (name _ (by decide)).symm.trans (of_decide_eq_true quote), (name _ (by decide)).symm.trans (of_decide_eq_true token), mk, pf,
    (name _ (by decide)).symm.trans (of_decide_eq_true core)⟩

/-! ### The claim of a resolved position -/

/-- Core's order to claim the leg at `place` of the pool's portfolio in a resolved market (17). The order names no signer. -/
def claims (P : UInt64 → UInt64) (place : UInt64) : Calls :=
  Raw (P Blk.core) [(P Blk.market, 1, 0), (P Blk.portfolio, 1, 0)] 2 fun m d => m d = 17 ∧ m (d + 1) = place.toUInt8

theorem claimed_runs {block place : UInt64} {s : SvmState} (b : Block s block) (room : 272 ≤ s.stackSp.toNat) :
    Runs [claims (acct s block) place] (Sent 272 ⟨acct s block Blk.core, [(acct s block Blk.market, 1, 0), (acct s block Blk.portfolio, 1, 0)], 17, none⟩ s)
      (claimResolved block place) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold claimResolved
  refine .next fun buf s0 al => .next fun _ _ a1 => .next fun _ s1 k1 => .next fun _ _ a2 => .next fun _ s2 k2 => .next fun _ _ d1 => .next fun _ s3 d2 =>
    .next fun _ _ k4 => .next fun _ u k5 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (272 : UInt64).toNat = 272 := rfl
  have handled : settingOf u = settingOf s := (setting_ok k5).trans <| (setting_ok k4).trans <| (setting_ok d2).trans <|
      (setting_ok d1).trans <|
    (setting_ok k2).trans <| (setting_ok a2).trans <| (setting_ok k1).trans <| (setting_ok a1).trans (setting_ok al)
  obtain ⟨rfl, q1⟩ := acc_ok.mp a1
  obtain rfl := q1.symm
  obtain ⟨rfl, q2⟩ := acc_ok.mp a2
  obtain rfl := q2.symm
  steps [entry] at k1
  steps [entry] at k2
  obtain ⟨_, _, m1, i1⟩ := k1
  obtain ⟨_, _, m2, i2⟩ := k2
  obtain rfl := store8_ok.mp d1
  obtain rfl := store8_ok.mp d2
  steps [keyAt, acc_ok] at k4
  obtain ⟨rfl, rfl⟩ := k4
  have z : buf.toNat + 256 < 2 ^ 64 := by omega
  have word {l : List Seat} {v : SvmState} (f : Filled s0 v buf 88 256 l) (i : UInt64) (k : i.toNat < 12) : v.readU64 (block + 8 * i) = acct s block i := by
    have e := slot h2 k
    exact (f.word (by omega) (by omega)).trans (b.same us.ran k)
  have f1 := (Filled.start (b := buf) (i := 88) (n := 256) (s := s0)).add (c := 0) m1 i1 (b.same us.ran (by decide)) rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (word f1 _ (by decide)) rfl (by decide) z
  have e1 := slot h2 (i := Blk.core) (by decide)
  have e0 : (Blk.core).toNat = 11 := rfl
  have b0 : (buf + 256).toNat = buf.toNat + 256 := plus (n := 256) (by simp; omega)
  have b1 : (buf + 257).toNat = buf.toNat + 257 := plus (n := 257) (by simp; omega)
  have w1 := wrote8 s2 (p := buf + 256) (v := 17)
  have w2 := wrote8 (s2.writeU8 (buf + 256) 17) (p := buf + 257) (v := place.toUInt8)
  have w := (w1.wide (a := buf.toNat + 256) (n := 2) (by omega) (by omega)).also (w2.wide (by omega) (by omega))
  rw [w.r64 (by omega) (by omega), word f2 _ (by decide)] at k5
  refine laid_runs (o := ⟨acct s block Blk.core, [(acct s block Blk.market, 1, 0), (acct s block Blk.portfolio, 1, 0)], 17, none⟩) (i := 88) (d := 256) (len := 2)
    us e (by omega) f2 w k5 handled rfl (by simp) (fun m same => ?_)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨b.acc _ (by decide), b.acc _ (by decide)⟩)
  have q : buf + 256 + 1 = buf + 257 := by rw [UInt64.add_assoc]; rfl
  refine ⟨(same _ (by omega)).trans ((w2.mem _ (by omega)).trans (by simp [SvmState.writeU8])), ?_⟩
  rw [q]
  exact (same _ (by omega)).trans (by simp [SvmState.writeU8])

/-! ### The withdrawal -/

/-- Core's order to pay `amount` out of the pool's capital into `tokens` (7). The order names the pool as signer. If the pool holds a
    position, the market follows as an eighth account, which the order does not name as writable. -/
def withdrawals (P : UInt64 → UInt64) (positioned tokens amount : UInt64) : Order where
  program := P Blk.core
  accounts := (deposits P tokens amount).accounts ++ if positioned = 0 then [] else [(P Blk.market, 0, 0)]
  op := 7
  amount := some amount

theorem withdrawals_high {s : SvmState} {block positioned tokens amount : UInt64} (b : Block s block) (g : Account tokens) :
    ∀ a ∈ (withdrawals (acct s block) positioned tokens amount).accounts, Account a.1 := by
  intro a m
  rcases List.mem_append.mp m with m | m
  · exact deposits_high b g a m
  · by_cases z : positioned = 0
    · rw [ite_eq_left z] at m; cases m
    · rw [ite_eq_right z, List.mem_singleton] at m
      subst m; exact b.acc _ (by decide)

/-- An eighth account behind the data of an order with seven, then the head and the seeds. -/
theorem eighth {buf x amount program : UInt64} {op : UInt8} {l : List Seat} {o1 o2 o3 : Unit} {s m m1 m2 m3 u : SvmState} (f : Filled s m buf 168 616 l) (len : l.length = 7)
    (m8 : writeMeta (buf + 152) x 0 0 ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount) = .ok o1 m1) (i8 : writeAccountInfo (buf + 560) x m1 = .ok o2 m2)
    (k : writeInstruction buf (program + 8) (buf + 40) 8 (buf + 616) 9 m2 = .ok o3 m3) (w : Wrote (buf.toNat + 632) 144 m3 u) (z : buf.toNat + 776 < 2 ^ 64) :
    Rows u (buf + 40) (buf + 168) (l ++ [(x, 0, 0)]) ∧ Head u buf (program + 8) (buf + 40) 8 (buf + 616) 9 ∧ u.mem (buf + 616) = op ∧ u.readU64 (buf + 616 + 1) = amount ∧
      Touched (fun x => buf.toNat ≤ x ∧ x < buf.toNat + 776) s u := by
  have ad (o : UInt64) (h : o.toNat ≤ 776) : (buf + o).toNat = buf.toNat + o.toNat := plus (by omega)
  have e0 : (buf + 616).toNat = buf.toNat + 616 := ad 616 (by decide)
  have e1 : (buf + 617).toNat = buf.toNat + 617 := ad 617 (by decide)
  have e3 : (buf + 40).toNat = buf.toNat + 40 := ad 40 (by decide)
  have e4 : (buf + 168).toNat = buf.toNat + 168 := ad 168 (by decide)
  have e5 : (buf + 152).toNat = buf.toNat + 152 := ad 152 (by decide)
  have e6 : (buf + 560).toNat = buf.toNat + 560 := ad 560 (by decide)
  have q7 : buf + 616 + 1 = buf + 617 := by rw [UInt64.add_assoc]; rfl
  have n1 : (152 : UInt64).toNat = 152 := rfl
  have n2 : (560 : UInt64).toNat = 560 := rfl
  have w8 := wrote8 m (p := buf + 616) (v := op)
  have w64 := wrote64 (m.writeU8 (buf + 616) op) (p := buf + 617) (v := amount) (by omega)
  have a0 : ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount).readU64 (buf + 617) = amount := SvmState.readU64_writeU64_same ..
  have b0 : ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount).mem (buf + 616) = op := (w64.mem _ (by omega)).trans (by simp [SvmState.writeU8])
  have t0 := w8.touched.trans w64.touched
  generalize (m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount = d at *
  obtain ⟨g1, g2, t1⟩ := seat_ok (n := 616) m8 i8 (by decide) (by omega)
  obtain ⟨hd, wh⟩ := head_ok k (by omega)
  have t2 := wh.touched
  have t3 := w.touched
  have t23 := t2.trans t3
  have r2 := rows_keep t1 l (rows_keep t0 l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)) (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)
  have r3 := rows_add (a := (x, 0, 0)) l r2 (by omega) (by omega) (by omega) (by omega) g1 g2
  have len' : (l ++ [((x, 0, 0) : Seat)]).length = 8 := by rw [List.length_append, len]; rfl
  have a1 := t1.word a0 (by omega) (fun x h => by omega)
  have all := ((f.only.trans t0).trans t1).trans t23
  refine ⟨rows_keep t23 _ r3 (by omega) (by omega) (fun x h => by omega) (fun x h => by omega), hd.keep t3 (by omega) (fun x h => by omega),
    (t23.mem _ (by omega)).trans ((t1.mem _ (by omega)).trans b0), ?_, fun x h => all.mem x (by omega), all.sp, all.calls⟩
  rw [q7]
  exact t23.word a1 (by omega) (fun x h => by omega)

/-- **A withdrawal of the pool's capital** is one order to Core, for exactly this amount into this token account. -/
theorem withdrawn_runs {block tokens positioned amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat) :
    Runs [Placed (withdrawals (acct s block) positioned tokens amount)] (Sent 776 (withdrawals (acct s block) positioned tokens amount) s)
      (if positioned != 0 then withdrawPositioned block tokens amount else moveCollateral block tokens 7 amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  have n : (776 : UInt64).toNat = 776 := rfl
  have high := withdrawals_high (positioned := positioned) (amount := amount) b g
  by_cases z : positioned = 0
  · subst z
    rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true by decide)]
    unfold moveCollateral
    refine .next fun buf s0 al => .next fun _ s1 k1 => .next fun _ _ k2 => .next fun _ s2 k3 => .next fun _ _ k4 => .next fun sg u k5 => ?_
    obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
    have handled : settingOf u = settingOf s := (setting_ok k5).trans <| (setting_ok k4).trans <| (setting_ok k3).trans <|
        (setting_ok k2).trans <|
      (setting_ok k1).trans (setting_ok al)
    obtain ⟨m, f, rfl⟩ := collateral_ok k1 (by omega) h2
    steps [keyAt, acc_ok] at k2
    obtain ⟨rfl, rfl⟩ := k2
    obtain ⟨-, rfl⟩ := acc_ok.mp k4
    have e1 := slot h2 (i := Blk.core) (by decide)
    have e0 : (Blk.core).toNat = 11 := rfl
    rw [beyond f (by omega), b.same us.ran (by decide)] at k3
    rw [deposits_same fun i l => b.same us.ran l] at f
    have e4 : (buf + 632).toNat = buf.toNat + 632 := plus (n := 632) (by simp; omega)
    exact goes_out b us e handled f k3 (signs_ok k5 (by omega)) rfl (deposits_high (amount := amount) b g) fun _ _ _ p => p
  · rw [ite_eq_left (show (positioned != 0) = true by simpa using z)]
    unfold withdrawPositioned
    refine .next fun buf s0 al => .next fun _ s1 k1 => .next fun _ _ k2 => .next fun _ s1' k0 => .next fun _ _ k2' => .next fun _ s2 k3 => .next fun _ _ k4 => .next fun sg u k5 => ?_
    obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
    have handled : settingOf u = settingOf s := (setting_ok k5).trans <| (setting_ok k4).trans <| (setting_ok k3).trans <|
        (setting_ok k2').trans <| (setting_ok k0).trans <|
      (setting_ok k2).trans <| (setting_ok k1).trans (setting_ok al)
    have at' (i : UInt64) (l : i.toNat < 12) := b.same us.ran l
    obtain ⟨m, f, rfl⟩ := collateral_ok k1 (by omega) h2
    steps [entry] at k0
    obtain ⟨_, _, m8, i8⟩ := k0
    obtain ⟨rfl, rfl⟩ := acc_ok.mp k2
    steps [keyAt, acc_ok] at k2'
    obtain ⟨rfl, rfl⟩ := k2'
    obtain ⟨-, rfl⟩ := acc_ok.mp k4
    have n1 : (152 : UInt64).toNat = 152 := rfl
    have n2 : (560 : UInt64).toNat = 560 := rfl
    have i0 : (Blk.core).toNat = 11 := rfl
    have i2 : (Blk.market).toNat = 2 := rfl
    have c1 := slot h2 (i := Blk.core) (by decide)
    have c2 := slot h2 (i := Blk.market) (by decide)
    have e2 : (buf + 632).toNat = buf.toNat + 632 := plus (n := 632) (by simp; omega)
    have mk := (beyond (op := (7 : UInt64).toUInt8) (amount := amount) f (p := block + 8 * Blk.market) (by omega)).trans (at' _ (by decide))
    have t1 := (seat_ok (n := 616) m8 i8 (by decide) (by omega)).2.2
    have ck := (t1.word (beyond (op := (7 : UInt64).toUInt8) (amount := amount) f (p := block + 8 * Blk.core) (by omega)) (by omega) (fun x h => by omega)).trans (at' _ (by decide))
    rw [mk] at m8 i8
    rw [ck] at k3
    have w := signs_ok k5 (by omega)
    rw [e2] at w
    obtain ⟨rows, hd, op, am, all⟩ := eighth f rfl m8 i8 k3 w (by omega)
    have use : Uses 776 s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
    rw [deposits_same fun i l => b.same us.ran l] at rows
    have q : (withdrawals (acct s block) positioned tokens amount).accounts = (deposits (acct s block) tokens amount).accounts ++ [(acct s block Blk.market, 0, 0)] := by
      unfold withdrawals; rw [ite_eq_right z]
    exact sends (by omega) handled high (sent_called (o := withdrawals (acct s block) positioned tokens amount) (d := 616) (len := 9) use e (by omega) (q ▸ rows) hd (by rw [q]; rfl) op ⟨rfl, am⟩
      (by rw [q]; exact (by decide : (168 : UInt64).toNat + 56 * 8 ≤ 776)) high)

/-- What an accepted withdrawal of `amount` has checked, whatever Core did. For a nonzero withdrawal, final capital equals the
    supplied `free` less `amount`, and the destination balance increases by `amount` modulo 2^64. -/
structure Withdrawn (P : UInt64 → UInt64) (positioned dest free amount : UInt64) (s t : SvmState) : Prop where
  sent : Sent 776 (withdrawals P positioned dest amount) s t
  least : amount ≤ free
  capital : capitalOf t (P Blk.portfolio) = free - amount
  gain : held t dest - held s dest = amount

theorem withdraw_checked {block v dest amount : UInt64} {s : SvmState} (b : Block s block) (g : Account dest) (room : 776 ≤ s.stackSp.toNat) :
    Runs (if amount = 0 then [] else [Placed (withdrawals (acct s block) (s.readU64 (v + PoolVal.positioned)) dest amount)])
      (fun t => amount = 0 ∧ t = s ∨ amount ≠ 0 ∧ Withdrawn (acct s block) (s.readU64 (v + PoolVal.positioned)) dest (s.readU64 (v + PoolVal.capital)) amount s t)
      (withdraw block v dest amount) s := by
  unfold withdraw
  by_cases z : amount = 0
  · subst z
    rw [ite_eq_left (rfl : (0 : UInt64) = 0), ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)]
    exact .done fun _ _ h => .inl ⟨rfl, (pure_ok.mp h).2⟩
  rw [ite_eq_right z, ite_eq_right (show ¬ (amount == 0) = true from fun h => z (eq_of_beq h))]
  refine next_balance <| next_load64 <| next_load64 ?_
  have order := withdrawn_runs (positioned := s.readU64 (v + PoolVal.positioned)) (amount := amount) b g room
  rw [← List.append_nil [_]]
  have tail {m : SolanaM Unit} {c : Calls} (h : Runs [c] (Sent 776 (withdrawals (acct s block) (s.readU64 (v + PoolVal.positioned)) dest amount) s) m s) :
      Runs ([c] ++ []) (fun t => amount = 0 ∧ t = s ∨ amount ≠ 0 ∧ Withdrawn (acct s block) (s.readU64 (v + PoolVal.positioned)) dest (s.readU64 (v + PoolVal.capital)) amount s t) (do
      m
      SolanaM.require (amount <= s.readU64 (v + PoolVal.capital) && (← capital (← acc block Blk.portfolio)) == s.readU64 (v + PoolVal.capital) - amount) errAccounting
      SolanaM.require ((← balance dest) - s.readU64 (dest + 88 + tokenAmount) == amount) errAccounting) s := by
    refine .part h.1 fun x t e => .done fun _ u k => ?_
    have sent := h.2 x t e
    steps [acc_ok] at k
    obtain ⟨_, _, c1, y, _, _, c2, y', rfl⟩ := k
    obtain ⟨rfl, rfl⟩ := load64_ok.mp c1
    obtain ⟨rfl, rfl⟩ := load64_ok.mp c2
    rw [Bool.and_eq_true] at y
    have q := eq_of_beq y.2
    rw [b.same sent.ran (by decide)] at q
    exact .inr ⟨z, sent, of_decide_eq_true y.1, q, eq_of_beq y'⟩
  by_cases y : (s.readU64 (v + PoolVal.positioned) != 0) = true
  · rw [ite_eq_left y] at order ⊢; exact tail order
  · rw [ite_eq_right y] at order ⊢; exact tail order

/-! ### The values -/

/-- What `readValues` puts on the stack at `v`, as the accounts of the block stand in `s`. `n` bytes are written there: 56, or 72
    with the two words of `readPriced` behind them. -/
structure Values (s t : SvmState) (block v : UInt64) (n : Nat := 56) : Prop where
  wrote : Wrote v.toNat n s t
  capital : t.readU64 (v + PoolVal.capital) = capitalOf s (acct s block Blk.portfolio)
  equity : t.readU64 (v + PoolVal.equity) = capitalOf s (acct s block Blk.portfolio) + s.readU64 (acct s block Blk.portfolio + 88 + Pfl.lockedMm)
  /-- All shares are in the share mint. -/
  total : t.readU64 (v + PoolVal.total) = s.readU64 (acct s block Blk.shareMint + 88 + mintSupply)
  /-- What is free, with the reserve that was read in a state with the same memory outside these words. -/
  available : ∃ r reserve, (∀ a : UInt64, a.toNat < v.toNat ∨ v.toNat + n ≤ a.toNat → r.mem a = s.mem a) ∧ poolReserve block r = .ok reserve r ∧
    t.readU64 (v + PoolVal.available) = availableQuote (capitalOf s (acct s block Blk.portfolio))
      (capitalOf s (acct s block Blk.portfolio) + s.readU64 (acct s block Blk.portfolio + 88 + Pfl.lockedMm)) (s.readU64 (acct s block Blk.portfolio + 88 + Pfl.im)) reserve
  /-- The pending profit was read in a state with the same memory outside these words. -/
  profit : ∃ r, (∀ a : UInt64, a.toNat < v.toNat ∨ v.toNat + n ≤ a.toNat → r.mem a = s.mem a) ∧ pendingProfit block r = .ok (t.readU64 (v + PoolVal.profit)) r
  /-- The sum of the equity fits 64 bits. -/
  equityFits : (capitalOf s (acct s block Blk.portfolio)).toNat + (s.readU64 (acct s block Blk.portfolio + 88 + Pfl.lockedMm)).toNat < 2 ^ 64

theorem fits_of {a b : UInt64} (h : decide (b ≤ 18446744073709551615 - a) = true) : a.toNat + b.toNat < 2 ^ 64 := by
  have q := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
  have c := a.toNat_lt
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change _ ≤ 2 ^ 64 - 1; omega))] at q
  have : b.toNat ≤ 2 ^ 64 - 1 - a.toNat := q
  omega

theorem values_ok {block v : UInt64} {u : Unit} {s t : SvmState} (h : readValues block v s = .ok u t)
    (low : v.toNat + 56 ≤ ACC_MEM_LO.toNat) (port : Account (acct s block Blk.portfolio)) : Values s t block v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 48) : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
  steps [readValues, acc_ok, dataAt, supply, sum64] at h
  obtain ⟨c1, a1, u1, pp, a2, u2, pv, a3, u3, hp, a4, u4, bf, rfl⟩ := h
  obtain rfl := (reads pp).symm
  obtain rfl := (reads pv).symm
  obtain rfl := (reads hp).symm
  obtain rfl := (reads bf).symm
  have w (y : SvmState) (o x : UInt64) (l : o.toNat ≤ 48) : Wrote v.toNat 56 y (y.writeU64 (v + o) x) := by
    have e := at' o l
    exact (wrote64 y (p := v + o) (v := x) (by omega)).wide (by omega) (by omega)
  have keep (y : SvmState) (o p x : UInt64) (l : o.toNat ≤ 48 ∧ p.toNat ≤ 48 ∧ (o.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ o.toNat)) :
      (y.writeU64 (v + p) x).readU64 (v + o) = y.readU64 (v + o) := by
    have e := at' o l.1; have e' := at' p l.2.1
    exact (wrote64 y (p := v + p) (v := x) (by omega)).r64 (by omega) (by omega)
  have zero : v + PoolVal.total = v := UInt64.add_zero v
  have w3 (x0 x1 x2 : UInt64) : Wrote v.toNat 56 s (((s.writeU64 v x0).writeU64 (v + PoolVal.capital) x1).writeU64 (v + PoolVal.equity) x2) :=
    ((zero ▸ w s PoolVal.total _ (by decide)).also (w _ PoolVal.capital _ (by decide))).also (w _ PoolVal.equity _ (by decide))
  have w4 (x0 x1 x2 x3 : UInt64) := (w3 x0 x1 x2).also (w _ PoolVal.profit x3 (by decide))
  have margin {y : SvmState} (h : Wrote v.toNat 56 s y) :
      y.readU64 (AccountView.dataPtr (s.readU64 (block + 8 * Blk.portfolio)) + Pfl.im) =
        s.readU64 (AccountView.dataPtr (s.readU64 (block + 8 * Blk.portfolio)) + Pfl.im) := by
    have high := field_high port (o := Pfl.im) (by decide)
    unfold acct at high
    rw [show AccountView.dataPtr (s.readU64 (block + 8 * Blk.portfolio)) = s.readU64 (block + 8 * Blk.portfolio) + 88 from rfl]
    exact h.r64 (.inr (Nat.le_trans low high.1)) (Nat.le_of_lt high.2)
  refine ⟨(((w4 _ _ _ _).also (w _ PoolVal.available _ (by decide))).also (w _ PoolVal.positioned _ (by decide))).also (w _ PoolVal.buffer _ (by decide)),
    ?_, ?_, ?_, ?_, ?_, fits_of c1⟩
  · iterate 5 rw [keep _ PoolVal.capital _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]; rfl
  · iterate 4 rw [keep _ PoolVal.equity _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]; rfl
  · iterate 6 rw [keep _ PoolVal.total _ _ (by decide)]
    rw [zero, SvmState.readU64_writeU64_same]; rfl
  · iterate 2 rw [keep _ PoolVal.available _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]
    refine ⟨_, _, fun a h => (w4 _ _ _ _).mem a h, pv, ?_⟩
    rw [margin (w4 _ _ _ _)]; rfl
  · iterate 3 rw [keep _ PoolVal.profit _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]
    exact ⟨_, fun a h => (w3 _ _ _).mem a h, pp⟩

/-! ### The look -/

/-- **What the position does from the mark to the look**, as `readPriced` puts it behind the values at `v`: the `rise` that a joiner
    pays for, and the `drop` that a redemption bears. -/
structure Look (s t : SvmState) (block v clock : UInt64) : Prop where
  /-- Without a position, and with a price that has no looks, there is neither. -/
  none : t.readU64 (v + PoolVal.positioned) = 0 ∨ s.readU8 (acct s block Blk.price + 88 + Price.kind) = 2 →
    t.readU64 (v + PoolVal.rise) = 0 ∧ t.readU64 (v + PoolVal.drop) = 0
  /-- **A pool with a position is valued only at a look of this slot, and only at one with a price.** The clock lies above the words
      at `v`. -/
  fresh : t.readU64 (v + PoolVal.positioned) ≠ 0 → s.readU8 (acct s block Blk.price + 88 + Price.kind) ≠ 2 →
    s.readU64 (acct s block Blk.price + 88 + Price.lookPrice) ≠ 0 ∧ (v.toNat + 72 ≤ clock.toNat → clock.toNat + 8 ≤ 2 ^ 64 →
      s.readU64 (acct s block Blk.price + 88 + Price.look) >>> 16 = s.readU64 clock)
  /-- The move is read in a state with the same memory outside the words at `v`. A gain is the rise. A loss is the drop, as far as
      the pending profit does not cover it. -/
  moves : t.readU64 (v + PoolVal.positioned) ≠ 0 → s.readU8 (acct s block Blk.price + 88 + Price.kind) ≠ 2 →
    ∃ r move gains, (∀ a : UInt64, a.toNat < v.toNat ∨ v.toNat + 72 ≤ a.toNat → r.mem a = s.mem a) ∧ lookMove block r = .ok move r ∧
      lookGains block r = .ok gains r ∧ t.readU64 (v + PoolVal.rise) = (if gains = true then move else 0) ∧
      t.readU64 (v + PoolVal.drop) = if gains = true then 0 else less move (t.readU64 (v + PoolVal.profit))

theorem priced_values_ok {block v clock : UInt64} {u : Unit} {s t : SvmState} (h : readPriced block v clock s = .ok u t)
    (low : v.toNat + 72 ≤ ACC_MEM_LO.toNat) (port : Account (acct s block Blk.portfolio)) (price : Account (acct s block Blk.price))
    (blocks : v.toNat + 72 ≤ block.toNat) (high : block.toNat + 96 ≤ ACC_MEM_LO.toNat) :
    Values s t block v 72 ∧ Look s t block v clock ∧ ∃ m, readValues block v s = .ok () m ∧ Wrote (v.toNat + 56) 16 m t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 64) : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
  unfold readPriced at h
  obtain ⟨_, m, rv, h⟩ := bind_ok.mp h
  have V := values_ok rv (by omega) port
  obtain ⟨_, m1, st1, h⟩ := bind_ok.mp h
  obtain ⟨_, m2, st2, h⟩ := bind_ok.mp h
  obtain ⟨b, m3, nl, h⟩ := bind_ok.mp h
  obtain rfl := (reads nl).symm
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  -- the two words behind the values, and nothing else
  have w (y : SvmState) (o x : UInt64) (l : 56 ≤ o.toNat ∧ o.toNat ≤ 64) : Wrote (v.toNat + 56) 16 y (y.writeU64 (v + o) x) := by
    have e := at' o l.2
    exact (wrote64 y (p := v + o) (v := x) (by omega)).wide (by omega) (by omega)
  have w2 : Wrote (v.toNat + 56) 16 m ((m.writeU64 (v + PoolVal.rise) 0).writeU64 (v + PoolVal.drop) 0) :=
    (w m PoolVal.rise 0 (by decide)).also (w _ PoolVal.drop 0 (by decide))
  have r0 : ((m.writeU64 (v + PoolVal.rise) 0).writeU64 (v + PoolVal.drop) 0).readU64 (v + PoolVal.rise) = 0 := by
    have e := at' PoolVal.rise (by decide); have e' := at' PoolVal.drop (by decide)
    have n1 : PoolVal.rise.toNat = 56 := rfl
    have n2 : PoolVal.drop.toNat = 64 := rfl
    rw [(wrote64 _ (p := v + PoolVal.drop) (v := 0) (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  have d0 : ((m.writeU64 (v + PoolVal.rise) 0).writeU64 (v + PoolVal.drop) 0).readU64 (v + PoolVal.drop) = 0 := SvmState.readU64_writeU64_same ..
  generalize (m.writeU64 (v + PoolVal.rise) 0).writeU64 (v + PoolVal.drop) 0 = z at *
  have values {t : SvmState} (x : Wrote (v.toNat + 56) 16 m t) : Values s t block v 72 := by
    have k (o : UInt64) (l : o.toNat ≤ 48) : t.readU64 (v + o) = m.readU64 (v + o) := by
      have e := at' o (by omega)
      exact x.r64 (by omega) (by omega)
    refine ⟨(V.wrote.wide (Nat.le_refl _) (by omega)).also (x.wide (by omega) (by omega)), (k _ (by decide)).trans V.capital,
      (k _ (by decide)).trans V.equity, (k _ (by decide)).trans V.total, ?_, ?_, V.equityFits⟩
    · obtain ⟨r, reserve, same, run, eq⟩ := V.available
      exact ⟨r, reserve, fun a h => same a (by omega), run, (k _ (by decide)).trans eq⟩
    · obtain ⟨r, same, run⟩ := V.profit
      exact ⟨r, fun a h => same a (by omega), by rw [k _ (by decide)]; exact run⟩
  have still {t : SvmState} (x : Wrote (v.toNat + 56) 16 m t) (a : UInt64) (h : a.toNat < v.toNat ∨ v.toNat + 72 ≤ a.toNat) : t.mem a = s.mem a :=
    (x.mem a (by omega)).trans (V.wrote.mem a (by omega))
  have word {t : SvmState} (x : Wrote (v.toNat + 56) 16 m t) {a : UInt64} (h : v.toNat + 72 ≤ a.toNat) (k : a.toNat + 8 ≤ 2 ^ 64) : t.readU64 a = s.readU64 a :=
    read64_same k fun y _ _ => still x y (by omega)
  have role : z.readU64 (block + 8 * Blk.price) = acct s block Blk.price := by
    have e : (block + 8 * Blk.price).toNat = block.toNat + 32 := plus (n := 8 * Blk.price) (by have : (8 * Blk.price).toNat = 32 := rfl; omega)
    exact word w2 (by omega) (by omega)
  have field (o : UInt64) (l : o.toNat ≤ 224) : v.toNat + 72 ≤ (acct s block Blk.price + 88 + o).toNat ∧ (acct s block Blk.price + 88 + o).toNat + 8 ≤ 2 ^ 64 := by
    have q := field_high price (o := o) (by omega)
    omega
  have kind : z.readU8 (acct s block Blk.price + 88 + Price.kind) = s.readU8 (acct s block Blk.price + 88 + Price.kind) :=
    still w2 _ (.inr (field _ (by decide)).1)
  have needs : b = true ↔ z.readU64 (v + PoolVal.positioned) ≠ 0 ∧ s.readU8 (acct s block Blk.price + 88 + Price.kind) ≠ 2 := by
    unfold needsLook at nl
    obtain ⟨_, _, l, nl⟩ := bind_ok.mp nl
    obtain ⟨rfl, q⟩ := load64_ok.mp l
    obtain rfl := q.symm
    by_cases p : z.readU64 (v + PoolVal.positioned) = 0
    · rw [ite_eq_left (by simpa using p)] at nl
      obtain ⟨rfl, -⟩ := pure_ok.mp nl
      simp [p]
    · rw [ite_eq_right (by simpa using p)] at nl
      steps [dataAt, acc_ok] at nl
      obtain ⟨rfl, -⟩ := nl
      rw [role, show AccountView.dataPtr (acct s block Blk.price) = acct s block Blk.price + 88 from rfl, kind]
      simp [p]
  have zero : (v + PoolVal.positioned).toNat = v.toNat + 40 := at' _ (by decide)
  cases b with
  | false =>
    obtain rfl := (pure_ok.mp h).2
    refine ⟨values w2, ⟨fun _ => ⟨r0, d0⟩, fun p k => ?_, fun p k => ?_⟩, m, rv, w2⟩ <;> exact absurd (needs.mpr ⟨p, k⟩) (by decide)
  | true =>
    obtain ⟨p, k⟩ := needs.mp rfl
    simp only [ite_true] at h
    obtain ⟨_, _, cl, h⟩ := bind_ok.mp h
    obtain rfl := (reads cl).symm
    unfold readLook at h
    obtain ⟨move, _, mv, h⟩ := bind_ok.mp h
    obtain rfl := (reads mv).symm
    obtain ⟨gains, _, gn, h⟩ := bind_ok.mp h
    obtain rfl := (reads gn).symm
    steps [checkLook, dataAt, acc_ok] at cl
    rw [role, show AccountView.dataPtr (acct s block Blk.price) = acct s block Blk.price + 88 from rfl, word w2 (field Price.look (by decide)).1 (field _ (by decide)).2,
      word w2 (field Price.lookPrice (by decide)).1 (field _ (by decide)).2] at cl
    have slot : s.readU64 (acct s block Blk.price + 88 + Price.lookPrice) ≠ 0 ∧ (v.toNat + 72 ≤ clock.toNat → clock.toNat + 8 ≤ 2 ^ 64 →
        s.readU64 (acct s block Blk.price + 88 + Price.look) >>> 16 = s.readU64 clock) := by
      have c : z.readU64 clock = s.readU64 (acct s block Blk.price + 88 + Price.look) >>> 16 ∧
          s.readU64 (acct s block Blk.price + 88 + Price.lookPrice) ≠ 0 := by
        have q := (Bool.and_eq_true _ _ ▸ cl.1 : _ ∧ _)
        exact ⟨(eq_of_beq q.1).symm, by simpa using q.2⟩
      exact ⟨c.2, fun a b => c.1.symm.trans (word w2 a b)⟩
    have fin : Wrote (v.toNat + 56) 16 z t ∧ t.readU64 (v + PoolVal.rise) = (if gains = true then move else 0) ∧
        t.readU64 (v + PoolVal.drop) = if gains = true then 0 else less move (z.readU64 (v + PoolVal.profit)) := by
      have n1 : (v + PoolVal.rise).toNat = v.toNat + 56 := at' _ (by decide)
      have n2 : (v + PoolVal.drop).toNat = v.toNat + 64 := at' _ (by decide)
      cases gains with
      | true =>
        simp only [ite_true] at h
        obtain rfl := store64_ok.mp h
        exact ⟨w _ _ _ (by decide), SvmState.readU64_writeU64_same .., by
          rw [(wrote64 z (p := v + PoolVal.rise) (v := move) (by omega)).r64 (by omega) (by omega), d0]; simp⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨_, _, l, h⟩ := bind_ok.mp h
        obtain ⟨rfl, q⟩ := load64_ok.mp l
        obtain rfl := q.symm
        obtain rfl := store64_ok.mp h
        exact ⟨w _ _ _ (by decide), by
          rw [(wrote64 z (p := v + PoolVal.drop) (by omega)).r64 (by omega) (by omega), r0]; simp, SvmState.readU64_writeU64_same ..⟩
    obtain ⟨wt, rise, drop⟩ := fin
    have keep (o : UInt64) (l : o.toNat ≤ 48) : t.readU64 (v + o) = z.readU64 (v + o) := by
      have e := at' o (by omega)
      exact wt.r64 (by omega) (by omega)
    refine ⟨values (w2.also wt), ⟨fun n => ?_, fun _ _ => slot, fun _ _ => ⟨z, move, gains, still w2, mv, gn, rise, ?_⟩⟩, m, rv, w2.also wt⟩
    · rw [keep _ (by decide)] at n
      exact absurd n (fun q => q.elim p k)
    · rw [drop, keep _ (by decide)]

end PerpUpG0004.LpPoolBlock
