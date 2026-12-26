/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The parts of `Wrapper.settleLocked`: what its checks establish, the claim of a resolved position, the values that it
  computes with, the record of the epoch, and the withdrawal into the release escrow. Nothing is assumed about what Core or
  the System program write.
-/
import PerpUpG0004.LpCreated

set_option autoImplicit false

namespace PerpUpG0004.LpCohortCalls

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated
open PerpUpG0004.LpCollected (role held)

instance (a : UInt64) : Silent (blockWritable a) := by silent [blockWritable]
instance (a b c : UInt64) (d : UInt64) : Silent (addressDiff a b c d) := by silent [addressDiff]
instance (a b : UInt64) : Silent (marketBindings a b) := by silent [marketBindings]
instance (a : UInt64) : Silent (requireCore a) := by silent [requireCore]
instance (a b c : UInt64) : Silent (paymentBindings a b c) := by silent [paymentBindings]
instance (a b c : UInt64) : Silent (blockBindings a b c) := by silent [blockBindings]
instance (a : UInt64) : Silent (requireSystem a) := by silent [requireSystem, systemKey]
instance (a b : UInt64) : Silent (checkSettleAccounts a b) := by silent [checkSettleAccounts]
instance (a : UInt64) : Silent (absent a) := by silent [absent, systemKey]
instance (a b c : UInt64) : Silent (checkEpochEnd a b c) := by silent [checkEpochEnd]
instance (a : UInt64) : Silent (supply a) := by silent [supply]
instance (a b : UInt64) : Silent (sum64 a b) := by silent [sum64]
instance (a b c d : UInt64) : Silent (seePlace a b c d) := by silent [seePlace]
instance (a : UInt64) : Silent (poolPlace a) := by silent [poolPlace]
instance (a b : UInt64) : Silent (legAt a b) := by silent [legAt]
instance (a : UInt64) : Silent (pendingProfit a) := by silent [pendingProfit]
instance (a : UInt64) : Silent (holdsPosition a) := by silent [holdsPosition]
instance (a b : UInt64) : Silent (poolBuffer a b) := by silent [poolBuffer]
instance (a b : UInt64) : Silent (readValues a b) := by silent [readValues]
instance (a : UInt64) : Silent (cohortPayment a) := by silent [cohortPayment]
instance (a b : UInt64) : Silent (requireFunded a b) := by silent [requireFunded]
instance (a b : UInt64) : Silent (marketSwept a b) := by silent [marketSwept]
instance (a b : UInt64) : Silent (limitIsArmed a b) := by silent [limitIsArmed]
instance (a b c : UInt64) : Silent (evidenceUsable a b c) := by silent [evidenceUsable]
instance (a b c : UInt64) (d : Bool) : Silent (checkValuation a b c d) := by silent [checkValuation]

instance (a : UInt64) : Reads (requireSystem a) := by only_reads [requireSystem, systemKey, keyIs]
instance (a : UInt64) : Reads (absent a) := by only_reads [absent, systemKey, keyIs]
instance (a : UInt64) : Reads (supply a) := by only_reads [supply]
instance (a b : UInt64) : Reads (sum64 a b) := by only_reads [sum64]
instance (a : UInt64) : Reads (pendingProfit a) := by only_reads [pendingProfit]
instance (a b : UInt64) : Reads (poolBuffer a b) := by only_reads [poolBuffer]
instance (a : UInt64) : Reads (cohortPayment a) := by only_reads [cohortPayment]
instance (a b : UInt64) : Reads (requireFunded a b) := by only_reads [requireFunded, AccountView.lamports]
instance (a b : UInt64) : Reads (marketSwept a b) := by only_reads [marketSwept]

/-! ### The checks -/

abbrev coreProgram : Pubkey := ⟨CORE_PROGRAM_0, CORE_PROGRAM_1, CORE_PROGRAM_2, CORE_PROGRAM_3⟩

/-- What `checkSettleAccounts` has established; `a i` is the account at position `i` of the instruction. The signer is
    anyone: no field of the pool is compared with account 0. -/
structure Settler (s : SvmState) (program : UInt64) (a : UInt64 → UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  pool : IsPool s (a 1) program
  shareMint : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  market : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  portfolio : readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.portfolio)
  quote : readPubkey s (a 10 + 8) = quoteMint
  token : readPubkey s (a 11 + 8) = tokenProgram
  core : readPubkey s (a 12 + 8) = coreProgram
  /-- Account 14 has the release-escrow key recorded by the pool. -/
  escrow : readPubkey s (a 14 + 8) = readPubkey s (a 1 + 88 + Pool.releaseEscrow)
  system : readPubkey s (a 16 + 8) = ⟨0, 0, 0, 0⟩

theorem shift (arr j : UInt64) : arr + 8 + 8 * j = arr + 8 * (j + 1) := by
  rw [UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm (8 * j)]; rfl

/-- The pool block of the instruction begins at its account 1. -/
theorem acct_role (s : SvmState) (arr j : UInt64) : acct s (arr + 8) j = s.readU64 (arr + 8 * (j + 1)) := by unfold acct; rw [shift]

theorem block_of {s : SvmState} {arr : UInt64} {n : Nat} (i : Input s arr n) (big : 13 < n) : Block s (arr + 8) := by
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
  obtain ⟨share, mk, pf, -, _, ⟨_, v, d, -, -, -, -, quote, token, core, same⟩, -, fin⟩ := h
  have us := address_uses d room
  have name (i : UInt64) (m : i ∈ used) : readPubkey v (v.readU64 (block + 8 * i) + 8) = readPubkey s (acct s block i + 8) := by
    rw [b.same us.ran (used_small i m)]
    exact us.name (near (b.acc i m) top).1 (by decide)
  exact ⟨by rw [fin, same]; exact us, share, (name _ (by decide)).symm.trans (of_decide_eq_true quote), (name _ (by decide)).symm.trans (of_decide_eq_true token), mk, pf,
    (name _ (by decide)).symm.trans (of_decide_eq_true core)⟩

theorem settler_ok {arr program p : UInt64} {s t : SvmState} (h : checkSettleAccounts arr program s = .ok p t) (i : Input s arr 17)
    (room : 4096 ≤ s.stackSp.toNat) : p = role s arr 1 + 88 ∧ Uses 368 s t ∧ Settler s program (role s arr) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 17) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
  steps [checkSettleAccounts, acc_ok, signed_ok, keyAt] at h
  obtain ⟨signed, _, _, w1, _, _, bw, _, _, w2, _, _, w3, _, _, pl, _, _, bb, _, _, key, _, _, sys, rfl, rfl⟩ := h
  obtain rfl := writes_ok w1
  obtain rfl := block_writable bw
  obtain rfl := writes_ok w2
  obtain rfl := writes_ok w3
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  obtain ⟨u2, share, quote, token, market, portfolio, core⟩ := bindings_ok bb ((block_of i (by decide)).keep u1.ran) (by have := u1.room; omega)
  have u := u1.trans u2
  obtain ⟨escrow, ek⟩ := key_ok.mp key
  subst ek
  have system := sys
  simp only [requireSystem, systemKey, bind_ok, is_ok, require_ok] at system
  obtain ⟨_, _, ⟨rfl, -⟩, zero, -⟩ := system
  obtain rfl := reads sys
  have at1 (j : UInt64) (l : j.toNat < 17) := i.same u1.ran j l
  have at2 (j : UInt64) (l : j.toNat < 17) := i.same u.ran j l
  have nm (j : UInt64) (l : j.toNat < 17) := u1.name (in' j l).1 (o := 8) (by decide)
  have pn := (in' 1 (by decide)).2
  simp only [acct_role] at share quote token market portfolio core
  refine ⟨rfl, u, signed, isPool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := share
    rw [show Blk.shareMint + 1 = (2 : UInt64) by decide, at1 2 (by decide), nm 2 (by decide), u1.name pn (by decide)] at e; exact e
  · have e := market
    rw [show Blk.market + 1 = (3 : UInt64) by decide, at1 3 (by decide), nm 3 (by decide), u1.name pn (by decide)] at e; exact e
  · have e := portfolio
    rw [show Blk.portfolio + 1 = (4 : UInt64) by decide, at1 4 (by decide), nm 4 (by decide), u1.name pn (by decide)] at e; exact e
  · have e := quote
    rw [show Blk.quote + 1 = (10 : UInt64) by decide, at1 10 (by decide), nm 10 (by decide)] at e; exact e
  · have e := token
    rw [show Blk.token + 1 = (11 : UInt64) by decide, at1 11 (by decide), nm 11 (by decide)] at e; exact e
  · have e := core
    rw [show Blk.core + 1 = (12 : UInt64) by decide, at1 12 (by decide), nm 12 (by decide)] at e; exact e
  · have e := escrow
    rw [at2 14 (by decide), u.name (in' 14 (by decide)).1 (by decide), u.name pn (by decide)] at e; exact e
  · have e := of_decide_eq_true zero
    rw [at2 16 (by decide)] at e
    exact (u.name (in' 16 (by decide)).1 (by decide)).symm.trans e

/-- **The epoch is not settled yet.** The check touches the stack alone, and what it lets pass is an epoch whose record
    address holds no data and belongs to the System program. -/
theorem epoch_free {arr p program : UInt64} {bump : UInt8} {t t' : SvmState} {n : Nat} (h : checkEpochEnd arr p program t = .ok bump t')
    (i : Input t arr n) (big : 15 < n) (room : 232 ≤ t.stackSp.toNat) :
    Uses 232 t t' ∧ t.readU64 (t.readU64 (arr + 8 * 15) + 80) = 0 ∧ readPubkey t (t.readU64 (arr + 8 * 15) + 40) = ⟨0, 0, 0, 0⟩ := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have a : Account (t.readU64 (arr + 8 * 15)) := i.acc 15 (by simpa using big)
  steps [checkEpochEnd, acc_ok, keyAt, epochEndSeeds, canonicalBump, absent, systemKey, is_ok] at h
  obtain ⟨b, v0, al, x1, v1, ⟨x2, v2, g1, g2⟩, x3, v3, ⟨x4, v4, find, -, -, -, hu⟩, free, -, rfl⟩ := h
  subst hu
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have pw : b.toNat + 232 < 2 ^ 64 := by omega
  have w1 : Wrote b.toNat 232 v0 (v0.writeU64 (b + 208) (v0.readU64 (p + Pool.lockEpoch))) := in64 (by decide) pw
  have wr : Wrote b.toNat 232 v0 t' := ((w1.also (start_wrote g1 (by decide) pw)).also (part_in g2 (by decide) pw)).also (find_wrote find (by decide) pw)
  have use : Uses 232 t t' := by
    have c := us.wrote wr (by omega)
    rwa [n] at c
  rw [show v0.readU64 (arr + 8 * 15) = t.readU64 (arr + 8 * 15) from i.same us.ran 15 (by simpa using big), Bool.and_eq_true] at free
  have top : t.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  generalize t.readU64 (arr + 8 * 15) = x at a free ⊢
  have a1 := a.1; have a2 := a.2
  have e80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  exact ⟨use, (use.r64 (by omega) (by omega)).symm.trans (eq_of_beq free.1), (use.name (near a top).1 (by decide)).symm.trans (of_decide_eq_true free.2)⟩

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
  have word {l : List Seat} {v : SvmState} (f : Filled s0 v buf 88 256 l) (i : UInt64) (k : i.toNat < 13) : v.readU64 (block + 8 * i) = acct s block i := by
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
    have at' (i : UInt64) (l : i.toNat < 13) := b.same us.ran l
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

/-- What `readValues` puts on the stack at `v`, as the accounts of the block stand in `s`. -/
structure Values (s t : SvmState) (block v : UInt64) : Prop where
  wrote : Wrote v.toNat 72 s t
  capital : t.readU64 (v + PoolVal.capital) = capitalOf s (acct s block Blk.portfolio)
  equity : t.readU64 (v + PoolVal.equity) = capitalOf s (acct s block Blk.portfolio) + s.readU64 (acct s block Blk.portfolio + 88 + Pfl.lockedMm)
  locked : t.readU64 (v + PoolVal.locked) = s.readU64 (acct s block Blk.pool + 88 + Pool.lockedShares)
  total : t.readU64 (v + PoolVal.total) = s.readU64 (acct s block Blk.shareMint + 88 + mintSupply) + s.readU64 (acct s block Blk.pool + 88 + Pool.lockedShares)
  available : t.readU64 (v + PoolVal.available) = availableQuote (capitalOf s (acct s block Blk.portfolio))
    (capitalOf s (acct s block Blk.portfolio) + s.readU64 (acct s block Blk.portfolio + 88 + Pfl.lockedMm)) (s.readU64 (acct s block Blk.portfolio + 88 + Pfl.im))
  /-- The pending profit was read in a state with the same memory outside these words. -/
  profit : ∃ r, (∀ a : UInt64, a.toNat < v.toNat ∨ v.toNat + 72 ≤ a.toNat → r.mem a = s.mem a) ∧ pendingProfit block r = .ok (t.readU64 (v + PoolVal.profit)) r
  /-- The two sums fit 64 bits. -/
  equityFits : (capitalOf s (acct s block Blk.portfolio)).toNat + (s.readU64 (acct s block Blk.portfolio + 88 + Pfl.lockedMm)).toNat < 2 ^ 64
  totalFits : (s.readU64 (acct s block Blk.shareMint + 88 + mintSupply)).toNat + (s.readU64 (acct s block Blk.pool + 88 + Pool.lockedShares)).toNat < 2 ^ 64

theorem fits_of {a b : UInt64} (h : decide (b ≤ 18446744073709551615 - a) = true) : a.toNat + b.toNat < 2 ^ 64 := by
  have q := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
  have c := a.toNat_lt
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change _ ≤ 2 ^ 64 - 1; omega))] at q
  have : b.toNat ≤ 2 ^ 64 - 1 - a.toNat := q
  omega

theorem values_ok {block v : UInt64} {u : Unit} {s t : SvmState} (h : readValues block v s = .ok u t)
    (low : v.toNat + 72 ≤ ACC_MEM_LO.toNat) (port : Account (acct s block Blk.portfolio)) : Values s t block v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 64) : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
  steps [readValues, acc_ok, dataAt, supply, sum64] at h
  obtain ⟨c1, c2, a1, u1, pp, a2, u2, hp, a3, u3, bf, rfl⟩ := h
  obtain rfl := (reads pp).symm
  obtain rfl := (reads hp).symm
  obtain rfl := (reads bf).symm
  have w (y : SvmState) (o x : UInt64) (l : o.toNat ≤ 64) : Wrote v.toNat 72 y (y.writeU64 (v + o) x) := by
    have e := at' o l
    exact (wrote64 y (p := v + o) (v := x) (by omega)).wide (by omega) (by omega)
  have w0 (y : SvmState) (x : UInt64) : Wrote v.toNat 72 y (y.writeU64 v x) := (wrote64 y (p := v) (v := x) (by omega)).wide (Nat.le_refl _) (by omega)
  have keep (y : SvmState) (o p x : UInt64) (l : o.toNat ≤ 64 ∧ p.toNat ≤ 64 ∧ (o.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ o.toNat)) :
      (y.writeU64 (v + p) x).readU64 (v + o) = y.readU64 (v + o) := by
    have e := at' o l.1; have e' := at' p l.2.1
    exact (wrote64 y (p := v + p) (v := x) (by omega)).r64 (by omega) (by omega)
  have w5 (x0 x1 x2 x3 x4 : UInt64) : Wrote v.toNat 72 s ((((s.writeU64 v x0).writeU64 (v + PoolVal.locked) x1).writeU64 (v + PoolVal.total) x2).writeU64 (v + PoolVal.capital) x3
      |>.writeU64 (v + PoolVal.equity) x4) := ((((w0 s _).also (w _ PoolVal.locked _ (by decide))).also (w _ PoolVal.total _ (by decide))).also (w _ PoolVal.capital _ (by decide))).also (w _ PoolVal.equity _ (by decide))
  refine ⟨(((w5 _ _ _ _ _).also (w _ PoolVal.profit _ (by decide))).also (w _ PoolVal.available _ (by decide)) |>.also (w _ PoolVal.positioned _ (by decide))).also (w _ PoolVal.buffer _ (by decide)),
    ?_, ?_, ?_, ?_, ?_, ?_, fits_of c1, fits_of c2⟩
  · iterate 5 rw [keep _ PoolVal.capital _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]; rfl
  · iterate 4 rw [keep _ PoolVal.equity _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]; rfl
  · iterate 7 rw [keep _ PoolVal.locked _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]; rfl
  · iterate 6 rw [keep _ PoolVal.total _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]; rfl
  · iterate 2 rw [keep _ PoolVal.available _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]
    have high := field_high port (o := Pfl.im) (by decide)
    exact congrArg (availableQuote _ _) (((w5 _ _ _ _ _).also (w _ PoolVal.profit _ (by decide))).r64 (.inr (Nat.le_trans low high.1)) (Nat.le_of_lt high.2))
  · iterate 3 rw [keep _ PoolVal.profit _ _ (by decide)]
    rw [SvmState.readU64_writeU64_same]
    refine ⟨_, fun a h => ?_, pp⟩
    exact (w5 _ _ _ _ _).mem a h

/-- **The cohort's payment.** It is the locked shares' part of the equity; their part of the pending profit rounds to zero,
    and the payment is at most what is free. -/
theorem cohort_ok {v pay : UInt64} {s t : SvmState} (h : cohortPayment v s = .ok pay t) :
    t = s ∧ pay = shareOf (s.readU64 (v + PoolVal.locked)) (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.total)) ∧
      shareOf (s.readU64 (v + PoolVal.locked)) (s.readU64 (v + PoolVal.profit)) (s.readU64 (v + PoolVal.total)) = 0 ∧ pay ≤ s.readU64 (v + PoolVal.available) := by
  refine ⟨reads h, ?_⟩
  steps [cohortPayment] at h
  obtain ⟨zero, least, rfl, -⟩ := h
  exact ⟨rfl, by simpa using zero, of_decide_eq_true least⟩

/-! ### The record of the epoch -/

/-- The record of a settled epoch in the account at `e`: the epoch, how many shares were locked in it, and what was set
    aside for them. -/
structure EndWritten (t : SvmState) (e epoch shares payment : UInt64) : Prop where
  magic : t.readU64 (e + 88) = epochEndMagic
  epoch_ : t.readU64 (e + 88 + End.epoch) = epoch
  shares_ : t.readU64 (e + 88 + End.shares) = shares
  payment_ : t.readU64 (e + 88 + End.payment) = payment

theorem EndWritten.same {s t : SvmState} {e x y z : UInt64} (h : EndWritten s e x y z) (k : CallFrame.Same e s t) (a : Account e) : EndWritten t e x y z := by
  have m := k.word a (o := 0) (by decide)
  rw [UInt64.add_zero] at m
  exact ⟨m.trans h.magic, (k.word a (by decide)).trans h.epoch_, (k.word a (by decide)).trans h.shares_, (k.word a (by decide)).trans h.payment_⟩

/-- The writes into the record after its account was created. -/
def endTail (p e epoch pay : UInt64) : SolanaM Unit := do
  storeU64 e 0 epochEndMagic
  storeU64 e End.epoch epoch
  storeU64 e End.shares (← loadU64 p Pool.lockedShares)
  storeU64 e End.payment pay

instance (p e q r : UInt64) : Silent (endTail p e q r) := by silent [endTail]

theorem end_written {pool e epoch pay : UInt64} {u : Unit} {t v : SvmState} (h : endTail (pool + 88) (e + 88) epoch pay t = .ok u v)
    (a : Account e) (pa : Account pool) (apart : e.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ e.toNat) :
    EndWritten v e epoch (t.readU64 (pool + 88 + Pool.lockedShares)) pay ∧ Wrote (e.toNat + 88) 32 t v := by
  have ex : extent = 10328 := rfl
  have a2 := a.2; have p2 := pa.2
  have r88 : (e + 88).toNat = e.toNat + 88 := plus (by simp; omega)
  have eL := field_at pa (o := Pool.lockedShares) (by decide)
  have n504 : (Pool.lockedShares).toNat = 504 := rfl
  have rb (o : UInt64) (l : o.toNat ≤ 24) : (e + 88 + o).toNat = e.toNat + 88 + o.toNat := field_at a (by omega)
  rw [← r88]
  rw [← r88] at rb
  generalize ed : e + 88 = d at h r88 rb ⊢
  generalize pool + 88 = p at h eL ⊢
  have w (y : SvmState) (o x : UInt64) (l : o.toNat ≤ 24) : Wrote d.toNat 32 y (y.writeU64 (d + o) x) ∧ (y.writeU64 (d + o) x).readU64 (d + o) = x ∧
      ∀ q : UInt64, q.toNat ≤ 24 → q.toNat + 8 ≤ o.toNat → (y.writeU64 (d + o) x).readU64 (d + q) = y.readU64 (d + q) := by
    have q := rb o l
    have k := wrote64 y (p := d + o) (v := x) (by omega)
    exact ⟨k.wide (by omega) (by omega), SvmState.readU64_writeU64_same .., fun j jl lt => by have := rb j jl; exact k.r64 (by omega) (by omega)⟩
  unfold endTail at h
  obtain ⟨_, s1, k, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp k
  obtain ⟨_, s2, k, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp k
  obtain ⟨x, u1, k, h⟩ := bind_ok.mp h
  obtain ⟨rfl, r⟩ := load64_ok.mp k
  obtain ⟨_, s3, k, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp k
  obtain rfl := store64_ok.mp h
  subst r
  obtain ⟨w1, m1, -⟩ := w t 0 epochEndMagic (by decide)
  generalize t.writeU64 (d + 0) epochEndMagic = s1 at w1 m1 ⊢
  obtain ⟨w2, m2, k2⟩ := w s1 End.epoch epoch (by decide)
  generalize s1.writeU64 (d + End.epoch) epoch = s2 at w2 m2 k2 ⊢
  rw [(w1.also w2).r64 (by omega) (by omega)]
  obtain ⟨w3, m3, k3⟩ := w s2 End.shares (t.readU64 (p + Pool.lockedShares)) (by decide)
  generalize s2.writeU64 (d + End.shares) (t.readU64 (p + Pool.lockedShares)) = s3 at w3 m3 k3 ⊢
  obtain ⟨w4, m4, k4⟩ := w s3 End.payment pay (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ((w1.also w2).also w3).also w4⟩
  · have z := (k4 0 (by decide) (by decide)).trans <| (k3 0 (by decide) (by decide)).trans <| (k2 0 (by decide) (by decide)).trans m1
    rw [UInt64.add_zero] at z
    rw [ed]; exact z
  · rw [ed, k4 _ (by decide) (by decide), k3 _ (by decide) (by decide)]; exact m2
  · rw [ed, k4 _ (by decide) (by decide)]; exact m3
  · rw [ed]; exact m4

end PerpUpG0004.LpCohortCalls
