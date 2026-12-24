/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `CollectLocked`: what a holder of a locked lot is paid, what the pool's unpaid counter loses, and that the lot is closed
  afterwards. Every theorem is about the function that the program calls.
-/
import PerpUpG0003.LpLots
import PerpUpG0003.LpDeposit

namespace PerpUpG0003.LpDrawn

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpLots PerpUpG0003.LpReturn PerpUpG0003.LpRunning PerpUpG0003.Wrapper

/-- Closing a lot clears the first word of its data, the mark that makes it a lot. -/
theorem mark_cleared {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeLot a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : a = dest ∨ a.toNat + extent ≤ dest.toNat ∨ dest.toNat + extent ≤ a.toNat) : t.readU64 (a + 88) = 0 := by
  have l1 := w1.2; have l2 := w2.2
  have x : extent = 10328 := rfl
  steps [closeLot, giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, s1, c1, _, s2, c2, _, s3, c3, _, s4, c4, -, rfl⟩ := h
  have at' (o : UInt64) (l : o.toNat ≤ 512) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o40 : (AccountView.ownerPtr a).toNat = a.toNat + 40 := at' 40 (by decide)
  have o80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := at' 80 (by decide)
  have o72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := at' 72 (by decide)
  have e72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := plus (n := 72) (by simp; omega)
  -- `b` is the data of the account
  have data : AccountView.dataPtr a = a + 88 := rfl
  rw [data] at c1 c2 c3 c4
  have hb : (a + 88).toNat = a.toNat + 88 := at' 88 (by decide)
  generalize a + 88 = b at c1 c2 c3 c4 hb ⊢
  have at2 (o : UInt64) (l : o.toNat ≤ 512) : (b + o).toNat = a.toNat + 88 + o.toNat := by
    rw [plus (by omega), hb]
  have d32 : (b + 32).toNat = a.toNat + 88 + 32 := at2 32 (by decide)
  have d64 : (b + 64).toNat = a.toNat + 88 + 64 := at2 64 (by decide)
  have d96 : (b + 96).toNat = a.toNat + 88 + 96 := at2 96 (by decide)
  have first : s1.readU64 b = 0 := by
    have d8 : (b + 8).toNat = a.toNat + 88 + 8 := at2 8 (by decide)
    have d16 : (b + 16).toNat = a.toNat + 88 + 16 := at2 16 (by decide)
    have d24 : (b + 24).toNat = a.toNat + 88 + 24 := at2 24 (by decide)
    steps [clearKey] at c1
    subst c1
    rw [(wrote64 _ (p := b + 24) (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (p := b + 16) (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (p := b + 8) (by omega)).r64 (by omega) (by omega)]
    exact SvmState.readU64_writeU64_same ..
  have far : dest.toNat + 80 ≤ a.toNat + 88 ∨ a.toNat + 96 ≤ dest.toNat + 72 := by
    rcases d with rfl | d | d <;> omega
  have z2 : s2.readU64 b = 0 := ((clear_ok c2 (by omega)).r64 (p := b) (by omega) (by omega)).trans first
  have z3 : s3.readU64 b = 0 := ((clear_ok c3 (by omega)).r64 (p := b) (by omega) (by omega)).trans z2
  have w4 := wrote64 s3 (p := b + 96) (v := 0) (by omega)
  have z4 := (w4.r64 (p := b) (by omega) (by omega)).trans z3
  generalize s3.writeU64 (b + 96) 0 = m4 at w4 z4 c4
  have w5 := wrote64 m4 (p := a + ABI.accDataLenOffset) (v := 0) (by omega)
  have z5 := (w5.r64 (p := b) (by omega) (by omega)).trans z4
  generalize m4.writeU64 (a + ABI.accDataLenOffset) 0 = m5 at w5 z5 c4
  have z6 : s4.readU64 b = 0 := ((clear_ok c4 (by omega)).r64 (p := b) (by omega) (by omega)).trans z5
  have w7 := wrote64 s4 (p := a + ABI.accLamportsOffset) (v := 0) (by omega)
  have z7 := (w7.r64 (p := b) (by omega) (by omega)).trans z6
  generalize s4.writeU64 (a + ABI.accLamportsOffset) 0 = m7 at w7 z7 ⊢
  exact ((wrote64 m7 (p := dest + ABI.accLamportsOffset) (by omega)).r64 (p := b) (by omega) (by omega)).trans z7

theorem due_checked {d e v : UInt64} {s t : SvmState} (h : Wrapper.lotDue d e s = .ok v t) :
    lotInside (s.readU64 (d + Lot.start)) (s.readU64 (d + Lot.lock)) (s.readU64 (e + End.shares)) = true ∧
      v = lotPayment (s.readU64 (d + Lot.start)) (s.readU64 (d + Lot.lock)) (s.readU64 (e + End.shares)) (s.readU64 (e + End.payment)) ∧ t = s := by
  steps [Wrapper.lotDue] at h; exact h

/-- What a successful `collectLocked` did: `a i` is the account at position `i`, `s` the state before, `t` after, `due` the
    amount that the program ordered. -/
structure Collected (s t : SvmState) (program : UInt64) (a : UInt64 → UInt64) (due : UInt64) : Prop where
  /-- Signer, pool, lot, epoch record, escrow and destination are the right ones, the pool had at least `due` unpaid, and
      the account of the lot has no data afterwards. -/
  drawn : Drawn s t program a due
  /-- The lot holds shares and lies inside its epoch: `0 < lock` and `start + lock <= T`. -/
  inside : 0 < (s.readU64 (a 2 + 88 + Lot.lock)).toNat ∧
    (s.readU64 (a 2 + 88 + Lot.start)).toNat + (s.readU64 (a 2 + 88 + Lot.lock)).toNat ≤ (s.readU64 (a 3 + 88 + End.shares)).toNat
  /-- **The amount, in whole numbers:** `floor(Q (start + lock) / T) - floor(Q start / T)`, with `Q` the payment and `T` the
      locked shares that the record of the epoch holds. -/
  exact_ : due.toNat =
    (s.readU64 (a 3 + 88 + End.payment)).toNat * ((s.readU64 (a 2 + 88 + Lot.start)).toNat + (s.readU64 (a 2 + 88 + Lot.lock)).toNat) /
        (s.readU64 (a 3 + 88 + End.shares)).toNat -
      (s.readU64 (a 3 + 88 + End.payment)).toNat * (s.readU64 (a 2 + 88 + Lot.start)).toNat / (s.readU64 (a 3 + 88 + End.shares)).toNat
  /-- The pool's unpaid counter falls by exactly that amount. -/
  counted : (t.readU64 (a 1 + 88 + Pool.settledUnpaid)).toNat + due.toNat = (s.readU64 (a 1 + 88 + Pool.settledUnpaid)).toNat
  /-- The pool's count of locked shares and its lock epoch stay. -/
  stayed : t.readU64 (a 1 + 88 + Pool.lockedShares) = s.readU64 (a 1 + 88 + Pool.lockedShares) ∧
    t.readU64 (a 1 + 88 + Pool.lockEpoch) = s.readU64 (a 1 + 88 + Pool.lockEpoch)
  /-- The mark of the lot is gone too. -/
  cleared : t.readU64 (a 2 + 88) = 0
  /-- **The record is this pool's record of that epoch:** account 3 stands at the canonical program address of the seeds
      mark of an epoch record, key of the pool (account 1) and the epoch number it holds. -/
  address : AtEpochAddress s (a 3) (a 1) program

/-- **CollectLocked, completely.** At most one order: the transfer of `due` out of the release escrow towards the holder.
    Under `Shields` for the pool, and with a program id that is not the Token program's, the unpaid counter has fallen by
    `due` at the end and the lot is closed. -/
theorem collect_drawn {arr program : UInt64} {s : SvmState} (i : Input s arr 8) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1))) (ids : DistinctIds (readPubkey s program)) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let due := lotPayment (s.readU64 (a 2 + 88 + Lot.start)) (s.readU64 (a 2 + 88 + Lot.lock)) (s.readU64 (a 3 + 88 + End.shares)) (s.readU64 (a 3 + 88 + End.payment))
    Runs (payment ⟨a 7, a 4, a 6, a 5, a 1, due⟩) (fun t => Collected s t program a due) (collectLocked arr program) s := by
  intro a due
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have e4 : extent = 10328 := rfl
  have in' (k : UInt64) (h : k.toNat < 8) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n0 := near (in' 0 (by decide)) top; have n1 := near (in' 1 (by decide)) top; have n2 := near (in' 2 (by decide)) top; have n3 := near (in' 3 (by decide)) top
  have n4 := near (in' 4 (by decide)) top; have n5 := near (in' 5 (by decide)) top; have n6 := near (in' 6 (by decide)) top; have n7 := near (in' 7 (by decide)) top
  unfold collectLocked
  refine next_acc <| next_acc <| next_acc <| next_acc <| next_acc <| next_acc <| next_signed fun c1 => next_writes <| next_writes <| next_writes <| next_writes <|
    next_writes <| .next fun _ t1 pl => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have h_1 : t1.cpiHandler = s.cpiHandler := handler_ok pl
  refine next_key fun e4' => next_quote fun e6 => next_acc ?_
  rw [i.same u1.ran 7 (by decide)]
  refine next_token fun e7 => .next fun _ t2 lt => ?_
  obtain ⟨rfl, u2, isLot⟩ := lot_ok lt (by have := u1.room; omega)
  have h_2 : t2.cpiHandler = s.cpiHandler := (handler_ok lt).trans h_1
  have u12 := u1.trans u2
  refine next_load8 <| next_require fun _ => .next fun ok t3 us => ?_
  obtain ⟨rfl, held⟩ := usable_ok us
  refine next_require fun yes => next_acc <| next_load64 ?_
  rw [i.same u12.ran 3 (by decide), u12.word n2.2 (by decide)]
  refine .next fun _ t4 en => ?_
  obtain ⟨rfl, u3, isEnd⟩ := end_ok en (by have := u12.room; omega)
  have h_4 : t4.cpiHandler = s.cpiHandler := (handler_ok en).trans ((handler_ok us).trans h_2)
  have u := u12.trans u3
  have stands : AtEpochAddress s (a 3) (a 1) program := by
    have same (x : UInt64) (n : Near s x) : Near t3 x := ⟨Nat.le_trans u12.low n.1, n.2⟩
    exact (end_address en (by have := u12.room; omega) (same _ n3.1) (same _ n1.1) (same _ own)).same u12 n3.1 n1.1 own
  refine .next fun due' t4' dk => ?_
  obtain ⟨insideB, hdue, ht⟩ := due_checked dk
  obtain rfl := ht.symm
  rw [u.word n2.2 (by decide), u.word n2.2 (by decide), u.word n3.2 (by decide)] at insideB
  rw [u.word n2.2 (by decide), u.word n2.2 (by decide), u.word n3.2 (by decide), u.word n3.2 (by decide)] at hdue
  have dd : due' = due := hdue
  subst dd
  clear hdue
  refine .next fun _ t5 l5 => next_balance <| .next fun args s0 al => .next fun _ s1 st1 => .next fun _ t6 st2 => ?_
  have h_5 : t5.cpiHandler = s.cpiHandler := (handler_ok l5).trans h_4
  obtain ⟨least, l5⟩ := lower_ok l5
  have least' : due ≤ s.readU64 (a 1 + 88 + Pool.settledUnpaid) := by
    rw [u.word n1.2 (by decide)] at least
    exact least
  have r5 : Ran 648 s t5 := by rw [l5]; exact ran_field u.ran (in' 1 (by decide)) (by decide)
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  have q1 := r5.room; have q2 := r5.low
  obtain ⟨us', sp, e, m1, m2⟩ := prepared (mint := a 6) (amount := due) al (by omega)
  have h_0 : s0.cpiHandler = t5.cpiHandler := handler_ok al
  have h_6 : ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due).cpiHandler = s.cpiHandler := h_0.trans h_5
  have r6 := r5.trans us'.ran
  refine next_acc ?_
  rw [i.same r6 7 (by decide)]
  have pa : Account (a 1) := in' 1 (by decide)
  have pa1 := pa.1; have pa2 := pa.2
  have c88 : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
  have eU : (a 1 + 88 + Pool.settledUnpaid).toNat = (a 1).toNat + 696 := by
    have z : (a 1 + 88 + Pool.settledUnpaid).toNat = (a 1 + 88).toNat + 608 := plus (by rw [c88]; change _ + 608 < _; omega)
    omega
  have pay := escrow_runs (token := a 7) (source := a 4) (dest := a 5) (pool := a 1) (args := args) (s := (s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due)
    (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) (in' 4 (by decide)) (by rw [m1]; exact in' 6 (by decide)) (in' 5 (by decide)) pa
  rw [m1, m2] at pay
  rw [← List.append_nil (payment _)]
  refine .part pay.1 fun _ t7 e7' => next_balance <| next_require fun _ => .done fun _ t e' => ?_
  have q := (u1.name n6.1 (by decide)).symm.trans e6
  -- the pool in the state in which the transfer is ordered
  have mine : readPubkey ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due) (a 1 + 40) = readPubkey s program := by
    have c40 : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
    refine (us'.key (p := a 1 + 40) (by omega) (by omega)).trans ?_
    have before : readPubkey t5 (a 1 + 40) = readPubkey t4 (a 1 + 40) := by
      rw [l5]
      refine key_same (by omega) fun m m1' m2' => ?_
      exact (wrote64 t4 (p := a 1 + 88 + Pool.settledUnpaid) (by omega)).mem m (Or.inl (by omega))
    refine before.trans ?_
    exact (u.name n1.1 (by decide)).trans isPool.1
  have token : readPubkey ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due) (a 7 + 8) ≠ readPubkey s program := by
    have ac := in' 7 (by decide)
    have c1' := ac.1; have c2' := ac.2
    have e8 : (a 7 + 8).toNat = (a 7).toNat + 8 := plus (by simp; omega)
    have before : readPubkey t5 (a 7 + 8) = readPubkey t4 (a 7 + 8) := by
      rw [l5]
      refine key_same (by omega) fun m m1' m2' => ?_
      refine (wrote64 t4 (p := a 1 + 88 + Pool.settledUnpaid) (by omega)).mem m ?_
      rcases i.apart 7 1 (by decide) (by decide) with same | ap
      · change a 7 = a 1 at same
        rw [same] at m1' m2' e8
        omega
      · change (a 7).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 7).toNat at ap
        omega
    rw [us'.key (p := a 7 + 8) (by omega) (by omega), before, u.name n7.1 (by decide), ← u1.name n7.1 (by decide), e7]
    exact Ne.symm ids.2
  have kept : Kept (a 1) ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due) t7 := by
    unfold payFromEscrow at e7'
    obtain ⟨_, _, l3, h⟩ := bind_ok.mp e7'
    obtain ⟨rfl, rfl⟩ := load64_ok.mp l3
    split at h
    · exact transfer_keeps h (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) (in' 4 (by decide)) (by rw [m1]; exact in' 6 (by decide))
        (in' 5 (by decide)) pa (sh.of h_6) pa mine (in' 7 (by decide)) token
        (by
          rw [m1]
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          have c := i.clear 1 (by decide)
          exact ⟨c 4 (by decide), c 6 (by decide), c 5 (by decide), c 1 (by decide)⟩)
    · obtain ⟨-, rfl⟩ := pure_ok.mp h
      exact Kept.refl _ _
  -- the lot is another account than the pool
  have two : a 2 ≠ a 1 := fun same => by
    have z := isLot.same u1 n2 n1.1 n0.1 own
    have len := z.2.1
    have plen := isPool.2.1
    change s.readU64 (a 2 + 80) = lotSize at len
    change s.readU64 (a 1 + 80) = poolSize at plen
    rw [same, plen] at len
    exact absurd len (by decide)
  have lotApart := (i.apart 2 1 (by decide) (by decide)).resolve_left two
  change (a 2).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 2).toNat at lotApart
  have holder : a 2 = a 0 ∨ (a 2).toNat + extent ≤ (a 0).toNat ∨ (a 0).toNat + extent ≤ (a 2).toNat :=
    i.apart 2 0 (by decide) (by decide)
  have closed := lot_rest e' (in' 2 (by decide)) (in' 0 (by decide))
  have word : t.readU64 (a 1 + 88 + Pool.settledUnpaid) = s.readU64 (a 1 + 88 + Pool.settledUnpaid) - due := by
    have afterClose : t.readU64 (a 1 + 88 + Pool.settledUnpaid) = t7.readU64 (a 1 + 88 + Pool.settledUnpaid) := by
      refine read64_same (by omega) fun m m1' m2' => closed.mem m ?_
      have other : (a 0) = (a 1) ∨ (a 0).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 0).toNat :=
        i.apart 0 1 (by decide) (by decide)
      change ¬ ((a 2).toNat ≤ m.toNat ∧ m.toNat < (a 2).toNat + 192 ∨ (a 0).toNat + 72 ≤ m.toNat ∧ m.toNat < (a 0).toNat + 80)
      rcases other with same | ap
      · have z := congrArg UInt64.toNat same
        omega
      · omega
    have afterPay : t7.readU64 (a 1 + 88 + Pool.settledUnpaid) =
        ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due).readU64 (a 1 + 88 + Pool.settledUnpaid) :=
      read64_same (by omega) fun m m1' m2' => kept.mem m ⟨by omega, by omega, by omega⟩
    rw [afterClose, afterPay, us'.r64 (by omega) (by omega), l5, SvmState.readU64_writeU64_same, u.word n1.2 (by decide)]
  have other (o : UInt64) (l : o.toNat = 504 ∨ o.toNat = 512) : t.readU64 (a 1 + 88 + o) = s.readU64 (a 1 + 88 + o) := by
    have eo : (a 1 + 88 + o).toNat = (a 1).toNat + 88 + o.toNat := by rw [plus (by omega), c88]
    have afterClose : t.readU64 (a 1 + 88 + o) = t7.readU64 (a 1 + 88 + o) := by
      refine read64_same (by omega) fun m m1' m2' => closed.mem m ?_
      have apart0 : (a 0) = (a 1) ∨ (a 0).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 0).toNat :=
        i.apart 0 1 (by decide) (by decide)
      change ¬ ((a 2).toNat ≤ m.toNat ∧ m.toNat < (a 2).toNat + 192 ∨ (a 0).toNat + 72 ≤ m.toNat ∧ m.toNat < (a 0).toNat + 80)
      rcases apart0 with same | ap
      · have z := congrArg UInt64.toNat same
        omega
      · omega
    have afterPay : t7.readU64 (a 1 + 88 + o) =
        ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due).readU64 (a 1 + 88 + o) :=
      read64_same (by omega) fun m m1' m2' => kept.mem m ⟨by omega, by omega, by omega⟩
    have lowered : t5.readU64 (a 1 + 88 + o) = t4.readU64 (a 1 + 88 + o) := by
      rw [l5]
      exact (wrote64 t4 (p := a 1 + 88 + Pool.settledUnpaid) (by omega)).r64 (by omega) (by omega)
    rw [afterClose, afterPay, us'.r64 (by omega) (by omega), lowered, u.word n1.2 (by omega)]
  have inner := insideB
  simp only [lotInside, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at inner
  obtain ⟨fits, start⟩ := inner
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)] at start
  have held0 : (s.readU64 (a 2 + 88 + Lot.lock)).toNat ≠ 0 := fun z =>
    (isLot.same u1 n2 n1.1 n0.1 own).2.2.2.1 (UInt64.toNat.inj z)
  have positive : 0 < (s.readU64 (a 3 + 88 + End.shares)).toNat := by omega
  refine ⟨⟨c1, ⟨isPool, isLot.same u1 n2 n1.1 n0.1 own, isEnd.same u n3 own⟩, ⟨(u1.name n7.1 (by decide)).symm.trans e7,
    (u1.name n4.1 (by decide)).symm.trans (e4'.trans (u1.name n1.2 (by decide))), q⟩, ?_, least',
    lot_closed e' (in' 2 (by decide)) (in' 0 (by decide)) holder⟩, ⟨by omega, by omega⟩,
    LpModel.lot_exact _ _ _ _ insideB positive, ?_, ⟨other _ (.inl rfl), other _ (.inr rfl)⟩, mark_cleared e' (in' 2 (by decide)) (in' 0 (by decide)) holder, stands⟩
  · have k := (held yes).same u12 n5
    rw [u12.name n6.1 (by decide), q, show readPubkey _ (AccountView.keyPtr (a 0)) = _ from u12.name n0.1 (by decide)] at k
    exact k
  · have l := UInt64.le_iff_toNat_le.mp least'
    rw [word, UInt64.toNat_sub_of_le _ _ least']
    omega

/-- **A closed lot is refused.** In a state in which the account at position 2 does not have the size of a lot, which is so
    after a collection (its size is zero), `collectLocked` cannot succeed. -/
theorem closed_refused {arr program : UInt64} {s : SvmState} (i : Input s arr 8) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat)
    (closed : s.readU64 (s.readU64 (arr + 8 * 2) + 80) ≠ lotSize) : ∀ u t, collectLocked arr program s ≠ .ok u t :=
  fun u t h => closed ((collect_locked i own room).2 u t h).bound.2.1.2.1

/-- **A lot is collected once.** After a successful collection in `s`, ending in `t`, no `collectLocked` succeeds in a
    state `v` that holds this lot with the size that the first collection left, whatever the other accounts and the
    instruction are. -/
theorem collected_once {arr arr' program program' : UInt64} {s t v : SvmState} {u : Unit}
    (i : Input s arr 8) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) (first : collectLocked arr program s = .ok u t)
    (j : Input v arr' 8) (own' : Near v program') (room' : 2048 ≤ v.stackSp.toNat)
    (same : v.readU64 (arr' + 8 * 2) = s.readU64 (arr + 8 * 2))
    (unchanged : v.readU64 (s.readU64 (arr + 8 * 2) + 80) = t.readU64 (s.readU64 (arr + 8 * 2) + 80)) :
    ∀ u' t', collectLocked arr' program' v ≠ .ok u' t' := by
  have gone : t.readU64 (s.readU64 (arr + 8 * 2) + 80) = 0 := ((collect_locked i own room).2 u t first).gone
  refine closed_refused j own' room' ?_
  rw [same, unchanged, gone]
  decide

/-- **A lot without locked shares is refused**: `collectLocked` cannot succeed on it. A reservation is meant to be such a
    lot; that `RequestRedeem` leaves a new one so rests on the allocation and is not proved. -/
theorem reserved_refused {arr program : UInt64} {s : SvmState} (i : Input s arr 8) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat)
    (empty : s.readU64 (s.readU64 (arr + 8 * 2) + 88 + Lot.lock) = 0) : ∀ u t, collectLocked arr program s ≠ .ok u t :=
  fun u t h => ((collect_locked i own room).2 u t h).bound.2.1.2.2.2.1 empty

end PerpUpG0003.LpDrawn
