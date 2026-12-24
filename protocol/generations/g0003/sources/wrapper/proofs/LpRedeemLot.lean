/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A redemption request that reserves a lot: the request account, the lot account with the record of whose it is, the
  move of the shares into the share escrow, and the record of the request.
-/
import PerpUpG0003.LpRedeemRequest

namespace PerpUpG0003.LpRequests

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpCreate PerpUpG0003.Wrapper
open PerpUpG0003.LpReturn (raise_ok)

instance (a l : UInt64) : Silent (checkNewLot a l) := by silent [checkNewLot, lotSeeds, canonicalBump, absent, systemKey]

/-- **The lot address is free.** The check touches the stack alone, and what it lets pass is an address that holds nothing
    and that no program owns. -/
theorem lot_free {ask lot : UInt64} {bump : UInt8} {t t' : SvmState} (h : checkNewLot ask lot t = .ok bump t')
    (room : 232 ≤ t.stackSp.toNat) (top : t.stackSp.toNat < ACC_MEM_LO.toNat) (a : Account lot) :
    Uses 232 t t' ∧ t.readU64 (lot + 80) = 0 ∧ readPubkey t (lot + 40) = ⟨0, 0, 0, 0⟩ := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [checkNewLot, lotSeeds, canonicalBump] at h
  obtain ⟨b, v0, al, x1, v1, ⟨x2, v2, h1, x3, v3, h2, h3⟩, x5, v5, ⟨x6, v6, find, -, -, -, hu⟩, x7, v7, free, rfl, -, rfl⟩ := h
  subst v5
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have pw : b.toNat + 232 < 2 ^ 64 := by omega
  have w1 : Wrote b.toNat 232 v0 (v0.writeU32 (b + 216) (v0.readU32 (ask + Ask.lot))) := in32 (by decide) pw
  have wr : Wrote b.toNat 232 v0 v6 :=
    (((w1.also (start_wrote h1 (by decide) pw)).also (part_in h2 (by decide) pw)).also
      (part_in h3 (by decide) pw)).also (find_wrote find (by decide) pw)
  have use : Uses 232 t v6 := by
    have c := us.wrote wr (by omega)
    rwa [n] at c
  obtain ⟨rfl, len, owner⟩ := absent_ok free
  have a1 := a.1; have a2 := a.2
  have e80 : (lot + 80).toNat = lot.toNat + 80 := plus (by simp; omega)
  have e40 : (lot + 40).toNat = lot.toNat + 40 := plus (by simp; omega)
  exact ⟨use, (use.r64 (by omega) (by omega)).symm.trans len, (use.key (by omega) (by omega)).symm.trans owner⟩

/-! ### The record of the lot -/

/-- The writes into the lot account, as `reserveLot` makes them after it has created the account. -/
def lotTail (ask d user pool epoch : UInt64) (bump : UInt8) : SolanaM Unit := do
  storeU64 d 0 lotMagic
  storeU8 d Lot.bump bump
  storeU32 d Lot.number (← loadU32 ask Ask.lot)
  storeU64 d Lot.epoch epoch
  pubkeyCopy (d + Lot.pool) pool
  pubkeyCopy (d + Lot.holder) (AccountView.keyPtr user)
  storeU64 d Lot.start (← loadU64 ask Ask.nonce)

/-- The fields that the record of a reserved lot holds, at `d`, the data of the lot account. The `lock` field, which says
    how many shares the lot holds, is not written here: the account was allocated just before. -/
structure LotWritten (v : SvmState) (d : UInt64) (bump : UInt8) (number : UInt32) (epoch : UInt64) (pool holder : Pubkey)
    (start : UInt64) : Prop where
  magic : v.readU64 d = lotMagic
  bump_ : v.readU8 (d + Lot.bump) = bump
  number_ : v.readU32 (d + Lot.number) = number
  epoch_ : v.readU64 (d + Lot.epoch) = epoch
  pool_ : readPubkey v (d + Lot.pool) = pool
  holder_ : readPubkey v (d + Lot.holder) = holder
  start_ : v.readU64 (d + Lot.start) = start

theorem lot_written {ask lot user epoch p : UInt64} {bump : UInt8} {u : Unit} {t v : SvmState}
    (h : lotTail ask (lot + 88) user (p + 8) epoch bump t = .ok u v) (w : ask.toNat + 152 ≤ ACC_MEM_LO.toNat)
    (a : Account lot) (ap : Beside t p lot) (au : Beside t user lot) :
    LotWritten v (lot + 88) bump (t.readU32 (ask + Ask.lot)) epoch (readPubkey t (p + 8)) (readPubkey t (user + 8))
      (t.readU64 (ask + Ask.nonce)) ∧ Wrote (lot + 88).toNat 96 t v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have r88 : (lot + 88).toNat = lot.toNat + 88 := plus (by simp; omega)
  generalize ed : lot + 88 = d at h r88 ⊢
  have rb (o : UInt64) (l : o.toNat ≤ 96) : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  have q8 : (d + Lot.bump).toNat = d.toNat + 8 := rb Lot.bump (by decide)
  have q12 : (d + Lot.number).toNat = d.toNat + 12 := rb Lot.number (by decide)
  have q16 : (d + Lot.epoch).toNat = d.toNat + 16 := rb Lot.epoch (by decide)
  have q24 : (d + Lot.pool).toNat = d.toNat + 24 := rb Lot.pool (by decide)
  have q56 : (d + Lot.holder).toNat = d.toNat + 56 := rb Lot.holder (by decide)
  have q88 : (d + Lot.start).toNat = d.toNat + 88 := rb Lot.start (by decide)
  have out (o : UInt64) (l : o.toNat ≤ 144) {v : SvmState} (f : Wrote d.toNat 96 t v) : v.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact f.r64 (by omega) (by omega)
  have key {x : UInt64} (b : Beside t x lot) {v : SvmState} (f : Wrote d.toNat 96 t v) : readPubkey v (x + 8) = readPubkey t (x + 8) := by
    have x1 := b.1.1; have x2 := b.1.2
    have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    have far : x.toNat + 40 ≤ d.toNat ∨ d.toNat + 96 ≤ x.toNat + 8 := by
      have : extent = 10328 := rfl
      rcases b.2 with e | e | e
      · rw [e]; omega
      · omega
      · omega
    exact key_same (by omega) fun y l h => f.mem y (by omega)
  have apart {x : UInt64} (b : Beside t x lot) (o : UInt64) (l : 24 ≤ o.toNat) (l' : o.toNat + 32 ≤ 96) :
      (x + 8).toNat + 32 ≤ (d + o).toNat ∨ (d + o).toNat + 32 ≤ (x + 8).toNat := by
    have x1 := b.1.1; have x2 := b.1.2
    have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    have eo : (d + o).toNat = d.toNat + o.toNat := rb o (by omega)
    have : extent = 10328 := rfl
    rcases b.2 with e | e | e
    · rw [e] at e8 ⊢; omega
    · omega
    · omega
  have ke (x : UInt64) (b : Beside t x lot) : (x + 8).toNat + 32 < 2 ^ 64 := by
    have x1 := b.1.1; have x2 := b.1.2
    have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    omega
  unfold lotTail at h
  obtain ⟨_, s1, e, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp e
  try rw [UInt64.add_zero] at h
  have w1 : Wrote d.toNat 8 t (t.writeU64 d lotMagic) := wrote64 t (by omega)
  have m1 : (t.writeU64 d lotMagic).readU64 d = lotMagic := SvmState.readU64_writeU64_same ..
  generalize t.writeU64 d lotMagic = s1 at h w1 m1
  obtain ⟨_, s2, e, h⟩ := bind_ok.mp h
  obtain rfl := store8_ok.mp e
  have w2 := wrote8 s1 (p := d + Lot.bump) (v := bump)
  rw [q8] at w2
  have m2 : (s1.writeU8 (d + Lot.bump) bump).mem (d + Lot.bump) = bump := by simp [SvmState.writeU8]
  generalize s1.writeU8 (d + Lot.bump) bump = s2 at h w2 m2
  have f2 : Wrote d.toNat 96 t s2 := (w1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load32_ok.mp e
  subst u1
  have l3 : s2.readU32 (ask + Ask.lot) = t.readU32 (ask + Ask.lot) := by rw [half, half, out Ask.lot (by decide) f2]
  rw [l3] at h
  obtain ⟨_, s3, e, h⟩ := bind_ok.mp h
  obtain rfl := store32_ok.mp e
  have w3 := wrote32 s2 (p := d + Lot.number) (v := t.readU32 (ask + Ask.lot)) (by omega)
  rw [q12] at w3
  have m3 : (s2.writeU32 (d + Lot.number) (t.readU32 (ask + Ask.lot))).readU32 (d + Lot.number) = t.readU32 (ask + Ask.lot) :=
    readU32_writeU32_same ..
  generalize s2.writeU32 (d + Lot.number) (t.readU32 (ask + Ask.lot)) = s3 at h w3 m3
  obtain ⟨_, s4, e, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp e
  have w4 := wrote64 s3 (p := d + Lot.epoch) (v := epoch) (by omega)
  rw [q16] at w4
  have m4 : (s3.writeU64 (d + Lot.epoch) epoch).readU64 (d + Lot.epoch) = epoch := SvmState.readU64_writeU64_same ..
  generalize s3.writeU64 (d + Lot.epoch) epoch = s4 at h w4 m4
  have f4 : Wrote d.toNat 96 t s4 := (f2.also (w3.wide (by omega) (by omega))).also (w4.wide (by omega) (by omega))
  obtain ⟨_, s5, e, h⟩ := bind_ok.mp h
  have ap5 := apart ap Lot.pool (by decide) (by decide)
  obtain ⟨m5, w5⟩ := copy_ok e (by omega) (ke p ap) ap5
  rw [q24] at w5
  rw [key ap f4] at m5
  have f5 : Wrote d.toNat 96 t s5 := f4.also (w5.wide (by omega) (by omega))
  obtain ⟨_, s6, e, h⟩ := bind_ok.mp h
  have ap6 := apart au Lot.holder (by decide) (by decide)
  obtain ⟨m6, w6⟩ := copy_ok e (by omega) (ke user au) ap6
  rw [q56] at w6
  change readPubkey s6 (d + Lot.holder) = readPubkey s5 (user + 8) at m6
  rw [key au f5] at m6
  have f6 : Wrote d.toNat 96 t s6 := f5.also (w6.wide (by omega) (by omega))
  obtain ⟨x, u1, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u1
  rw [out Ask.nonce (by decide) f6] at h
  obtain rfl := store64_ok.mp h
  have w7 := wrote64 s6 (p := d + Lot.start) (v := t.readU64 (ask + Ask.nonce)) (by omega)
  rw [q88] at w7
  have m7 : (s6.writeU64 (d + Lot.start) (t.readU64 (ask + Ask.nonce))).readU64 (d + Lot.start) = t.readU64 (ask + Ask.nonce) :=
    SvmState.readU64_writeU64_same ..
  generalize s6.writeU64 (d + Lot.start) (t.readU64 (ask + Ask.nonce)) = v at w7 m7 ⊢
  have all : Wrote d.toNat 96 t v := f6.also (w7.wide (by omega) (by omega))
  -- what each later write leaves alone
  have g6 : Wrote (d.toNat + 88) 8 s6 v := w7
  have g5 : Wrote (d.toNat + 56) 40 s5 v := (w6.wide (a := d.toNat + 56) (n := 40) (by omega) (by omega)).also (g6.wide (by omega) (by omega))
  have g4 : Wrote (d.toNat + 24) 72 s4 v := (w5.wide (a := d.toNat + 24) (n := 72) (by omega) (by omega)).also (g5.wide (by omega) (by omega))
  have g3 : Wrote (d.toNat + 16) 80 s3 v := (w4.wide (a := d.toNat + 16) (n := 80) (by omega) (by omega)).also (g4.wide (by omega) (by omega))
  have g2 : Wrote (d.toNat + 12) 84 s2 v := (w3.wide (a := d.toNat + 12) (n := 84) (by omega) (by omega)).also (g3.wide (by omega) (by omega))
  have g1 : Wrote (d.toNat + 8) 88 s1 v := (w2.wide (a := d.toNat + 8) (n := 88) (by omega) (by omega)).also (g2.wide (by omega) (by omega))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, m7⟩, all⟩
  · exact (g1.r64 (p := d) (Or.inl (by omega)) (by omega)).trans m1
  · exact (g2.mem (d + Lot.bump) (Or.inl (by omega))).trans m2
  · exact (read32_same (p := d + Lot.number) (by omega) fun x a c => g3.mem x (Or.inl (by omega))).trans m3
  · exact (g4.r64 (p := d + Lot.epoch) (Or.inl (by omega)) (by omega)).trans m4
  · exact (key_same (p := d + Lot.pool) (by omega) fun x a c => g5.mem x (Or.inl (by omega))).trans m5
  · exact (key_same (p := d + Lot.holder) (by omega) fun x a c => g6.mem x (Or.inl (by omega))).trans m6

instance (a d u p e : UInt64) (b : UInt8) : Silent (lotTail a d u p e b) := by silent [lotTail]

/-- **The lot account.** The orders that create it, and then the record that is written into it. `c` is the state after
    the orders, from which on only the lot account is written. -/
theorem lot_reserved {ask lot fund user system pool program : UInt64} {bump : UInt8} {t : SvmState} {key : Pubkey} {A W : UInt64 → Prop}
    (room : 712 ≤ t.stackSp.toNat) (above : t.stackSp.toNat ≤ ask.toNat) (w : ask.toNat + 152 < ACC_MEM_LO.toNat)
    (fu : t.readU64 (ask + Ask.user) = user) (fs : t.readU64 (ask + Ask.system) = system) (fp : t.readU64 (ask + Ask.program) = program)
    (fq : t.readU64 (ask + Ask.pool) = pool) (au : Account user) (ay : Account system) (al : Account lot) (own : Account (program - 8))
    (bp : Beside t pool lot) (bu : Beside t user lot) (other : readPubkey t (system + 8) ≠ key) (keys : AddressesKept t A)
    (asys : A system) (aown : A (program - 8)) (auser : A user) (apool : A pool)
    (wide : ∀ x, W x → Aside user x ∧ Aside lot x) (named : ∀ x, A x → Account x → Aside user x ∧ Aside lot x) :
    Runs (creation system user lot (t.readU64 (lot + 72)) fund lotSize (readPubkey t program))
      (fun v => ∃ c, Ran 712 t c ∧ Leaves t c key A W ∧ Spares t [user, lot] c (creation system user lot (t.readU64 (lot + 72)) fund lotSize (readPubkey t program)) ∧
        Wrote (lot + 88).toNat 96 c v ∧ v.cpiHandler = c.cpiHandler ∧ LotWritten v (lot + 88) bump (t.readU32 (ask + Ask.lot)) (t.readU64 (pool + 88 + Pool.lockEpoch))
          (readPubkey t (pool + 8)) (readPubkey t (user + 8)) (t.readU64 (ask + Ask.nonce)))
      (reserveLot ask (pool + 88) lot fund bump) t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have o1 := own.1; have o2 := own.2
  have pw : program.toNat = (program - 8).toNat + 8 := by
    have h : (program - 8 + 8).toNat = (program - 8).toNat + 8 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  unfold reserveLot lotSeeds recordSigner
  simp only [bind_next]
  refine .next fun b v0 al' => .next fun x1 v1 h1 => .next fun x2 v2 h2 => .next fun x3 v3 h3 => .next fun x4 v4 h4 => .next fun x5 v5 h5 =>
    .next fun x6 v6 h6 => .next fun x7 v7 h7 => .next fun x8 v8 h8 => .next fun x9 v9 h9 => .next fun x10 v10 h10 => .next fun x11 v11 h11 =>
    .next fun x12 v12 h12 => .next fun x13 v13 h13 => .next fun x14 v14 h14 => .next fun x15 v15 h15 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al' (by decide) (by change 232 ≤ _; omega)
  have hs : v15.cpiHandler = t.cpiHandler := by
    rw [(pure_ok.mp h15).2, handler_ok h14, handler_ok h13, handler_ok h12, handler_ok h11,
      handler_ok h10, handler_ok h9, handler_ok h8, handler_ok h7, (load32_ok.mp h6).2, (load64_ok.mp h5).2, (load64_ok.mp h4).2,
      (load64_ok.mp h3).2, (load64_ok.mp h2).2, (load64_ok.mp h1).2, handler_ok al']
  have n : recordBlock.toNat = 232 := rfl
  have pw : b.toNat + 232 < 2 ^ 64 := by omega
  obtain ⟨c1, rfl⟩ := load64_ok.mp h1
  obtain ⟨c2, rfl⟩ := load64_ok.mp h2
  obtain ⟨c3, rfl⟩ := load64_ok.mp h3
  obtain ⟨c4, rfl⟩ := load64_ok.mp h4
  obtain ⟨c5, rfl⟩ := load64_ok.mp h5
  obtain ⟨-, rfl⟩ := load32_ok.mp h6
  obtain ⟨c17, rfl⟩ := pure_ok.mp h15
  obtain rfl := store32_ok.mp h7
  have w8 : Wrote b.toNat 232 v6 (v6.writeU32 (b + 216) x6) := in32 (by decide) pw
  have w10 := (w8.also (start_wrote h8 (by decide) pw)).also (part_in h9 (by decide) pw)
  have w12 := w10.also (part_in h10 (by decide) pw)
  obtain rfl := store8_ok.mp h11
  have w13 := w12.also (in8 (p := b) (o := 4) (v := bump) (s := v10) (by decide) pw)
  have w14 := w13.also (part_in h12 (by decide) pw)
  obtain rfl := store64_ok.mp h13
  obtain rfl := store64_ok.mp h14
  have w16 : Wrote b.toNat 232 v6 ((v12.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (4 + 1)) :=
    (w14.also (in64 (by decide) pw)).also (in64 (by decide) pw)
  have use : Uses 232 t ((v12.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (4 + 1)) := by
    have a := us.wrote w16 (by omega)
    rwa [n] at a
  generalize (v12.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (4 + 1) = v at use c17 hs ⊢
  have before (o : UInt64) (l : o.toNat ≤ 144) : v6.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact us.r64 (by omega) (by omega)
  have word (o : UInt64) (l : o.toNat ≤ 144) : v.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact use.r64 (by omega) (by omega)
  have user_v : x1 = user := c1.trans ((us.r64 (p := ask + Ask.user) (by change t.stackSp.toNat ≤ (ask + 0).toNat; rw [UInt64.add_zero]; omega)
    (by change (ask + 0).toNat + 8 ≤ _; rw [UInt64.add_zero]; omega)).trans fu)
  have system_v : x2 = system := c2.trans ((before Ask.system (by decide)).trans fs)
  have program_v : x3 = program := c3.trans ((before Ask.program (by decide)).trans fp)
  have pool_v : x5 = pool := c5.trans ((before Ask.pool (by decide)).trans fq)
  have p1 := bp.1.1; have p2 := bp.1.2
  have e88 : (pool + 88).toNat = pool.toNat + 88 := plus (by simp; omega)
  have eE : (pool + 88 + Pool.lockEpoch).toNat = pool.toNat + 600 := by
    have z : (pool + 88 + Pool.lockEpoch).toNat = (pool + 88).toNat + 512 := plus (by rw [e88]; change _ + 512 < _; omega)
    omega
  have epoch_v : x4 = t.readU64 (pool + 88 + Pool.lockEpoch) := c4.trans (us.r64 (by omega) (by omega))
  have number_v : v6.readU32 (ask + Ask.lot) = t.readU32 (ask + Ask.lot) := by rw [half, half, before Ask.lot (by decide)]
  rw [c17, user_v, system_v, program_v, pool_v, epoch_v]
  have l1 := al.1; have l2 := al.2; have y1 := ay.1; have y2 := ay.2
  have e72 : (lot + 72).toNat = lot.toNat + 72 := plus (by simp; omega)
  have e8 : (system + 8).toNat = system.toNat + 8 := plus (by simp; omega)
  have held : v.readU64 (lot + 72) = t.readU64 (lot + 72) := use.r64 (by omega) (by omega)
  have id : readPubkey v program = readPubkey t program := use.key (by omega) (by omega)
  have sk : readPubkey v (system + 8) ≠ key := by rw [use.key (p := system + 8) (by omega) (by omega)]; exact other
  have q := use.room; have q' := use.low
  have made := create_runs (payer := user) (system := system) (target := lot) (program := program) (fund := fund) (size := lotSize)
    (seeds := b + 160) (s := v) (W := W) (by omega) (by omega) ay au al own sk (keys.of hs) asys aown wide named
  rw [held, id] at made
  rw [← List.append_nil (creation _ _ _ _ _ _ _)]
  refine Runs.part made.1 fun z c e => ?_
  obtain ⟨r, l, k⟩ := made.2 z c e
  have all := use.ran.trans r
  have leaves : Leaves t c key A W := (Leaves.stack use hs (by omega)).trans l
  show Runs [] _ (lotTail ask (lot + 88) user (pool + 8) (t.readU64 (pool + 88 + Pool.lockEpoch)) bump) c
  refine ⟨.quiet (quiet _ _), fun y f ef => ?_⟩
  have pask (o : UInt64) (lo' : o.toNat ≤ 144) : c.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact (r.r64 (by omega) (by omega)).trans (word o lo')
  obtain ⟨rec, wr⟩ := lot_written ef (by omega) al bp bu
  rw [show c.readU32 (ask + Ask.lot) = t.readU32 (ask + Ask.lot) by rw [half, half, pask Ask.lot (by decide)],
    pask Ask.nonce (by decide), leaves.named pool apool bp.1, leaves.named user auser bu.1] at rec
  have spared : Spares t [user, lot] c (creation system user lot (t.readU64 (lot + 72)) fund lotSize (readPubkey t program)) := by
    intro x ax alone apart a p q''
    have far := ax.1
    have alone' : LeftAlone v (creation system user lot (t.readU64 (lot + 72)) fund lotSize (readPubkey t program)) x :=
      fun c' m i inv h' b' h1' h2' h3' => by rw [hs]; exact alone c' m i inv h' b' h1' h2' h3'
    exact (k x ax alone' apart a p q'').trans (use.mem a (by omega))
  exact ⟨c, ⟨all.mem, all.low, by have := all.room; omega⟩, leaves, by rw [List.append_nil]; exact spared, wr,
    handler_ok (m := lotTail ask (lot + 88) user (pool + 8) (t.readU64 (pool + 88 + Pool.lockEpoch)) bump) ef, rec⟩

/-! ### The whole request -/

/-- The word to be stored lies apart from the words that the block holds. -/
local macro "disjoint" : tactic => `(tactic| simp [Ask.user, Ask.pool, Ask.request, Ask.program, Ask.amount, Ask.minOut, Ask.quoteAcc,
  Ask.shareAcc, Ask.system, Ask.nonce, Ask.kind, Ask.flags, Ask.lot, Ask.maxForfeit, Ask.fund, Ask.bump])

/-- One of the words that the block holds. -/
local macro "member" : tactic => `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

instance (d : UInt64) : Silent (lotFund d) := by silent [lotFund, fundTarget]

theorem lotFund_ok {data v : UInt64} {s t : SvmState} (h : lotFund data s = .ok v t) :
    v = s.readU64 (data + 34) + s.readU64 (data + 42) * lotSize ∧ t = s := by
  steps [lotFund, fundTarget] at h
  obtain ⟨_, _, h⟩ := h
  exact h

/-- The funding target that a redemption request names for its lot: `rentBase + rentPerByte * 104`. -/
def lotTarget (s : SvmState) (data : UInt64) : UInt64 := s.readU64 (data + 34) + s.readU64 (data + 42) * lotSize

theorem LotWritten.same {v f : SvmState} {d epoch start : UInt64} {bump : UInt8} {number : UInt32} {pool holder : Pubkey}
    (r : LotWritten v d bump number epoch pool holder start) (w : d.toNat + 96 < 2 ^ 63)
    (h : ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 96 → f.mem x = v.mem x) :
    LotWritten f d bump number epoch pool holder start := by
  have rb (o : UInt64) (l : o.toNat ≤ 96) : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  have q8 : (d + Lot.bump).toNat = d.toNat + 8 := rb Lot.bump (by decide)
  have q12 : (d + Lot.number).toNat = d.toNat + 12 := rb Lot.number (by decide)
  have q16 : (d + Lot.epoch).toNat = d.toNat + 16 := rb Lot.epoch (by decide)
  have q24 : (d + Lot.pool).toNat = d.toNat + 24 := rb Lot.pool (by decide)
  have q56 : (d + Lot.holder).toNat = d.toNat + 56 := rb Lot.holder (by decide)
  have q88 : (d + Lot.start).toNat = d.toNat + 88 := rb Lot.start (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (read64_same (p := d) (by omega) fun x a b => h x a (by omega)).trans r.magic
  · exact (h (d + Lot.bump) (by omega) (by omega)).trans r.bump_
  · exact (read32_same (p := d + Lot.number) (by omega) fun x a b => h x (by omega) (by omega)).trans r.number_
  · exact (read64_same (p := d + Lot.epoch) (by omega) fun x a b => h x (by omega) (by omega)).trans r.epoch_
  · exact (key_same (p := d + Lot.pool) (by omega) fun x a b => h x (by omega) (by omega)).trans r.pool_
  · exact (key_same (p := d + Lot.holder) (by omega) fun x a b => h x (by omega) (by omega)).trans r.holder_
  · exact (read64_same (p := d + Lot.start) (by omega) fun x a b => h x (by omega) (by omega)).trans r.start_

/-- What holds when a redemption request that reserves a lot has been taken: what holds without a lot, and the lot
    account, which held nothing before, carries the record of the pool, the signer, the current lock epoch, the lot
    number and the request's nonce. -/
def Reserved (s t : SvmState) (program data : UInt64) (a : UInt64 → UInt64) (flags : UInt8) : Prop :=
  Requested s t program data a flags ∧ (s.readU64 (a 10 + 80) = 0 ∧ readPubkey s (a 10 + 40) = ⟨0, 0, 0, 0⟩) ∧
    ∃ bump, LotWritten t (a 10 + 88) bump (s.readU32 (data + 18)) (s.readU64 (a 1 + 88 + Pool.lockEpoch))
      (readPubkey s (a 1 + 8)) (readPubkey s (a 0 + 8)) (s.readU32 (data + 22)).toUInt64

/-- **RequestRedeem with a lot.** With flag bit 2 (`NoLock`) clear in byte 17 of the data, on success it gives the orders
    that create the request account, then those that create the account at position 10, then one order of the Token
    program: the named shares from the account at position 5 to the pool's share escrow, on the signature of the account
    at position 0. The lot account is written before that order, so it rests on `alone`: neither the orders for the
    request account nor the transfer is handed the account at position 10, which `lotOwn` says of positions 0, 3 and 7. -/
theorem request_redeem_locked {arr data program : UInt64} {s : SvmState} (j : Input s arr 11) (room : 4096 ≤ s.stackSp.toNat)
    (nd : Near s data) (dd : DataKept s data arr 11) (dp : DataKept s (program - 1) arr 11)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 0) ∨ x = s.readU64 (arr + 8 * 1) ∨ x = s.readU64 (arr + 8 * 5) ∨
      x = s.readU64 (arr + 8 * 6) ∨ x = s.readU64 (arr + 8 * 8) ∨ x = s.readU64 (arr + 8 * 9)))
    (ids : DistinctIds (readPubkey s program)) (sys : readPubkey s program ≠ ⟨0, 0, 0, 0⟩)
    (two : s.readU64 (arr + 8 * 10) ≠ s.readU64 (arr + 8 * 4))
    (lotOwn : ∀ y ∈ [s.readU64 (arr + 8 * 0), s.readU64 (arr + 8 * 3), s.readU64 (arr + 8 * 7)], y ≠ s.readU64 (arr + 8 * 10))
    (alone : LeftAlone s (creation (s.readU64 (arr + 8 * 9)) (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 4))
        (s.readU64 (s.readU64 (arr + 8 * 4) + 72)) (redeemTarget s data) requestSize (readPubkey s program) ++
      [Asks ⟨s.readU64 (arr + 8 * 8), s.readU64 (arr + 8 * 5), s.readU64 (arr + 8 * 7), s.readU64 (arr + 8 * 3),
        s.readU64 (arr + 8 * 0), s.readU64 (data + 1)⟩]) (s.readU64 (arr + 8 * 10)))
    (locked : (s.readU8 (data + 17)).toUInt64 &&& flagNoLock = 0) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    Runs (creation (a 9) (a 0) (a 4) (s.readU64 (a 4 + 72)) (redeemTarget s data) requestSize (readPubkey s program) ++
        (creation (a 9) (a 0) (a 10) (s.readU64 (a 10 + 72)) (lotTarget s data) lotSize (readPubkey s program) ++
        [Asks ⟨a 8, a 5, a 7, a 3, a 0, s.readU64 (data + 1)⟩]))
      (fun t => Reserved s t program data a (s.readU8 (data + 17)))
      (requestRedeem arr data program) s := by
  intro a
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i : Input s arr 10 := Input.fewer j (by omega)
  have taken : ((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0) = true := by rw [locked]; rfl
  have byte : ((s.readU8 (data + 17)).toUInt64).toUInt8 = s.readU8 (data + 17) := by simp
  refine redeem_front j (by omega) (fun _ => Nat.le_refl _) room nd fun ask b t20 checks len4 key4 u20 sp20 above low hd20 h20 => ?_
  rw [ite_eq_left taken, ← byte]
  generalize (s.readU8 (data + 17)).toUInt64 = fl at h20 ⊢
  let amount := s.readU64 (data + 1)
  have h1 := j.low; have h2 := j.high
  have in' (k : UInt64) (h : k.toNat < 11) : Account (a k) := j.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have isPool : IsPool s (a 1) program := checks.isPool
  have csys : readPubkey s (a 9 + 8) = ⟨0, 0, 0, 0⟩ := checks.system
  have big (k : UInt64) (h : k.toNat < 11) : ACC_MEM_LO.toNat ≤ (a k).toNat ∧ (a k).toNat < 2 ^ 62 := in' k h
  have p88 : (a 1 + 88).toNat = (a 1).toNat + 88 := by
    have := big 1 (by decide)
    exact plus (by simp; omega)
  have a1big := big 1 (by decide)
  have a4big := big 4 (by decide)
  have abig := big 10 (by decide)
  have w152 : ask.toNat + 152 < ACC_MEM_LO.toNat := by omega
  have w : ask.toNat + 152 < 2 ^ 64 := by omega
  have e4 : extent = 10328 := rfl
  have e78 : program - 1 - 7 = program - 8 := by
    apply UInt64.toNat_inj.mp
    have := program.toNat_lt
    simp [UInt64.toNat_sub]
    omega
  refine next_arr j u20.ran (j := 10) (by decide) ?_
  unfold openWithLot
  simp only [bind_next]
  refine .next fun bump L k20 => ?_
  have q20 := u20.room; have q20' := u20.low
  obtain ⟨uL, len10, own10⟩ := lot_free k20 (by omega) (by omega) (in' 10 (by decide))
  have len10s : s.readU64 (a 10 + 80) = 0 := by
    have e : (a 10 + 80).toNat = (a 10).toNat + 80 := plus (by simp; omega)
    exact (u20.r64 (by omega) (by omega)).symm.trans len10
  have own10s : readPubkey s (a 10 + 40) = ⟨0, 0, 0, 0⟩ := by
    have e : (a 10 + 40).toNat = (a 10).toNat + 40 := plus (by simp; omega)
    exact (u20.key (by omega) (by omega)).symm.trans own10
  have uU : Uses 832 s L := u20.trans uL
  have hdL : L.cpiHandler = s.cpiHandler := (handler_ok k20).trans hd20
  have spL : L.stackSp.toNat ≤ ask.toNat := Nat.le_trans uL.low sp20
  have hasL : Has L ask _ := h20.keep w fun x lx hx => uL.mem x (by have := sp20; omega)
  have ne101 : a 10 ≠ a 1 := by
    intro h
    have z := isPool.2.1
    rw [← h, len10s] at z
    exact absurd z (by decide)
  have apart101 : (a 10).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 10).toNat :=
    (j.apart 10 1 (by decide) (by decide)).resolve_left ne101
  have apart104 : (a 10).toNat + extent ≤ (a 4).toNat ∨ (a 4).toNat + extent ≤ (a 10).toNat :=
    (j.apart 10 4 (by decide) (by decide)).resolve_left two
  refine .next fun am t21 k21 => ?_
  obtain ⟨e21, rfl⟩ := load64_ok.mp k21
  have d21 : am = amount := by
    rw [e21]; exact hasL.get (off := Ask.amount) (v := amount) (by member)
  rw [d21]
  refine .next fun _ T k22 => ?_
  have pending : (a 1 + 88 + Pool.pendingRedeemShares).toNat = (a 1).toNat + 656 := by
    have z : (a 1 + 88 + Pool.pendingRedeemShares).toNat = (a 1 + 88).toNat + 568 := plus (by rw [p88]; have := a1big.2; change _ + 568 < _; omega)
    omega
  have before : t21.readU64 (a 1 + 88 + Pool.pendingRedeemShares) = s.readU64 (a 1 + 88 + Pool.pendingRedeemShares) :=
    uU.r64 (by omega) (by omega)
  obtain ⟨fits, eT⟩ := raise_fits k22
  rw [before] at fits eT
  have xT := wrote64 t21 (p := a 1 + 88 + Pool.pendingRedeemShares)
    (v := s.readU64 (a 1 + 88 + Pool.pendingRedeemShares) + amount) (by omega)
  rw [← eT] at xT
  have rT : Ran 832 s T := uU.ran.wrote xT (by omega)
  have hdT : T.cpiHandler = s.cpiHandler := (handler_ok k22).trans hdL
  have spT : T.stackSp.toNat ≤ ask.toNat := by rw [xT.sp]; exact spL
  have stack (off : UInt64) (l : off.toNat ≤ 144) : T.readU64 (ask + off) = t21.readU64 (ask + off) := by
    have e : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
    exact xT.r64 (by omega) (by omega)
  have d8 : ACC_MEM_LO.toNat ≤ (data - 7).toNat ∧ (data - 7).toNat < 2 ^ 62 := dd.region
  have dn : data.toNat = (data - 7).toNat + 7 := by
    have h : (data - 7 + 7).toNat = (data - 7).toNat + 7 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have dataT (o : UInt64) (l : o.toNat ≤ 42) : T.readU64 (data + o) = s.readU64 (data + o) := by
    have e : (data + o).toNat = data.toNat + o.toNat := plus (by omega)
    have far : (data + o).toNat + 8 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
        (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (data + o).toNat := by
      rw [e, pending]
      have y : (data - 7).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (data - 7).toNat := dd.apart 1 (by decide)
      generalize (data - 7).toNat = d7 at dn d8 y
      omega
    exact (xT.r64 (by omega) (by omega)).trans (uU.word nd (by omega))
  refine .next fun fd t23 k23 => ?_
  obtain ⟨e23, z23⟩ := fund_ok k23
  rw [z23]
  have d23 : fd = redeemTarget s data := by
    rw [e23]; unfold redeemTarget; rw [dataT 34 (by decide), dataT 42 (by decide)]
  refine .next fun ft t23' k23' => ?_
  obtain ⟨e23', z23'⟩ := lotFund_ok k23'
  rw [z23']
  have d23' : ft = lotTarget s data := by
    rw [e23']; unfold lotTarget; rw [dataT 34 (by decide), dataT 42 (by decide)]
  rw [d23']
  refine .next fun rq t24 k24 => ?_
  obtain ⟨e24, z24⟩ := load64_ok.mp k24
  rw [z24]
  have d24 : rq = a 4 := e24.trans ((stack Ask.request (by decide)).trans (hasL.get (by member)))
  rw [d24]
  refine .next fun _ t25 k25 => ?_
  have reads1 : Reads (requireFunded (a 4) fd) := by only_reads [requireFunded, AccountView.lamports]
  rw [reads k25]
  refine .next fun _ t26 k26' => ?_
  have reads2 : Reads (requireFunded (a 10) (lotTarget s data)) := by only_reads [requireFunded, AccountView.lamports]
  rw [reads k26']
  refine .next fun _ F k26 => ?_
  have hdF : F.cpiHandler = s.cpiHandler := (handler_ok k26).trans hdT
  obtain rfl := store64_ok.mp k26
  have e112 : (ask + Ask.fund).toNat = ask.toNat + 112 := plus (n := 112) (by simp; omega)
  have xF := wrote64 T (p := ask + Ask.fund) (v := fd) (by omega)
  have hasT : Has T ask _ := hasL.keep w fun x lx hx => xT.mem x (by omega)
  have hasF := Has.put (off := Ask.fund) (v := fd) hasT w (by decide) (by disjoint)
  generalize hF : T.writeU64 (ask + Ask.fund) fd = F at hdF xF hasF ⊢
  have rF : Ran 832 s F := ⟨fun x hx hl => (xF.mem x (Or.inr (by omega))).trans (rT.mem x hx hl), by rw [xF.sp]; exact rT.low,
    by rw [xF.sp]; exact rT.room⟩
  have spF : F.stackSp.toNat ≤ ask.toNat := by rw [xF.sp]; exact spT
  have keepF (p : UInt64) (h : p.toNat + 8 ≤ ask.toNat + 112 ∨ ask.toNat + 120 ≤ p.toNat) (k : p.toNat + 8 ≤ 2 ^ 64) :
      F.readU64 p = T.readU64 p := xF.r64 (by omega) k
  have keyF (p : UInt64) (h : p.toNat + 32 ≤ ask.toNat + 112 ∨ ask.toNat + 120 ≤ p.toNat) (k : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey F p = readPubkey T p := key_same k fun x l r => xF.mem x (by omega)
  have pn : program.toNat = (program - 8).toNat + 8 := by
    have r : ACC_MEM_LO.toNat ≤ (program - 8).toNat ∧ (program - 8).toNat < 2 ^ 62 := by
      have := dp.region
      rwa [e78] at this
    have h : (program - 8 + 8).toNat = (program - 8).toNat + 8 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have preg : ACC_MEM_LO.toNat ≤ (program - 8).toNat ∧ (program - 8).toNat < 2 ^ 62 := e78 ▸ dp.region
  have papart : (program - 8).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (program - 8).toNat := e78 ▸ dp.apart 1 (by decide)
  have progT : readPubkey T program = readPubkey s program := by
    have far : program.toNat + 32 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
        (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ program.toNat := by omega
    refine (key_same (by omega) fun x lx hx => xT.mem x (by omega)).trans (uU.key (by omega) (by omega))
  have ne41 : a 4 ≠ a 1 := by
    intro h
    have z := isPool.2.1
    rw [← h, len4] at z
    exact absurd z (by decide)
  have apart41 : (a 4).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 4).toNat :=
    (j.apart 4 1 (by decide) (by decide)).resolve_left ne41
  have held : T.readU64 (a 4 + 72) = s.readU64 (a 4 + 72) := by
    have e : (a 4 + 72).toNat = (a 4).toNat + 72 := plus (by simp; omega)
    exact (xT.r64 (by omega) (by omega)).trans (uU.r64 (by omega) (by omega))
  have header (k : UInt64) (h : k.toNat < 11) : readPubkey T (a k + 8) = readPubkey s (a k + 8) := by
    have ak := big k h
    have e : (a k + 8).toNat = (a k).toNat + 8 := plus (by simp; omega)
    have far : (a k).toNat + 40 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
        (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (a k).toNat + 8 := by
      rcases j.apart k 1 h (by decide) with x | x | x
      · change a k = a 1 at x
        rw [x]; omega
      · change (a k).toNat + extent ≤ (a 1).toNat at x
        omega
      · change (a 1).toNat + extent ≤ (a k).toNat at x
        omega
    exact (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans (uU.key (by omega) (by omega))
  have word (off v : UInt64) (m : (off, v) ∈ _) : F.readU64 (ask + off) = v := hasF.get m
  have headerF (k : UInt64) (h : k.toNat < 11) : readPubkey F (a k + 8) = readPubkey s (a k + 8) := by
    have ak := big k h
    have e : (a k + 8).toNat = (a k).toNat + 8 := plus (by simp; omega)
    exact (keyF _ (by omega) (by omega)).trans (header k h)
  have progF : readPubkey F program = readPubkey s program := (keyF _ (by omega) (by omega)).trans progT
  have heldF : F.readU64 (a 4 + 72) = s.readU64 (a 4 + 72) := by
    have e : (a 4 + 72).toNat = (a 4).toNat + 72 := plus (by simp; omega)
    exact (keepF _ (by omega) (by omega)).trans held
  have other : readPubkey F (a 9 + 8) ≠ readPubkey s program := by
    rw [headerF 9 (by decide)]
    change readPubkey s (s.readU64 (arr + 8 * 9) + 8) ≠ _
    rw [csys]; exact fun h => sys h.symm
  let A : UInt64 → Prop := fun x => (x = a 0 ∨ x = a 1 ∨ x = a 5 ∨ x = a 6 ∨ x = a 8 ∨ x = a 9) ∨ x = program - 8 ∨ x = data - 7
  have clearA (x : UInt64) (hx : A x) : Clear s arr 11 x := by
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
    · exact j.clear 0 (by decide)
    · exact j.clear 1 (by decide)
    · exact j.clear 5 (by decide)
    · exact j.clear 6 (by decide)
    · exact j.clear 8 (by decide)
    · exact j.clear 9 (by decide)
    · exact e78 ▸ dp.clear
    · exact dd.clear
  have two4 {x : UInt64} (c : Clear s arr 11 x) : Aside (a 0) x ∧ Aside (a 4) x := ⟨c 0 (by decide), c 4 (by decide)⟩
  have two0 {x : UInt64} (c : Clear s arr 11 x) : Aside (a 0) x ∧ Aside (a 10) x := ⟨c 0 (by decide), c 10 (by decide)⟩
  have four {x : UInt64} (c : Clear s arr 11 x) : ∀ y ∈ [a 5, a 7, a 3, a 0], Aside y x := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨c 5 (by decide), c 7 (by decide), c 3 (by decide), c 0 (by decide)⟩
  -- none of the accounts that the other calls are handed is the lot account
  have ne5 : a 5 ≠ a 10 := by
    intro h
    have z := checks.shareAcc.1
    change readPubkey s (a 5 + 40) = tokenProgram at z
    rw [h, own10s] at z
    exact absurd z (by decide)
  have ne0 : a 0 ≠ a 10 := lotOwn _ (by simp [a])
  have ne3 : a 3 ≠ a 10 := lotOwn _ (by simp [a])
  have ne7 : a 7 ≠ a 10 := lotOwn _ (by simp [a])
  have ne4 : a 4 ≠ a 10 := fun h => two h.symm
  have to10 := j.clear 10 (by decide)
  have handed4 : ∀ y ∈ [a 0, a 4], y ≠ a 10 ∧ Aside y (a 10) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨ne0, to10 0 (by decide)⟩, ⟨ne4, to10 4 (by decide)⟩⟩
  have handedT : ∀ y ∈ [a 5, a 7, a 3, a 0], y ≠ a 10 ∧ Aside y (a 10) := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨ne5, to10 5 (by decide)⟩, ⟨ne7, to10 7 (by decide)⟩, ⟨ne3, to10 3 (by decide)⟩, ⟨ne0, to10 0 (by decide)⟩⟩
  have kA : AddressesKept s A := fun m inv x hx => by
    rcases hx with h | h | h
    · exact keys m inv x h
    · exact dp.kept m inv x (h.trans e78.symm)
    · exact dd.kept m inv x h
  -- the request account
  have made := request_created (t := F) (ask := ask) (key := readPubkey s program) (A := A) (W := fun x => x = a 1)
    (user := a 0) (system := a 9) (request := a 4) (program := program) (fund := fd)
    (by have := rF.room; omega) spF w152
    (word Ask.user (a 0) (by member)) (word Ask.system (a 9) (by member)) (word Ask.request (a 4) (by member))
    (word Ask.program program (by member)) (word Ask.fund fd (by member))
    (in' 0 (by decide)) (in' 9 (by decide)) (in' 4 (by decide)) preg other (kA.of hdF)
    (Or.inl (by simp)) (Or.inr (Or.inl rfl)) (fun x h => two4 (h ▸ j.clear 1 (by decide))) (fun x m _ => two4 (clearA x m))
  rw [heldF, progF, d23] at made
  refine Runs.part made.1 fun x c1 e1 => ?_
  obtain ⟨r1, l1, k1⟩ := made.2 x c1 e1
  have hdc : c1.cpiHandler = s.cpiHandler := l1.handler.trans hdF
  have spc1 : c1.stackSp.toNat ≤ ask.toNat := Nat.le_trans r1.low spF
  have word1 (off v : UInt64) (l : off.toNat ≤ 144) (e : F.readU64 (ask + off) = v) : c1.readU64 (ask + off) = v := by
    have eo : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
    exact (r1.r64 (by omega) (by omega)).trans e
  have key1 (k : UInt64) (h : k.toNat < 11) (m : A (a k)) : readPubkey c1 (a k + 8) = readPubkey s (a k + 8) :=
    (l1.named (a k) m (in' k h)).trans (headerF k h)
  -- what the request account's orders leave of the lot account
  have held10 : c1.readU64 (a 10 + 72) = s.readU64 (a 10 + 72) := by
    have e : (a 10 + 72).toNat = (a 10).toNat + 72 := plus (by simp; omega)
    have aloneF : LeftAlone F (creation (a 9) (a 0) (a 4) (s.readU64 (a 4 + 72)) (redeemTarget s data) requestSize (readPubkey s program)) (a 10) :=
      fun c m i inv h b' h1' h2' h3' => by rw [hdF]; exact alone c (List.mem_append_left _ m) i inv h b' h1' h2' h3'
    have z := k1 (a 10) (in' 10 (by decide)) aloneF handed4
    have same : c1.readU64 (a 10 + 72) = F.readU64 (a 10 + 72) :=
      read64_same (by omega) fun y ly hy => z y (by omega) (by omega)
    have inF : F.readU64 (a 10 + 72) = T.readU64 (a 10 + 72) := keepF _ (by omega) (by omega)
    have inT : T.readU64 (a 10 + 72) = s.readU64 (a 10 + 72) :=
      (xT.r64 (by omega) (by omega)).trans (uU.r64 (by omega) (by omega))
    exact same.trans (inF.trans inT)
  have prog1 : readPubkey c1 program = readPubkey s program := by
    have h := l1.named (program - 8) (Or.inr (Or.inl rfl)) preg
    rw [UInt64.sub_add_cancel] at h
    exact h.trans progF
  have pool1 : readPubkey c1 (a 1 + 40) = readPubkey s program := by
    have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
    have inT : readPubkey T (a 1 + 40) = readPubkey s program :=
      (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans ((uU.key (by omega) (by omega)).trans isPool.1)
    have inF : readPubkey F (a 1 + 40) = readPubkey s program := (keyF _ (by omega) (by omega)).trans inT
    have kp := l1.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdF) inF
    exact (kp.owner a1big.2).trans inF
  have epoch1 : c1.readU64 (a 1 + 88 + Pool.lockEpoch) = s.readU64 (a 1 + 88 + Pool.lockEpoch) := by
    have e : (a 1 + 88 + Pool.lockEpoch).toNat = (a 1).toNat + 600 := by
      have z : (a 1 + 88 + Pool.lockEpoch).toNat = (a 1 + 88).toNat + 512 := plus (by rw [p88]; change _ + 512 < _; omega)
      omega
    have inT : T.readU64 (a 1 + 88 + Pool.lockEpoch) = s.readU64 (a 1 + 88 + Pool.lockEpoch) :=
      (xT.r64 (by omega) (by omega)).trans (uU.r64 (by omega) (by omega))
    have inF : F.readU64 (a 1 + 88 + Pool.lockEpoch) = T.readU64 (a 1 + 88 + Pool.lockEpoch) := keepF _ (by omega) (by omega)
    have own : readPubkey F (a 1 + 40) = readPubkey s program := by
      have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
      exact (keyF _ (by omega) (by omega)).trans
        ((key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans ((uU.key (by omega) (by omega)).trans isPool.1))
    have kp := l1.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdF) own
    exact (kp.word a1big.2 (by decide)).trans (inF.trans inT)
  -- the lot account
  have beside10 (k : UInt64) (h : k.toNat < 11) : Beside c1 (a k) (a 10) := by
    refine ⟨in' k h, ?_⟩
    rcases j.apart k 10 h (by decide) with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have r1room := r1.room; have rFroom := rF.room
  have lot := lot_reserved (ask := ask) (lot := a 10) (fund := lotTarget s data) (user := a 0) (system := a 9) (pool := a 1) (program := program)
    (bump := bump) (t := c1) (key := readPubkey s program) (A := A) (W := fun x => x = a 1)
    (by omega) spc1 w152
    (word1 Ask.user (a 0) (by decide) (word _ _ (by member))) (word1 Ask.system (a 9) (by decide) (word _ _ (by member)))
    (word1 Ask.program program (by decide) (word _ _ (by member))) (word1 Ask.pool (a 1) (by decide) (word _ _ (by member)))
    (in' 0 (by decide)) (in' 9 (by decide)) (in' 10 (by decide)) preg (beside10 1 (by decide)) (beside10 0 (by decide))
    (by
      rw [key1 9 (by decide) (Or.inl (by simp))]
      change readPubkey s (s.readU64 (arr + 8 * 9) + 8) ≠ _
      rw [csys]; exact fun h => sys h.symm)
    (kA.of hdc) (Or.inl (by simp)) (Or.inr (Or.inl rfl)) (Or.inl (by simp)) (Or.inl (by simp))
    (fun x h => two0 (h ▸ j.clear 1 (by decide))) (fun x m _ => two0 (clearA x m))
  have nonce1 : c1.readU64 (ask + Ask.nonce) = (s.readU32 (data + 22)).toUInt64 :=
    word1 Ask.nonce _ (by decide) (word _ _ (by member))
  have number1 : c1.readU32 (ask + Ask.lot) = s.readU32 (data + 18) := by
    rw [half, word1 Ask.lot (s.readU32 (data + 18)).toUInt64 (by decide) (word _ _ (by member))]; simp
  rw [held10, prog1, number1, epoch1, nonce1, key1 1 (by decide) (Or.inl (by simp)), key1 0 (by decide) (Or.inl (by simp))] at lot
  refine Runs.part lot.1 fun y v e2 => ?_
  obtain ⟨c2, r2, l2, -, wl, hdv, rec⟩ := lot.2 y v e2
  have hd2 : c2.cpiHandler = s.cpiHandler := l2.handler.trans hdc
  have hdV : v.cpiHandler = s.cpiHandler := hdv.trans hd2
  have e88 : (a 10 + 88).toNat = (a 10).toNat + 88 := plus (by simp; omega)
  have r2v : Ran (832 + 712 + 712) s v := (((rF.trans r1).trans r2).wrote wl (by omega))
  refine .next fun sh1 c0 k30 => ?_
  obtain ⟨e30, z30⟩ := load64_ok.mp k30
  rw [z30]
  have d30 : sh1 = amount := by
    have ed : (data - 7 + 8).toNat = (data - 7).toNat + 8 := plus (by simp; omega)
    have dk : readPubkey v (data - 7 + 8) = readPubkey s (data - 7 + 8) := by
      have far : (data - 7).toNat + 40 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
          (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (data - 7).toNat + 8 := by
        have y : (data - 7).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (data - 7).toNat := dd.apart 1 (by decide)
        generalize (data - 7).toNat = d7 at y d8 ⊢
        omega
      have far2 : (data - 7 + 8).toNat + 32 ≤ ask.toNat + 112 ∨ ask.toNat + 120 ≤ (data - 7 + 8).toNat := by
        right; generalize (data - 7).toNat = d7 at ed d8; omega
      have toT : readPubkey T (data - 7 + 8) = readPubkey s (data - 7 + 8) :=
        (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans
          (uU.key (by generalize (data - 7).toNat = d7 at ed d8; omega) (by generalize (data - 7).toNat = d7 at ed d8; omega))
      have to1 : readPubkey c1 (data - 7 + 8) = readPubkey s (data - 7 + 8) :=
        (l1.named (data - 7) (Or.inr (Or.inr rfl)) dd.region).trans ((keyF _ far2 (by
          generalize (data - 7).toNat = d7 at ed d8; omega)).trans toT)
      have to2 : readPubkey c2 (data - 7 + 8) = readPubkey s (data - 7 + 8) :=
        (l2.named (data - 7) (Or.inr (Or.inr rfl)) dd.region).trans to1
      have off : (data - 7 + 8).toNat + 32 ≤ (a 10 + 88).toNat ∨ (a 10 + 88).toNat + 96 ≤ (data - 7 + 8).toNat := by
        have y : (data - 7).toNat + extent ≤ (a 10).toNat ∨ (a 10).toNat + extent ≤ (data - 7).toNat := dd.apart 10 (by decide)
        generalize (data - 7).toNat = d7 at y ed d8
        omega
      exact (key_same (by generalize (data - 7).toNat = d7 at ed d8; omega) fun y ly hy => wl.mem y (by omega)).trans to2
    exact e30.trans (data_same dk).1
  rw [d30]
  refine next_arr j r2v (j := 8) (by decide) <| next_arr j r2v (j := 5) (by decide) <| next_arr j r2v (j := 7) (by decide) <|
    next_arr j r2v (j := 3) (by decide) <| next_arr j r2v (j := 0) (by decide) ?_
  have vlow := r2v.low; have vroom := r2v.room
  have moved := token_runs (token := a 8) (source := a 5) (mint := a 7) (dest := a 3) (authority := a 0) (amount := amount) (s := v)
    (M := fun _ => True) (by omega) (by omega) ⟨in' 5 (by decide), in' 7 (by decide), in' 3 (by decide), in' 0 (by decide)⟩ (fun _ _ => trivial)
  rw [show (fun (m : UInt64 → UInt8) (inv : CpiInvocation) => Asks ⟨a 8, a 5, a 7, a 3, a 0, amount⟩ m inv ∧ True) =
    Asks ⟨a 8, a 5, a 7, a 3, a 0, amount⟩ from by funext m inv; exact propext (and_iff_left trivial)] at moved
  refine Runs.part (l := []) moved.1 fun z c3 e3 => ?_
  obtain ⟨r3, l3, k3⟩ := moved.2 z c3 e3
  have hd3 : c3.cpiHandler = v.cpiHandler := moved.1.handler e3
  refine ⟨.quiet (quiet _ _), fun zz f ef => ?_⟩
  -- the header of an account is not inside the data of the lot account
  have past (k : UInt64) (h : k.toNat < 11) : readPubkey v (a k + 8) = readPubkey c2 (a k + 8) := by
    have ak := big k h
    have e : (a k + 8).toNat = (a k).toNat + 8 := plus (by simp; omega)
    have far : (a k).toNat + 40 ≤ (a 10 + 88).toNat ∨ (a 10 + 88).toNat + 96 ≤ (a k).toNat + 8 := by
      rcases j.apart k 10 h (by decide) with x | x | x
      · change a k = a 10 at x
        rw [x]; omega
      · change (a k).toNat + extent ≤ (a 10).toNat at x
        omega
      · change (a 10).toNat + extent ≤ (a k).toNat at x
        omega
    exact key_same (by omega) fun y ly hy => wl.mem y (by omega)
  have keyv (k : UInt64) (h : k.toNat < 11) (m : A (a k)) : readPubkey v (a k + 8) = readPubkey s (a k + 8) :=
    (past k h).trans ((l2.named (a k) m (in' k h)).trans (key1 k h m))
  have l12 := l3 hd3 (readPubkey s program) A (fun x => x = a 1) (near (in' 8 (by decide)) (by omega)).1
    (by
      rw [keyv 8 (by decide) (Or.inl (by simp))]
      change readPubkey s (s.readU64 (arr + 8 * 8) + 8) ≠ _
      rw [show readPubkey s (s.readU64 (arr + 8 * 8) + 8) = tokenProgram from checks.token]
      exact fun h => ids.2 h.symm) (kA.of hdV) (fun x h => four (h ▸ j.clear 1 (by decide))) (fun x m _ => four (clearA x m))
  have word3 (off w' : UInt64) (l : off.toNat ≤ 144) (e : F.readU64 (ask + off) = w') : c3.readU64 (ask + off) = w' := by
    have eo : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
    have h1' : c1.readU64 (ask + off) = w' := word1 off w' l e
    have h2' : c2.readU64 (ask + off) = w' := (r2.r64 (by omega) (by omega)).trans h1'
    have hv : v.readU64 (ask + off) = w' := (wl.r64 (by omega) (by omega)).trans h2'
    have vsp : v.stackSp.toNat ≤ ask.toNat := by rw [wl.sp]; exact Nat.le_trans r2.low spc1
    exact (r3.r64 (by omega) (by omega)).trans hv
  have preq : c3.readU64 (ask + Ask.request) = a 4 := word3 _ _ (by decide) (word Ask.request (a 4) (by member))
  have ppool : c3.readU64 (ask + Ask.pool) = a 1 := word3 _ _ (by decide) (word Ask.pool (a 1) (by member))
  have puser : c3.readU64 ask = a 0 := by
    have h := word3 Ask.user (a 0) (by decide) (word Ask.user (a 0) (by member))
    rwa [show ask + Ask.user = ask from UInt64.add_zero ask] at h
  have pquote : c3.readU64 (ask + Ask.quoteAcc) = a 6 := word3 _ _ (by decide) (word Ask.quoteAcc (a 6) (by member))
  have pshare : c3.readU64 (ask + Ask.shareAcc) = a 5 := word3 _ _ (by decide) (word Ask.shareAcc (a 5) (by member))
  have beside (k : UInt64) (h : k.toNat < 11) : Beside c3 (a k) (a 4) := by
    refine ⟨in' k h, ?_⟩
    rcases j.apart k 4 h (by decide) with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  obtain ⟨rq', wr⟩ := written ef (by omega) (by rw [preq]; exact in' 4 (by decide)) (by rw [ppool, preq]; exact beside 1 (by decide))
    (by rw [puser, preq]; exact beside 0 (by decide)) (by rw [pquote, preq]; exact beside 6 (by decide))
    (by rw [pshare, preq]; exact beside 5 (by decide))
  have key3 (k : UInt64) (h : k.toNat < 11) (m : A (a k)) : readPubkey c3 (a k + 8) = readPubkey s (a k + 8) :=
    (l12.named (a k) m (in' k h)).trans (keyv k h m)
  rw [preq, ppool, puser, pquote, pshare, key3 1 (by decide) (Or.inl (by simp)), key3 0 (by decide) (Or.inl (by simp)),
    key3 6 (by decide) (Or.inl (by simp)), key3 5 (by decide) (Or.inl (by simp))] at rq'
  rw [preq] at wr
  rw [word3 Ask.bump b (by decide) (word Ask.bump b (by member)),
    word3 Ask.kind kindRedemption (by decide) (word Ask.kind kindRedemption (by member)),
    word3 Ask.flags fl (by decide) (word Ask.flags fl (by member)),
    show c3.readU32 (ask + Ask.nonce) = s.readU32 (data + 22) by
      rw [half, word3 Ask.nonce (s.readU32 (data + 22)).toUInt64 (by decide) (word _ _ (by member))]; simp,
    show c3.readU32 (ask + Ask.lot) = s.readU32 (data + 18) by
      rw [half, word3 Ask.lot (s.readU32 (data + 18)).toUInt64 (by decide) (word _ _ (by member))]; simp,
    word3 Ask.amount (s.readU64 (data + 1)) (by decide) (word _ _ (by member)),
    word3 Ask.minOut (s.readU64 (data + 9)) (by decide) (word _ _ (by member)),
    word3 Ask.maxForfeit (s.readU64 (data + 26)) (by decide) (word _ _ (by member)),
    show kindRedemption.toUInt8 = 1 from rfl] at rq'
  -- the counter of the pool stays as `raise` left it
  have a1v : readPubkey v (a 1 + 40) = readPubkey s program := by
    have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
    have kp := l2.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdc) pool1
    exact (key_same (by omega) fun y ly hy => wl.mem y (by omega)).trans ((kp.owner a1big.2).trans pool1)
  have counter : f.readU64 (a 1 + 88 + Pool.pendingRedeemShares) = T.readU64 (a 1 + 88 + Pool.pendingRedeemShares) := by
    have own : readPubkey F (a 1 + 40) = readPubkey s program := by
      have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
      exact (keyF _ (by omega) (by omega)).trans
        ((key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans ((uU.key (by omega) (by omega)).trans isPool.1))
    have inF : F.readU64 (a 1 + 88 + Pool.pendingRedeemShares) = T.readU64 (a 1 + 88 + Pool.pendingRedeemShares) :=
      keepF _ (by omega) (by omega)
    have p1 := (l1.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdF) own).word a1big.2 (o := Pool.pendingRedeemShares) (by decide)
    have p2 := (l2.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdc) pool1).word a1big.2 (o := Pool.pendingRedeemShares) (by decide)
    have pv : v.readU64 (a 1 + 88 + Pool.pendingRedeemShares) = c2.readU64 (a 1 + 88 + Pool.pendingRedeemShares) :=
      wl.r64 (by omega) (by omega)
    have p3 := (l12.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdV) a1v).word a1big.2 (o := Pool.pendingRedeemShares) (by decide)
    have far : (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (a 4 + 88).toNat ∨
        (a 4 + 88).toNat + 208 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat := by
      have e : (a 4 + 88).toNat = (a 4).toNat + 88 := plus (by simp; omega)
      omega
    exact (wr.r64 far (by omega)).trans (p3.trans (pv.trans (p2.trans (p1.trans inF))))
  refine ⟨⟨checks, ⟨len4, key4⟩, ?_, b.toUInt8, rq'⟩, ⟨len10s, own10s⟩, bump, ?_⟩
  · change (f.readU64 (a 1 + 88 + Pool.pendingRedeemShares)).toNat = _
    rw [counter, eT, SvmState.readU64_writeU64_same]
    exact fits
  · refine rec.same (by omega) fun y ly hy => ?_
    have aloneV : LeftAlone v [Asks ⟨a 8, a 5, a 7, a 3, a 0, amount⟩] (a 10) :=
      fun c m i inv h b' h1' h2' h3' => by rw [hdV]; exact alone c (List.mem_append_right _ m) i inv h b' h1' h2' h3'
    have kept3 := k3 hd3 (a 10) (in' 10 (by decide)) aloneV handedT y (by omega) (by omega)
    have e4' : (a 4 + 88).toNat = (a 4).toNat + 88 := plus (by simp; omega)
    exact (wr.mem y (by omega)).trans kept3

end PerpUpG0003.LpRequests
