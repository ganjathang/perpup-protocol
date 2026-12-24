/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `SettleLocked`: the payment of the current cohort of locked shares is moved out of the pool's capital into the pool's
  release escrow and recorded for its epoch, once.
-/
import PerpUpG0003.LpRedeemLot

namespace PerpUpG0003.LpRequests

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpCreate PerpUpG0003.LpPool PerpUpG0003.LpFees PerpUpG0003.Wrapper

instance (a b : UInt64) : Silent (checkSettleAccounts a b) := by silent [checkSettleAccounts]
instance (a b c : UInt64) : Silent (checkEpochEnd a b c) := by silent [checkEpochEnd, epochEndSeeds, canonicalBump, absent, systemKey, keyAt]
instance (a : UInt64) : Reads (cohortPayment a) := by only_reads [cohortPayment]
instance (a : UInt64) : Silent (cohortPayment a) := by silent [cohortPayment]

/-- What `checkSettleAccounts` has established: `a i` is the account at position `i` of the instruction. The signer is
    anyone: no field of the pool or of a request is compared with account 0. -/
structure Settler (s : SvmState) (program : UInt64) (a : UInt64 → UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  pool : IsPool s (a 1) program
  shareMint : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  quote : readPubkey s (a 10 + 8) = quoteMint
  token : readPubkey s (a 11 + 8) = tokenProgram
  market : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  portfolio : readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.portfolio)
  core : readPubkey s (a 12 + 8) = coreProgram
  /-- Account 14, into which the money goes, is the release escrow that the pool records. -/
  escrow : readPubkey s (a 14 + 8) = readPubkey s (a 1 + 88 + Pool.releaseEscrow)
  system : readPubkey s (a 16 + 8) = ⟨0, 0, 0, 0⟩

theorem settler_ok {arr program p : UInt64} {s t : SvmState} (h : checkSettleAccounts arr program s = .ok p t) (i : Input s arr 17)
    (room : 4096 ≤ s.stackSp.toNat) :
    p = s.readU64 (arr + 8 * 1) + 88 ∧ Uses 368 s t ∧ Settler s program (fun j => s.readU64 (arr + 8 * j)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 17) : Near s (s.readU64 (arr + 8 * k)) ∧ Near s (s.readU64 (arr + 8 * k) + 88) := near (i.acc k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  steps [checkSettleAccounts, acc_ok, signed_ok, keyAt] at h
  obtain ⟨signed, _, _, w1, _, _, bw, _, _, w2, _, _, w3, _, _, pl, _, _, bb, _, _, key, _, _, sys, rfl, rfl⟩ := h
  have e1 := writes_ok w1
  rw [e1] at bw
  have e2 := block_writable bw
  rw [e2] at w2
  have e3 := writes_ok w2
  rw [e3] at w3
  have e4 := writes_ok w3
  rw [e4] at pl
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  have b1 := b.keep u1.ran
  obtain ⟨u2, share, quote, token, market, portfolio, core⟩ := bindings_ok bb b1 (by have := u1.room; omega)
  have u := u1.trans u2
  have at1 (j : UInt64) (l : j.toNat < 17) := i.same u1.ran j l
  have at2 (j : UInt64) (l : j.toNat < 17) := i.same u.ran j l
  obtain ⟨escrow, ek⟩ := key_ok.mp key
  rw [ek] at sys
  have sysKey : ∀ x, Reads (requireSystem x) := fun x => by only_reads [requireSystem, systemKey, keyIs]
  have system := sys
  simp only [requireSystem, systemKey, bind_ok, is_ok, require_ok] at system
  obtain ⟨_, _, ⟨rfl, -⟩, zero, -⟩ := system
  obtain rfl := reads sys
  have ut : Uses (184 + 184) s t := by assumption
  rw [shift, show Blk.shareMint + 1 = (2 : UInt64) by decide, at1 2 (by decide), u1.name (in' 2 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at share
  rw [shift, show Blk.quote + 1 = (10 : UInt64) by decide, at1 10 (by decide), u1.name (in' 10 (by decide)).1 (by decide)] at quote
  rw [shift, show Blk.token + 1 = (11 : UInt64) by decide, at1 11 (by decide), u1.name (in' 11 (by decide)).1 (by decide)] at token
  rw [shift, show Blk.market + 1 = (3 : UInt64) by decide, at1 3 (by decide), u1.name (in' 3 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at market
  rw [shift, show Blk.portfolio + 1 = (4 : UInt64) by decide, at1 4 (by decide), u1.name (in' 4 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at portfolio
  rw [shift, show Blk.core + 1 = (12 : UInt64) by decide, at1 12 (by decide), u1.name (in' 12 (by decide)).1 (by decide)] at core
  rw [at2 14 (by decide), u.name (in' 14 (by decide)).1 (by decide), u.name (in' 1 (by decide)).2 (by decide)] at escrow
  have zero' : readPubkey t (t.readU64 (arr + 8 * 16) + 8) = ⟨0, 0, 0, 0⟩ := of_decide_eq_true zero
  rw [at2 16 (by decide), u.name (in' 16 (by decide)).1 (by decide)] at zero'
  exact ⟨rfl, ut, signed, isPool, share, quote, token, market, portfolio, core, escrow, zero'⟩

/-- **The epoch is not settled yet.** The check touches the stack alone, and what it lets pass is an epoch whose record
    address holds nothing and belongs to no program. -/
theorem epoch_free {arr p program : UInt64} {bump : UInt8} {t t' : SvmState} {n : Nat} (h : checkEpochEnd arr p program t = .ok bump t')
    (i : Input t arr n) (big : 15 < n) (room : 232 ≤ t.stackSp.toNat) :
    Uses 232 t t' ∧ t.readU64 (t.readU64 (arr + 8 * 15) + 80) = 0 ∧ readPubkey t (t.readU64 (arr + 8 * 15) + 40) = ⟨0, 0, 0, 0⟩ := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : t.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have a : Account (t.readU64 (arr + 8 * 15)) := i.acc 15 (by simpa using big)
  steps [checkEpochEnd, acc_ok, keyAt, epochEndSeeds, canonicalBump] at h
  obtain ⟨b, v0, al, x1, v1, ⟨x2, v2, h1, h2⟩, x3, v3, ⟨x4, v4, find, -, -, -, hu⟩, x5, v5, free, rfl, -, rfl⟩ := h
  subst v3
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have pw : b.toNat + 232 < 2 ^ 64 := by omega
  have w1 : Wrote b.toNat 232 v0 (v0.writeU64 (b + 208) (v0.readU64 (p + Pool.lockEpoch))) := in64 (by decide) pw
  have wr : Wrote b.toNat 232 v0 v4 :=
    ((w1.also (start_wrote h1 (by decide) pw)).also (part_in h2 (by decide) pw)).also (find_wrote find (by decide) pw)
  have use : Uses 232 t v4 := by
    have c := us.wrote wr (by omega)
    rwa [n] at c
  have slot : v0.readU64 (arr + 8 * 15) = t.readU64 (arr + 8 * 15) := (i.same us.ran 15 (by simpa using big))
  rw [slot] at free
  obtain ⟨rfl, len, owner⟩ := absent_ok free
  have a1 := a.1; have a2 := a.2
  generalize t.readU64 (arr + 8 * 15) = x at a1 a2 len owner ⊢
  have e80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  exact ⟨use, (use.r64 (by omega) (by omega)).symm.trans len, (use.key (by omega) (by omega)).symm.trans owner⟩

/-- **The cohort's payment.** It is the locked shares' part of the equity, their part of the pending profit rounds to
    zero, and the payment is at most what is free. -/
theorem cohort_ok {v pay : UInt64} {s t : SvmState} (h : cohortPayment v s = .ok pay t) :
    t = s ∧ pay = shareOf (s.readU64 (v + Val.locked)) (s.readU64 (v + Val.equity)) (s.readU64 (v + Val.total)) ∧
      shareOf (s.readU64 (v + Val.locked)) (s.readU64 (v + Val.profit)) (s.readU64 (v + Val.total)) = 0 ∧
      pay ≤ s.readU64 (v + Val.available) := by
  refine ⟨reads h, ?_⟩
  steps [cohortPayment] at h
  obtain ⟨zero, least, rfl, -⟩ := h
  exact ⟨rfl, by simpa using zero, of_decide_eq_true least⟩

/-- The writes into the record of a settled epoch, as `writeEpochEnd` makes them after it has created the account. -/
def endTail (p e epoch pay : UInt64) : SolanaM Unit := do
  storeU64 e 0 epochEndMagic
  storeU64 e End.epoch epoch
  storeU64 e End.shares (← loadU64 p Pool.lockedShares)
  storeU64 e End.payment pay

instance (p e q r : UInt64) : Silent (endTail p e q r) := by silent [endTail]

/-- The record of a settled epoch, at `d`, the data of its account: the epoch, how many shares were locked in it, and
    what was paid for them. -/
structure EndWritten (v : SvmState) (d epoch shares payment : UInt64) : Prop where
  magic : v.readU64 d = epochEndMagic
  epoch_ : v.readU64 (d + End.epoch) = epoch
  shares_ : v.readU64 (d + End.shares) = shares
  payment_ : v.readU64 (d + End.payment) = payment

theorem end_written {p e epoch pay : UInt64} {u : Unit} {t v : SvmState} (h : endTail p (e + 88) epoch pay t = .ok u v)
    (a : Account e) (pa : Account (p - 88)) (_low : ACC_MEM_LO.toNat + 88 ≤ p.toNat)
    (apart : e.toNat + extent ≤ (p - 88).toNat ∨ (p - 88).toNat + extent ≤ e.toNat) :
    EndWritten v (e + 88) epoch (t.readU64 (p + Pool.lockedShares)) pay ∧ Wrote (e + 88).toNat 32 t v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have r88 : (e + 88).toNat = e.toNat + 88 := plus (by simp; omega)
  have p1 := pa.1; have p2 := pa.2
  have pw : p.toNat = (p - 88).toNat + 88 := by
    have h : (p - 88 + 88).toNat = (p - 88).toNat + 88 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have eL : (p + Pool.lockedShares).toNat = p.toNat + 504 := plus (by change _ + 504 < _; omega)
  generalize ed : e + 88 = d at h r88 ⊢
  have rb (o : UInt64) (l : o.toNat ≤ 24) : (d + o).toNat = d.toNat + o.toNat := plus (by omega)
  have q8 : (d + End.epoch).toNat = d.toNat + 8 := rb End.epoch (by decide)
  have q16 : (d + End.shares).toNat = d.toNat + 16 := rb End.shares (by decide)
  have q24 : (d + End.payment).toNat = d.toNat + 24 := rb End.payment (by decide)
  unfold endTail at h
  obtain ⟨_, s1, k, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp k
  try rw [UInt64.add_zero] at h
  have w1 : Wrote d.toNat 8 t (t.writeU64 d epochEndMagic) := wrote64 t (by omega)
  have m1 : (t.writeU64 d epochEndMagic).readU64 d = epochEndMagic := SvmState.readU64_writeU64_same ..
  generalize t.writeU64 d epochEndMagic = s1 at h w1 m1
  obtain ⟨_, s2, k, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp k
  have w2 := wrote64 s1 (p := d + End.epoch) (v := epoch) (by omega)
  rw [q8] at w2
  have m2 : (s1.writeU64 (d + End.epoch) epoch).readU64 (d + End.epoch) = epoch := SvmState.readU64_writeU64_same ..
  generalize s1.writeU64 (d + End.epoch) epoch = s2 at h w2 m2
  have f2 : Wrote d.toNat 32 t s2 := (w1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))
  obtain ⟨x, u1, k, h⟩ := bind_ok.mp h
  obtain ⟨rfl, -⟩ := load64_ok.mp k
  obtain rfl := (load64_ok.mp k).2
  have held : u1.readU64 (p + Pool.lockedShares) = t.readU64 (p + Pool.lockedShares) := by
    have : extent = 10328 := rfl
    exact f2.r64 (by omega) (by omega)
  rw [held] at h
  obtain ⟨_, s3, k, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp k
  have w3 := wrote64 u1 (p := d + End.shares) (v := t.readU64 (p + Pool.lockedShares)) (by omega)
  rw [q16] at w3
  have m3 : (u1.writeU64 (d + End.shares) (t.readU64 (p + Pool.lockedShares))).readU64 (d + End.shares) = t.readU64 (p + Pool.lockedShares) :=
    SvmState.readU64_writeU64_same ..
  generalize u1.writeU64 (d + End.shares) (t.readU64 (p + Pool.lockedShares)) = s3 at h w3 m3
  obtain rfl := store64_ok.mp h
  have w4 := wrote64 s3 (p := d + End.payment) (v := pay) (by omega)
  rw [q24] at w4
  have m4 : (s3.writeU64 (d + End.payment) pay).readU64 (d + End.payment) = pay := SvmState.readU64_writeU64_same ..
  generalize s3.writeU64 (d + End.payment) pay = v at w4 m4 ⊢
  have all : Wrote d.toNat 32 t v := (f2.also (w3.wide (by omega) (by omega))).also (w4.wide (by omega) (by omega))
  have g4 : Wrote (d.toNat + 24) 8 s3 v := w4
  have g3 : Wrote (d.toNat + 16) 16 u1 v := (w3.wide (a := d.toNat + 16) (n := 16) (by omega) (by omega)).also (g4.wide (by omega) (by omega))
  have g2 : Wrote (d.toNat + 8) 24 s1 v := (w2.wide (a := d.toNat + 8) (n := 24) (by omega) (by omega)).also (g3.wide (by omega) (by omega))
  refine ⟨⟨?_, ?_, ?_, m4⟩, all⟩
  · exact (g2.r64 (p := d) (Or.inl (by omega)) (by omega)).trans m1
  · exact (g3.r64 (p := d + End.epoch) (Or.inl (by omega)) (by omega)).trans m2
  · exact (g4.r64 (p := d + End.shares) (Or.inl (by omega)) (by omega)).trans m3

/-- **The record of the settled epoch.** The orders that create its account, then the record. The shares that it names
    are the pool's locked shares. -/
theorem end_created {arr program fund pay : UInt64} {bump : UInt8} {t : SvmState} {key : Pubkey} {A W : UInt64 → Prop} {n : Nat}
    (i : Input t arr n) (big : 16 < n) (room : 712 ≤ t.stackSp.toNat)
    (own : Account (program - 8)) (other : readPubkey t (t.readU64 (arr + 8 * 16) + 8) ≠ key) (keys : AddressesKept t A)
    (asys : A (t.readU64 (arr + 8 * 16))) (aown : A (program - 8))
    (sh : Shields t key (t.readU64 (arr + 8 * 1))) (mine : readPubkey t (t.readU64 (arr + 8 * 1) + 40) = key)
    (wpool : W (t.readU64 (arr + 8 * 1)))
    (apart : (t.readU64 (arr + 8 * 15)).toNat + extent ≤ (t.readU64 (arr + 8 * 1)).toNat ∨
      (t.readU64 (arr + 8 * 1)).toNat + extent ≤ (t.readU64 (arr + 8 * 15)).toNat)
    (wide : ∀ x, W x → Aside (t.readU64 (arr + 8 * 0)) x ∧ Aside (t.readU64 (arr + 8 * 15)) x)
    (named : ∀ x, A x → Account x → Aside (t.readU64 (arr + 8 * 0)) x ∧ Aside (t.readU64 (arr + 8 * 15)) x) :
    let a := fun j : UInt64 => t.readU64 (arr + 8 * j)
    Runs (creation (a 16) (a 0) (a 15) (t.readU64 (a 15 + 72)) fund epochEndSize (readPubkey t program))
      (fun v => ∃ c, Ran 712 t c ∧ Leaves t c key A W ∧ Spares t [a 0, a 15] c (creation (a 16) (a 0) (a 15) (t.readU64 (a 15 + 72)) fund epochEndSize (readPubkey t program)) ∧
        Wrote (a 15 + 88).toNat 32 c v ∧ v.cpiHandler = c.cpiHandler ∧
        EndWritten v (a 15 + 88) (t.readU64 (a 1 + 88 + Pool.lockEpoch)) (t.readU64 (a 1 + 88 + Pool.lockedShares)) pay)
      (writeEpochEnd arr program bump fund pay) t := by
  intro a
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : t.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have o1 := own.1; have o2 := own.2
  have pw : program.toNat = (program - 8).toNat + 8 := by
    have h : (program - 8 + 8).toNat = (program - 8).toNat + 8 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have in' (j : UInt64) (l : j.toNat < 17) : Account (a j) := i.acc j (by omega)
  unfold writeEpochEnd dataAt keyAt epochEndSeeds recordSigner
  simp only [bind_next, pure_bind]
  refine .next fun b v0 al' => .next fun x1 v1 h1' => .next fun x2 v2 h2' => .next fun x3 v3 h3 => .next fun x4 v4 h4 => .next fun x5 v5 h5 =>
    .next fun x6 v6 h6 => .next fun x7 v7 h7 => .next fun x8 v8 h8 => .next fun x9 v9 h9 => .next fun x10 v10 h10 => .next fun x11 v11 h11 =>
    .next fun x12 v12 h12 => .next fun x13 v13 h13 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al' (by decide) (by change 232 ≤ _; omega)
  have n232 : recordBlock.toNat = 232 := rfl
  have bw : b.toNat + 232 < 2 ^ 64 := by omega
  obtain ⟨c1, rfl⟩ := acc_ok.mp h1'
  obtain ⟨c2, rfl⟩ := acc_ok.mp h2'
  obtain ⟨c3, rfl⟩ := load64_ok.mp h3
  obtain ⟨c4, rfl⟩ := acc_ok.mp h4
  obtain rfl := store64_ok.mp h5
  have w5 : Wrote b.toNat 232 v4 (v4.writeU64 (b + 208) x3) := in64 (by decide) bw
  have w6 := w5.also (start_wrote h6 (by decide) bw)
  have w7 := w6.also (part_in h7 (by decide) bw)
  obtain rfl := store8_ok.mp h8
  have w8 := w7.also (in8 (p := b) (o := 4) (v := bump) (s := v7) (by decide) bw)
  have w9 := w8.also (part_in h9 (by decide) bw)
  obtain rfl := store64_ok.mp h10
  obtain rfl := store64_ok.mp h11
  have w11 : Wrote b.toNat 232 v4 ((v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1)) :=
    (w9.also (in64 (by decide) bw)).also (in64 (by decide) bw)
  have use : Uses 232 t ((v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1)) := by
    have z := us.wrote w11 (by omega)
    rwa [n232] at z
  have hs : ((v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1)).cpiHandler = t.cpiHandler := by
    show v9.cpiHandler = t.cpiHandler
    rw [handler_ok h9]
    show v7.cpiHandler = t.cpiHandler
    rw [handler_ok h7, handler_ok h6]
    show v4.cpiHandler = t.cpiHandler
    exact handler_ok al'
  generalize (v9.writeU64 (b + 160) (b + 32)).writeU64 (b + 168) (3 + 1) = v at use h12 h13 hs ⊢
  obtain ⟨c12, rfl⟩ := acc_ok.mp h12
  obtain ⟨c13, rfl⟩ := acc_ok.mp h13
  have slot (j : UInt64) (l : j.toNat < 17) : v13.readU64 (arr + 8 * j) = a j := i.same use.ran j (by omega)
  have slot0 (j : UInt64) (l : j.toNat < 17) : v4.readU64 (arr + 8 * j) = a j := i.same us.ran j (by omega)
  have s1 : x1 = a 1 := c1.trans (slot0 1 (by decide))
  have s15 : x2 = a 15 := c2.trans (slot0 15 (by decide))
  have s0' : x12 = a 0 := c12.trans (slot 0 (by decide))
  have s16 : x13 = a 16 := c13.trans (slot 16 (by decide))
  have pa := in' 1 (by decide); have ra := in' 15 (by decide); have ya := in' 16 (by decide)
  have p1 := pa.1; have p2 := pa.2
  have e88 : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
  have eE : (a 1 + 88 + Pool.lockEpoch).toNat = (a 1).toNat + 600 := by
    have z : (a 1 + 88 + Pool.lockEpoch).toNat = (a 1 + 88).toNat + 512 := plus (by rw [e88]; change _ + 512 < _; omega)
    omega
  have eL : (a 1 + 88 + Pool.lockedShares).toNat = (a 1).toNat + 592 := by
    have z : (a 1 + 88 + Pool.lockedShares).toNat = (a 1 + 88).toNat + 504 := plus (by rw [e88]; change _ + 504 < _; omega)
    omega
  have epoch_v : x3 = t.readU64 (a 1 + 88 + Pool.lockEpoch) := by
    rw [c3]
    show v4.readU64 (x1 + 88 + Pool.lockEpoch) = _
    rw [s1]
    exact us.r64 (by omega) (by omega)
  rw [s15, s0', s16, show AccountView.dataPtr x1 = a 1 + 88 by rw [s1]; rfl, epoch_v]
  have held : v13.readU64 (a 15 + 72) = t.readU64 (a 15 + 72) := by
    have := ra.1; have := ra.2
    have e72 : (a 15 + 72).toNat = (a 15).toNat + 72 := plus (by simp; omega)
    exact use.r64 (by omega) (by omega)
  have id : readPubkey v13 program = readPubkey t program := use.key (by omega) (by omega)
  have sk : readPubkey v13 (a 16 + 8) ≠ key := by
    have := ya.1; have := ya.2
    have e8 : (a 16 + 8).toNat = (a 16).toNat + 8 := plus (by simp; omega)
    rw [use.key (p := a 16 + 8) (by omega) (by omega)]; exact other
  have q := use.room; have q' := use.low
  have made := create_runs (payer := a 0) (system := a 16) (target := a 15) (program := program) (fund := fund) (size := epochEndSize)
    (seeds := b + 160) (s := v13) (W := W) (by omega) (by omega) ya (in' 0 (by decide)) ra own sk (keys.of hs) asys aown wide named
  rw [held, id] at made
  rw [← List.append_nil (creation _ _ _ _ _ _ _)]
  refine Runs.part made.1 fun z c ev => ?_
  obtain ⟨r, l, k⟩ := made.2 z c ev
  have all := use.ran.trans r
  have leaves : Leaves t c key A W := (Leaves.stack use hs (by omega)).trans l
  show Runs [] _ (endTail (a 1 + 88) (a 15 + 88) (t.readU64 (a 1 + 88 + Pool.lockEpoch)) pay) c
  refine ⟨.quiet (quiet _ _), fun y f ef => ?_⟩
  have p88 : a 1 + 88 - 88 = a 1 := UInt64.add_sub_cancel ..
  obtain ⟨rec, wr⟩ := end_written ef ra (by rw [p88]; exact pa) (by omega) (by rw [p88]; exact apart)
  have shares : c.readU64 (a 1 + 88 + Pool.lockedShares) = t.readU64 (a 1 + 88 + Pool.lockedShares) := by
    have kp := leaves.kept (a 1) pa wpool sh mine
    exact kp.word pa.2 (o := Pool.lockedShares) (by decide)
  rw [shares] at rec
  have spared : Spares t [a 0, a 15] c (creation (a 16) (a 0) (a 15) (t.readU64 (a 15 + 72)) fund epochEndSize (readPubkey t program)) := by
    intro x ax alone apart y p q''
    have far := ax.1
    have alone' : LeftAlone v13 (creation (a 16) (a 0) (a 15) (t.readU64 (a 15 + 72)) fund epochEndSize (readPubkey t program)) x :=
      fun c' m i' inv h' b' h1'' h2'' h3'' => by rw [hs]; exact alone c' m i' inv h' b' h1'' h2'' h3''
    exact (k x ax alone' apart y p q'').trans (use.mem y (by omega))
  exact ⟨c, ⟨all.mem, all.low, by have := all.room; omega⟩, leaves, by rw [List.append_nil]; exact spared, wr,
    handler_ok (m := endTail (a 1 + 88) (a 15 + 88) (t.readU64 (a 1 + 88 + Pool.lockEpoch)) pay) ef, rec⟩

/-- Everything `prepareSettlement` does before fee settlement: the claim of the pool in a resolved market, and in any
    other the age of the market's data and the valuation precondition. -/
def prepareStart (block : UInt64) : SolanaM Unit := do
  let market ← acc block Blk.market
  let status ← knownMarket market
  if status >= 2 then claimPool block
  else
    let clock ← stackAlloc 40
    SolanaM.require (status == 0) errWindDown
    readClock clock
    let m := AccountView.dataPtr market
    let code := settleCode status (← loadU64 clock 0) (← loadU64 m Mkt.lastOracleSlot) (← loadU64 m Mkt.maxStaleness)
    SolanaM.require (code == 0) code
    checkValuation block clock 0 false

/-- The fields of the pool that settling a cohort reads or sets, which fee settlement leaves alone. -/
def cohortFields : List UInt64 := [Pool.lockedShares, Pool.lockEpoch, Pool.settledUnpaid]

/-- **The market's state, then claim, evidence and fees.** The orders are the claim of the pool, in a resolved market
    only, and fee settlement. The pool's locked shares, lock epoch and settled unpaid amount stay. -/
theorem prepare_runs {block : UInt64} {s : SvmState} {key : Pubkey} {A : UInt64 → Prop} (b : Block s block) (room : 2048 ≤ s.stackSp.toNat)
    (own : readPubkey s (s.readU64 (block + 8 * Blk.pool) + 40) = key)
    (size : s.readU64 (s.readU64 (block + 8 * Blk.pool) + 80) = poolSize)
    (magic : s.readU64 (s.readU64 (block + 8 * Blk.pool) + 88) = poolMagic)
    (sh : Shields s key (s.readU64 (block + 8 * Blk.pool)))
    (keys : AddressesKept s A) (hasCore : A (s.readU64 (block + 8 * Blk.core)))
    (other : readPubkey s (s.readU64 (block + 8 * Blk.core) + 8) ≠ key)
    (poolClear : Clear s block 13 (s.readU64 (block + 8 * Blk.pool))) (named : ∀ x, A x → Account x → Clear s block 13 x)
    (accounts : ∀ x, A x → x = s.readU64 (block + 8 * Blk.pool) ∨ LpFees.Apart x (s.readU64 (block + 8 * Blk.pool))) :
    let P := fun i : UInt64 => s.readU64 (block + 8 * i)
    let v := after (prepareStart block) s
    Runs (claims block s ++ settleCalls P block v)
      (fun t => Ran 1752 s t ∧ Leaves s t key A (fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) ∧
        readPubkey t (P Blk.pool + 40) = key ∧
        ∀ o ∈ cohortFields, t.readU64 (P Blk.pool + 88 + o) = s.readU64 (P Blk.pool + 88 + o))
      (prepareSettlement block (P Blk.pool + 88)) s := by
  intro P v
  have dv : v = after (prepareStart block) s := rfl
  clear_value v
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have pa : Account (P Blk.pool) := b.acc _ (by decide)
  have pa1 := pa.1; have pa2 := pa.2
  have pw : (P Blk.pool + 88).toNat = (P Blk.pool).toNat + 88 := plus (by simp; omega)
  have field (t t' : SvmState) (o : UInt64) (m : o ∈ cohortFields)
      (same : ∀ x : UInt64, (P Blk.pool + 88 + o).toNat ≤ x.toNat → x.toNat < (P Blk.pool + 88 + o).toNat + 8 → t'.mem x = t.mem x) :
      t'.readU64 (P Blk.pool + 88 + o) = t.readU64 (P Blk.pool + 88 + o) := by
    have ol : o.toNat ≤ 700 := by
      simp only [cohortFields, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> decide
    have e : (P Blk.pool + 88 + o).toNat = (P Blk.pool).toNat + 88 + o.toNat := by rw [plus (by omega), pw]
    exact read64_same (by omega) same
  have inside (o : UInt64) (m : o ∈ cohortFields) (x : UInt64) (x1 : (P Blk.pool + 88 + o).toNat ≤ x.toNat)
      (x2 : x.toNat < (P Blk.pool + 88 + o).toNat + 8) :
      Inside (P Blk.pool) x ∧ ∀ f ∈ feeFields, x.toNat < (P Blk.pool + 88 + f.1).toNat ∨ (P Blk.pool + 88 + f.1).toNat + f.2 ≤ x.toNat := by
    have at' (o : UInt64) (l : o.toNat ≤ 700) : (P Blk.pool + 88 + o).toNat = (P Blk.pool).toNat + 88 + o.toNat := by
      rw [plus (by omega), pw]
    have om : o.toNat = 504 ∨ o.toNat = 512 ∨ o.toNat = 608 := by
      simp only [cohortFields, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> simp [Pool.lockedShares, Pool.lockEpoch, Pool.settledUnpaid]
    rw [at' o (by omega)] at x1 x2
    refine ⟨⟨by omega, by omega, by omega⟩, fun f fm => ?_⟩
    simp only [feeFields, List.mem_cons, List.not_mem_nil, or_false] at fm
    rcases fm with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [at' _ (by decide)] <;>
      simp only [Pool.bufferRecorded, Pool.feeCarry, Pool.treasuryAccrued, Pool.bufferReturned, Pool.bufferInconsistent, Pool.treasuryHeld, UInt64.reduceToNat] <;> omega
  -- fee settlement, from whatever state `t0` the claim or the valuation left
  have finish : ∀ t0 : SvmState, v = t0 → (∀ j : UInt64, j.toNat < 13 → t0.readU64 (block + 8 * j) = P j) →
      Ran 272 s t0 → Leaves s t0 key A (fun x => Clear s block 13 x) →
      Runs (settleCalls P block v) (fun t => Ran 1752 s t ∧ Leaves s t key A (fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) ∧
        readPubkey t (P Blk.pool + 40) = key ∧ ∀ o ∈ cohortFields, t.readU64 (P Blk.pool + 88 + o) = s.readU64 (P Blk.pool + 88 + o))
        (settleFees block (P Blk.pool + 88)) t0 := by
    intro t0 hv slots ran l
    have low := ran.low; have high := ran.room
    subst hv
    have pool0 : v.readU64 (block + 8 * Blk.pool) = P Blk.pool := slots _ (by decide)
    have coreSlot : v.readU64 (block + 8 * Blk.core) = P Blk.core := slots _ (by decide)
    have kp : Kept (P Blk.pool) s v := l.kept _ pa poolClear sh own
    have inBlock (x : UInt64) (c : Clear s block 13 x) : Clear v block 13 x := fun j lj => by rw [slots j lj]; exact c j lj
    have bv : Block v block := ⟨by omega, b.high, fun j lj => by rw [slots j lj]; exact b.acc j lj⟩
    have c80 : (P Blk.pool + 80).toNat = (P Blk.pool).toNat + 80 := plus (by simp; omega)
    have settle := settle_step (block := block) (v := v) (key := key) (A := A) (W := fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) bv (by omega)
      (by rw [pool0]; exact (kp.owner pa2).trans own)
      (by
        rw [pool0]
        exact (read64_same (s := s) (by omega) fun x x1 x2 => kp.mem x ⟨by omega, by omega, by omega⟩).trans size)
      (by
        have z := kp.word (o := 0) pa2 (by decide)
        rw [UInt64.add_zero] at z
        rw [pool0]; exact z.trans magic)
      (by rw [pool0]; exact sh.of l.handler) (keys.of l.handler)
      (by rw [coreSlot]; rw [show P Blk.core = s.readU64 (block + 8 * Blk.core) from rfl]; exact hasCore)
      (by
        rw [coreSlot, l.named _ (show A (P Blk.core) from hasCore) (b.acc _ (by decide))]; exact other)
      (by rw [pool0]; exact inBlock _ poolClear)
      (by rw [pool0]; exact accounts)
      (by rw [pool0]; exact fun _ h => h.1)
      (fun x h => inBlock x h.2) (fun x m ax => inBlock x (named x m ax))
    rw [settleCalls_congr (block := block) (v := v) (P := fun j => v.readU64 (block + 8 * j)) (Q := P) slots, pool0] at settle
    refine ⟨settle.1, fun x t e => ?_⟩
    obtain ⟨r3, l3, rest⟩ := settle.2 x t e
    have own_t : readPubkey t (P Blk.pool + 40) = key := by
      have c40 : (P Blk.pool + 40).toNat = (P Blk.pool).toNat + 40 := plus (by simp; omega)
      refine (key_same (by omega) fun c x1 x2 => rest c (show Inside (P Blk.pool) c from ⟨by omega, by omega, by omega⟩) fun f m => ?_).trans
        ((kp.owner pa2).trans own)
      have at' (o : UInt64) (l : o.toNat ≤ 700) : (P Blk.pool + 88 + o).toNat = (P Blk.pool).toNat + 88 + o.toNat := by
        rw [plus (by omega), pw]
      refine Or.inl ?_
      simp only [feeFields, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [at' _ (by decide)] <;> omega
    refine ⟨ran.trans r3, (l.weaken (V := fun x => LpFees.Apart x (P Blk.pool) ∧ Clear s block 13 x) fun _ h => h.2).trans l3, own_t, fun o m => ?_⟩
    · refine (field v t o m fun x x1 x2 => rest x (inside o m x x1 x2).1 (inside o m x x1 x2).2).trans ?_
      exact field s v o m fun x x1 x2 => kp.mem x (inside o m x x1 x2).1
  unfold prepareSettlement
  refine next_acc <| .next fun status s1 km => ?_
  have q : status = statusOf (s.readU64 (block + 8 * Blk.market)) s := by
    unfold statusOf; rw [km]
  obtain rfl := (reads km).symm
  have prefix_ {t' : SvmState} (e : (if status ≥ 2 then claimPool block else do
      let clock ← stackAlloc 40
      SolanaM.require (status == 0) errWindDown
      readClock clock
      let mk := s.readU64 (block + 8 * Blk.market)
      let code := settleCode status (← loadU64 clock 0) (← loadU64 (AccountView.dataPtr mk) Mkt.lastOracleSlot)
        (← loadU64 (AccountView.dataPtr mk) Mkt.maxStaleness)
      SolanaM.require (code == 0) code
      checkValuation block clock 0 false) s = .ok () t') : v = t' := by
    refine dv.trans (after_ok (a := ()) ?_)
    unfold prepareStart
    refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, km, ?_⟩⟩
    exact e
  by_cases st : status ≥ 2
  · rw [ite_eq_left st]
    have claim := claimPool_runs (key := key) (A := A) (W := fun x => Clear s block 13 x) b (by omega) keys other (fun _ c => c) named
    refine .part claim.1 fun x t0 e => ?_
    obtain ⟨r2, l2⟩ := claim.2 x t0 e
    have hv : v = t0 := prefix_ (by rw [ite_eq_left st]; exact e)
    have fin := finish t0 hv (fun j lj => b.same r2 lj) r2 l2
    rw [← List.append_nil (settleCalls P block v)]
    refine .part fin.1 fun x1 t1 e1 => ?_
    have post := fin.2 x1 t1 e1
    refine .next fun swept t2 m => ?_
    obtain rfl := (reads m).symm
    refine ⟨.quiet (quiet _ _), fun _ t3 h => ?_⟩
    obtain ⟨-, rfl⟩ := require_ok.mp h
    exact post
  · rw [ite_eq_right st]
    have nothing : claims block s = [] := by
      unfold claims
      rw [ite_eq_right]
      intro h
      apply st
      rw [q, h.1]; decide
    rw [nothing, List.nil_append]
    refine .next fun clock s1 al => next_require fun open_ => .next fun x1 s2 c1 => next_load64 <| next_load64 <| next_load64 <|
      next_require fun fresh => .next fun x2 s3 c2 => ?_
    obtain ⟨ec, sp1, us1⟩ := alloc_ok al (by decide) (by change 40 ≤ s.stackSp.toNat; omega)
    have n40 : (40 : UInt64).toNat = 40 := rfl
    have c1' := c1
    steps [readClock] at c1'
    obtain ⟨_, _, k, -, -, et⟩ := c1'
    have wrote : Wrote clock.toNat 40 s1 s2 := by
      rw [et]; exact clock_wrote k (by omega)
    have h2' : s2.cpiHandler = s1.cpiHandler := handler_ok c1
    have same : s3 = s2 := reads c2
    have hv : v = s3 := prefix_ (by
      rw [ite_eq_right st]
      refine bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨(), s1, require_ok.mpr ⟨open_, rfl⟩, bind_ok.mpr ⟨x1, s2, c1, ?_⟩⟩⟩
      refine bind_ok.mpr ⟨_, s2, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s2, load64_ok.mpr ⟨rfl, rfl⟩,
        bind_ok.mpr ⟨_, s2, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s2, require_ok.mpr ⟨fresh, rfl⟩, c2⟩⟩⟩⟩)
    subst same
    have use : Uses 40 s s3 := by
      have z := us1.wrote wrote (by omega)
      exact z
    have l2 : Leaves s s3 key A (fun x => Clear s block 13 x) := Leaves.stack use (h2'.trans (handler_ok al)) top
    refine finish s3 hv (fun j lj => ?_) (Ran.more use.ran (by decide)) l2
    have e := slot h2 lj
    exact use.r64 (by omega) (by omega)

/-! ### SettleLocked -/

/-- The positions whose keys are read again or carried into an order. -/
def SettleKey (j : UInt64) : Prop := j ∈ [0, 1, 2, 3, 4, 10, 11, 12, 14, 15, 16]

theorem SettleKey.low {j : UInt64} (h : SettleKey j) : j.toNat < 17 := by
  simp only [SettleKey, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The successful run of `settleLocked` step by step, from `s` to `t`: every state is the one that the step before it
    ends in. `w` is the state after the claim and the fee settlement, in which the values are read, `q` the state right
    after the record of the epoch is written, in which the program orders the payment of `pay`, and `r` the state after
    that order. -/
def SettleRun (s w q t : SvmState) (arr data program pay : UInt64) : Prop :=
  let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
  ∃ (c u x y z r : SvmState) (bump : UInt8) (v : UInt64),
    checkSettleAccounts arr program s = .ok (a 1 + 88) c ∧
    checkEpochEnd arr (a 1 + 88) program c = .ok bump u ∧
    prepareSettlement (arr + 8) (a 1 + 88) u = .ok () w ∧
    stackAlloc Val.block w = .ok v x ∧
    readValues (arr + 8) v x = .ok () y ∧
    cohortPayment v y = .ok pay y ∧
    raise (a 1 + 88 + Pool.settledUnpaid) pay y = .ok () z ∧
    writeEpochEnd arr program bump (s.readU64 (data + 1)) pay z = .ok () q ∧
    withdraw (arr + 8) v (a 14) pay q = .ok () r ∧
    t = (r.writeU64 (a 1 + 88 + Pool.lockedShares) 0).writeU64 (a 1 + 88 + Pool.lockEpoch)
      (s.readU64 (a 1 + 88 + Pool.lockEpoch) + 1)

/-- What holds when `settleLocked` succeeds. `a i` is the account at position `i`; `s` is the state before, `w` the state
    after the claim and the fee settlement, `q` the state right after the record of the epoch is written, from which the
    payment is ordered (`SettleRun`), and `t` the state after. -/
structure CohortSettled (s w q t : SvmState) (arr data program : UInt64) (a : UInt64 → UInt64) : Prop where
  /-- `w`, `q` and `t` are states of this run, and the amount that the program orders in `q` is the locked shares' part of
      the equity as it stands in `w`. -/
  run : SettleRun s w q t arr data program (worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares)))
  /-- That amount in whole numbers, `floor(L x E / T)`: `L` the locked shares, `E` the capital and the locked margin of
      the pool's portfolio, `T` the supply of the share mint and `L`. Neither sum wraps. -/
  quotient_ :
    let L := (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat
    let E := (w.readU64 (a 4 + 88 + Pfl.capital)).toNat + (w.readU64 (a 4 + 88 + Pfl.lockedMm)).toNat
    let T := (w.readU64 (a 2 + 88 + mintSupply)).toNat + L
    0 < T ∧ E < 2 ^ 64 ∧ T < 2 ^ 64 ∧ (worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares))).toNat = L * E / T
  /-- The locked shares' part of the pending profit, in whole numbers, rounds to zero. -/
  settledProfit : (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat * (profitOf w (a 4)).toNat /
    ((w.readU64 (a 2 + 88 + mintSupply)).toNat + (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat) = 0
  /-- The payment is at most what `availableQuote` calls free. -/
  free : worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares)) ≤ availableQuote (w.readU64 (a 4 + 88 + Pfl.capital))
    (poolEquity w a) (w.readU64 (a 4 + 88 + Pfl.margin))
  /-- The record is still the same after the payment, **if** this program owns its account when the payment is ordered
      (that the system program carried out the order to assign it is not proved) and `Shields` holds for it. -/
  stays : Shields s (readPubkey s program) (a 15) → readPubkey q (a 15 + 40) = readPubkey s program →
    EndWritten t (a 15 + 88) (s.readU64 (a 1 + 88 + Pool.lockEpoch)) (s.readU64 (a 1 + 88 + Pool.lockedShares))
      (worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares)))
  /-- The signer is anyone; the other accounts are the pool's own, and account 14 is its release escrow. -/
  checked : Settler s program a
  /-- When the instruction begins, shares are locked and the address of this epoch's record holds nothing. -/
  some : s.readU64 (a 1 + 88 + Pool.lockedShares) ≠ 0
  fresh : s.readU64 (a 15 + 80) = 0
  /-- The payment is the locked shares' part of the equity, and at most the capital of the pool's portfolio. -/
  funded : worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares)) ≤ w.readU64 (a 4 + 88 + Pfl.capital)
  /-- The record of the epoch: which epoch, how many shares were locked in it, what was paid for them. -/
  record : EndWritten q (a 15 + 88) (s.readU64 (a 1 + 88 + Pool.lockEpoch)) (s.readU64 (a 1 + 88 + Pool.lockedShares))
    (worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares)))
  /-- The payment is added to what the pool has settled and not yet paid out. -/
  reserved : (t.readU64 (a 1 + 88 + Pool.settledUnpaid)).toNat =
    (s.readU64 (a 1 + 88 + Pool.settledUnpaid)).toNat + (worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares))).toNat
  /-- No share is locked any more, and the pool is in the next epoch. -/
  unlocked : t.readU64 (a 1 + 88 + Pool.lockedShares) = 0
  epoch : (t.readU64 (a 1 + 88 + Pool.lockEpoch)).toNat = (s.readU64 (a 1 + 88 + Pool.lockEpoch)).toNat + 1
  /-- Any other account of this program, apart from the pool and the record, keeps its owner, its length and its data, **if**
      `Shields` holds for it. A request and a reserved lot are such accounts. -/
  others : ∀ x, Account x → Shields s (readPubkey s program) x → readPubkey s (x + 40) = readPubkey s program →
    LpFees.Apart x (a 1) → LpFees.Apart x (a 15) → (∀ j : UInt64, j.toNat < 17 → Aside (a j) x) → Kept x s t

/-- **SettleLocked.** Anyone may call it: the signer only pays the rent of the record. The orders the program gives are: the
    claim of the pool and fee settlement, the orders that create the record of the current lock epoch, and at most one
    payment of the pool's capital, of the locked shares' part of the equity, into the pool's release escrow. It gives no
    other order, so no account of a holder is paid here. `u` is the state after the checks and `v` the state before fee
    settlement. -/
theorem settle_locked {arr data program : UInt64} {s : SvmState} (i : Input s arr 17) (room : 4096 ≤ s.stackSp.toNat)
    (dn : Near s data) (dd : DataKept s data arr 17) (dp : DataKept s (program - 1) arr 17)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, SettleKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program)) (sys : readPubkey s program ≠ ⟨0, 0, 0, 0⟩) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
    let u := after (do let p ← checkSettleAccounts arr program; let _ ← checkEpochEnd arr p program) s
    let v := after (prepareStart (arr + 8)) u
    let w := after (prepareSettlement (arr + 8) (a 1 + 88)) u
    let pay := worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares))
    Runs (claims (arr + 8) u ++ (settleCalls P (arr + 8) v ++
        (creation (a 16) (a 0) (a 15) (w.readU64 (a 15 + 72)) (s.readU64 (data + 1)) epochEndSize (readPubkey s program) ++
          payout P (a 14) pay)))
      (fun t => ∃ q, CohortSettled s w q t arr data program a) (settleLocked arr data program) s := by
  intro a P u v w pay
  have du : u = after (do let p ← checkSettleAccounts arr program; let _ ← checkEpochEnd arr p program) s := rfl
  have dv : v = after (prepareStart (arr + 8)) u := rfl
  have dw : w = after (prepareSettlement (arr + 8) (a 1 + 88)) u := rfl
  have dpay : pay = worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares)) := rfl
  clear_value u v w pay
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have e4 : extent = 10328 := rfl
  have in' (k : UInt64) (l : k.toNat < 17) : Account (a k) := i.acc k l
  have near' (k : UInt64) (l : k.toNat < 17) : Near s (a k) ∧ Near s (a k + 88) := near (in' k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  have own8 : program - 1 - 7 = program - 8 := by
    apply UInt64.toNat_inj.mp
    have := program.toNat_lt
    rw [show program - 1 - 7 = program - 8 from by
      rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl]
  have own : Account (program - 8) := own8 ▸ dp.region
  have ownApart : LpFees.Apart (program - 8) (a 1) := own8 ▸ dp.apart 1 (by decide)
  unfold settleLocked
  refine .next fun p s1 e1 => ?_
  obtain ⟨rfl, us1, checked⟩ := settler_ok e1 i room
  have h_1 : s1.cpiHandler = s.cpiHandler := handler_ok e1
  have in1 : Input s1 arr 17 := ⟨by have := us1.low; omega, i.high, fun j l => by
      rw [i.same us1.ran j (by omega)]; exact i.acc j l, fun j k lj lk => by
      rw [i.same us1.ran j (by omega), i.same us1.ran k (by omega)]; exact i.apart j k lj lk⟩
  refine .next fun bump s2 e2 => ?_
  obtain ⟨us2, len, owner⟩ := epoch_free e2 in1 (by decide) (by have := us1.room; omega)
  have h_2 : s2.cpiHandler = s.cpiHandler := (handler_ok e2).trans h_1
  have qu : u = s2 := by
    refine du.trans (after_ok (a := ()) ?_)
    exact bind_ok.mpr ⟨_, _, e1, bind_ok.mpr ⟨_, _, e2, rfl⟩⟩
  obtain rfl : u = s2 := qu
  have uu : Uses 600 s u := us1.trans us2
  have field (k o : UInt64) (l : k.toNat < 17) (h : o.toNat ≤ 4096) : u.readU64 (a k + 88 + o) = s.readU64 (a k + 88 + o) :=
    uu.word (near' k l).2 h
  have key_u (k : UInt64) (l : k.toNat < 17) : readPubkey u (a k + 8) = readPubkey s (a k + 8) := uu.name (near' k l).1 (by decide)
  have slot_u (j : UInt64) (l : j.toNat < 13) : u.readU64 (arr + 8 + 8 * j) = P j := b.same uu.ran l
  have poolP : P Blk.pool = a 1 := by simp only [P, a, shift]; rfl
  have coreP : P Blk.core = a 12 := by simp only [P, a, shift]; rfl
  have pa : Account (a 1) := in' 1 (by decide)
  have pa1 := pa.1; have pa2 := pa.2
  have c88 : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
  have at' (o : UInt64) (l : o.toNat ≤ 700) : (a 1 + 88 + o).toNat = (a 1).toNat + 88 + o.toNat := by
    rw [plus (by omega), c88]
  have eL : (a 1 + 88 + Pool.lockedShares).toNat = (a 1).toNat + 592 := at' 504 (by decide)
  have eE : (a 1 + 88 + Pool.lockEpoch).toNat = (a 1).toNat + 600 := at' 512 (by decide)
  have eU : (a 1 + 88 + Pool.settledUnpaid).toNat = (a 1).toNat + 696 := at' 608 (by decide)
  have fresh : s.readU64 (a 15 + 80) = 0 := by
    have z : s1.readU64 (s1.readU64 (arr + 8 * 15) + 80) = 0 := len
    rw [i.same us1.ran 15 (by decide)] at z
    have h15 := (in' 15 (by decide)).1; have h15' := (in' 15 (by decide)).2
    have e : (a 15 + 80).toNat = (a 15).toNat + 80 := plus (by simp; omega)
    exact (us1.r64 (by omega) (by omega)).symm.trans z
  refine next_load64 <| next_require fun nonzero => ?_
  have locked_u : u.readU64 (a 1 + 88 + Pool.lockedShares) = s.readU64 (a 1 + 88 + Pool.lockedShares) := field 1 _ (by decide) (by decide)
  have some : s.readU64 (a 1 + 88 + Pool.lockedShares) ≠ 0 := by rw [← locked_u]; exact bne_iff_ne.mp nonzero
  -- the keys that the orders and the later reads need
  have all_keys : AddressesKept s (fun x => (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8) :=
    fun m inv x h => h.elim (keys m inv x) fun h => h.elim (dd.kept m inv x) fun h => dp.kept m inv x (h.trans own8.symm)
  have region (x : UInt64) (h : (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8) : Account x := by
    rcases h with ⟨j, l, rfl⟩ | rfl | rfl
    · exact in' j l.low
    · exact dd.region
    · exact own
  have apartPool (x : UInt64) (h : (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8) :
      x = a 1 ∨ LpFees.Apart x (a 1) := by
    rcases h with ⟨j, l, rfl⟩ | rfl | rfl
    · exact i.apart j 1 l.low (by decide)
    · exact .inr (dd.apart 1 (by decide))
    · exact .inr ownApart
  have clear_s (x : UInt64) (h : (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8) : Clear s arr 17 x := by
    rcases h with ⟨j, l, rfl⟩ | rfl | rfl
    · exact i.clear j l.low
    · exact dd.clear
    · exact own8 ▸ dp.clear
  have clear_u (x : UInt64) (c : Clear s arr 17 x) : Clear u (arr + 8) 13 x := fun j l => by
    rw [slot_u j l]; exact block_clear c (by decide) j l
  -- the pool in `u`
  have mine_u : readPubkey u (a 1 + 40) = readPubkey s program := (uu.name (near' 1 (by decide)).1 (by decide)).trans checked.pool.1
  have size_u : u.readU64 (a 1 + 80) = poolSize := (uu.word (near' 1 (by decide)).1 (by decide)).trans checked.pool.2.1
  have magic_u : u.readU64 (a 1 + 88) = poolMagic := by
    have y := uu.word (o := 0) (near' 1 (by decide)).2 (by decide)
    rw [UInt64.add_zero] at y
    exact y.trans checked.pool.2.2
  have bu := b.keep uu.ran
  have prep := prepare_runs (block := arr + 8) (s := u) (key := readPubkey s program)
    (A := fun x => (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8) bu (by have := uu.room; omega)
    (by rw [slot_u _ (by decide), poolP]; exact mine_u) (by rw [slot_u _ (by decide), poolP]; exact size_u)
    (by rw [slot_u _ (by decide), poolP]; exact magic_u) (by rw [slot_u _ (by decide), poolP]; exact sh.of h_2) (all_keys.of h_2)
    (by rw [slot_u _ (by decide), coreP]; exact .inl ⟨12, by simp [SettleKey], rfl⟩)
    (by rw [slot_u _ (by decide), coreP, key_u 12 (by decide), checked.core]; exact Ne.symm ids.1)
    (by rw [slot_u _ (by decide), poolP]; exact clear_u _ (i.clear 1 (by decide)))
    (fun x m _ => clear_u x (clear_s x m))
    (by rw [slot_u _ (by decide), poolP]; exact apartPool)
  simp only at prep
  rw [slot_u Blk.pool (by decide), poolP, ← dv,
    settleCalls_congr (block := arr + 8) (v := v) (P := fun j => u.readU64 (arr + 8 + 8 * j)) (Q := P) slot_u,
    ] at prep
  rw [← List.append_assoc]
  refine .part prep.1 fun x1 w' e => ?_
  have qw : w = w' := dw.trans (after_ok e)
  obtain ⟨r3, l3, mine_w, kept⟩ := prep.2 x1 w' e
  obtain rfl : w = w' := qw
  have bw := bu.keep r3
  have hw : w.cpiHandler = s.cpiHandler := l3.handler.trans h_2
  have uw : Ran (600 + 1752) s w := uu.ran.trans r3
  have wtop : w.stackSp.toNat < ACC_MEM_LO.toNat := by have := uw.low; omega
  have slot_w (j : UInt64) (l : j.toNat < 17) : w.readU64 (arr + 8 * j) = a j := i.same uw j l
  have key_w (x : UInt64) (h : (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8) (hx : Account x) :
      readPubkey u (x + 8) = readPubkey s (x + 8) → readPubkey w (x + 8) = readPubkey s (x + 8) :=
    fun k => (l3.named x h hx).trans k
  have locked_w : w.readU64 (a 1 + 88 + Pool.lockedShares) = s.readU64 (a 1 + 88 + Pool.lockedShares) := by
    have z := kept Pool.lockedShares (by simp [cohortFields])
    exact z.trans locked_u
  have epoch_w : w.readU64 (a 1 + 88 + Pool.lockEpoch) = s.readU64 (a 1 + 88 + Pool.lockEpoch) := by
    have z := kept Pool.lockEpoch (by simp [cohortFields])
    exact z.trans (field 1 _ (by decide) (by decide))
  have unpaid_w : w.readU64 (a 1 + 88 + Pool.settledUnpaid) = s.readU64 (a 1 + 88 + Pool.settledUnpaid) := by
    have z := kept Pool.settledUnpaid (by simp [cohortFields])
    exact z.trans (field 1 _ (by decide) (by decide))
  refine .next fun vp x al => .next fun _ y rv => ?_
  have n64 : (Val.block).toNat = 64 := rfl
  obtain ⟨ev, spx, ux⟩ := alloc_ok al (by decide) (by have := uw.room; omega)
  have hx : x.cpiHandler = w.cpiHandler := handler_ok al
  have bx := bw.keep ux.ran
  have values := values_ok rv (by omega) (by
    rw [(bw.same ux.ran (by decide)).trans ((bu.same r3 (by decide)).trans (slot_u _ (by decide))),
      show P Blk.portfolio = a 4 by simp only [P, a, shift]; rfl]; exact in' 4 (by decide))
  have uy : Uses 64 w y := ux.wrote values.wrote (by omega)
  have ysp : y.stackSp = vp := values.wrote.sp.trans spx
  have hy : y.cpiHandler = s.cpiHandler := (handler_ok rv).trans (hx.trans hw)
  have sy : Ran (600 + 1752 + 64) s y := uw.trans uy.ran
  have ytop : y.stackSp.toNat < ACC_MEM_LO.toNat := by have := sy.low; omega
  have slot_x (j : UInt64) (l : j.toNat < 13) : x.readU64 (arr + 8 + 8 * j) = P j :=
    (bw.same ux.ran l).trans ((bu.same r3 l).trans (slot_u j l))
  have read_x (k o : UInt64) (l : k.toNat < 17) (h : o.toNat ≤ 4096) : x.readU64 (a k + 88 + o) = w.readU64 (a k + 88 + o) :=
    ux.word (near (in' k l) wtop).2 h
  have P1 : P Blk.shareMint = a 2 := by simp only [P, a, shift]; rfl
  have P3 : P Blk.portfolio = a 4 := by simp only [P, a, shift]; rfl
  have equity : y.readU64 (vp + Val.equity) = poolEquity w a := by
    rw [values.equity, slot_x _ (by decide), P3, read_x 4 _ (by decide) (by decide), read_x 4 _ (by decide) (by decide)]; rfl
  have total : y.readU64 (vp + Val.total) = poolShares w a := by
    rw [values.total, slot_x _ (by decide), slot_x _ (by decide), P1, poolP, read_x 2 _ (by decide) (by decide),
      read_x 1 _ (by decide) (by decide)]; rfl
  have lockedV : y.readU64 (vp + Val.locked) = s.readU64 (a 1 + 88 + Pool.lockedShares) := by
    rw [values.locked, slot_x _ (by decide), poolP, read_x 1 _ (by decide) (by decide), locked_w]
  have capital_y : y.readU64 (vp + Val.capital) = w.readU64 (a 4 + 88 + Pfl.capital) := by
    rw [values.capital, slot_x _ (by decide), P3, read_x 4 _ (by decide) (by decide)]
  refine .next fun pay' y' cp => ?_
  obtain ⟨rfl, hpay, noProfit, atMost⟩ := cohort_ok cp
  have worth_pay : pay' = pay := by rw [hpay, lockedV, equity, total, dpay]; rfl
  subst worth_pay
  refine .next fun _ z ra => ?_
  obtain ⟨fits, ez⟩ := raise_fits ra
  have hz : z.cpiHandler = s.cpiHandler := (handler_ok ra).trans hy
  have unpaid_y : y'.readU64 (a 1 + 88 + Pool.settledUnpaid) = s.readU64 (a 1 + 88 + Pool.settledUnpaid) :=
    (uy.word (near pa wtop).2 (by decide)).trans unpaid_w
  have wz : Wrote ((a 1).toNat + 696) 8 y' z := by
    rw [ez, ← eU]; exact wrote64 _ (by omega)
  have sz : Ran (600 + 1752 + 64) s z := by
    have := sy.low; have := sy.room
    refine ⟨fun c hc hc' => (wz.mem c (Or.inl (by omega))).trans (sy.mem c hc hc'), by rw [wz.sp]; exact sy.low,
      by rw [wz.sp]; exact sy.room⟩
  have zsp : z.stackSp = vp := wz.sp.trans ysp
  -- a word of memory that the writes to the pool leave
  have off (p : UInt64) (h : p.toNat + 8 ≤ (a 1).toNat + 88 ∨ (a 1).toNat + extent ≤ p.toNat) (k : p.toNat + 8 ≤ 2 ^ 64) :
      z.readU64 p = y'.readU64 p := wz.r64 (by omega) k
  refine next_load64 <| next_require fun below => next_load64 <| next_acc <| .next fun _ z' fu => ?_
  have : Reads (requireFunded (z.readU64 (arr + 8 * 15)) (z.readU64 (data + 1))) := by
    only_reads [requireFunded, AccountView.lamports]
  obtain rfl := (reads fu).symm
  have epoch_z : z.readU64 (a 1 + 88 + Pool.lockEpoch) = s.readU64 (a 1 + 88 + Pool.lockEpoch) :=
    (wz.r64 (Or.inl (by omega)) (by omega)).trans ((uy.word (near pa wtop).2 (by decide)).trans epoch_w)
  have locked_z : z.readU64 (a 1 + 88 + Pool.lockedShares) = s.readU64 (a 1 + 88 + Pool.lockedShares) :=
    (wz.r64 (Or.inl (by omega)) (by omega)).trans ((uy.word (near pa wtop).2 (by decide)).trans locked_w)
  rw [epoch_z] at below ⊢
  have fund_z : z.readU64 (data + 1) = s.readU64 (data + 1) := by
    have d1 := dd.region.1; have d2 := dd.region.2
    have keyd : readPubkey u (data - 7 + 8) = readPubkey s (data - 7 + 8) := by
      have e : (data - 7 + 8).toNat = (data - 7).toNat + 8 := plus (by simp; omega)
      exact key_same (by omega) fun c c1 _ => uu.mem c (by omega)
    have kw := (data_same (key_w _ (.inr (.inl rfl)) dd.region keyd)).1
    have dw' : Near w data := ⟨by have := uw.low; have := dn.1; omega, dn.2⟩
    have dy : y'.readU64 (data + 1) = s.readU64 (data + 1) := (uy.word (o := 1) dw' (by decide)).trans kw
    have e1 : (data + 1).toNat = data.toNat + 1 := plus (by have := dn.2; simp; omega)
    have e7 : (data - 7).toNat + 7 = data.toNat := by
      have h : (data - 7 + 7).toNat = (data - 7).toNat + 7 := plus (by simp; omega)
      rw [UInt64.sub_add_cancel] at h; omega
    have dap := dd.apart 1 (by decide)
    have fit : (data + 1).toNat + 8 ≤ 2 ^ 64 := by have := dn.2; omega
    refine (off _ ?_ fit).trans dy
    have far : (data + 1).toNat + 8 ≤ (a 1).toNat + 88 ∨ (a 1).toNat + extent ≤ (data + 1).toNat := by
      unfold LpFees.Apart at dap
      generalize (data - 7).toNat = q at dap e7
      generalize (data + 1).toNat = r at e1 ⊢
      generalize (a 1).toNat = m at dap ⊢
      omega
    exact far
  rw [fund_z]
  have slot_z (j : UInt64) (l : j.toNat < 17) : z.readU64 (arr + 8 * j) = a j := i.same sz j l
  have in_z : Input z arr 17 := ⟨by have := sz.low; omega, i.high, fun j l => by
      rw [slot_z j (by omega)]; exact i.acc j l, fun j k lj lk => by
      rw [slot_z j (by omega), slot_z k (by omega)]; exact i.apart j k lj lk⟩
  -- the keys, the pool and the record address as they are when the record is created
  have name_z (x : UInt64) (h : (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8) :
      readPubkey z (x + 8) = readPubkey s (x + 8) := by
    have hx := region x h
    have x1 := hx.1; have x2 := hx.2
    have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
    have ku : readPubkey u (x + 8) = readPubkey s (x + 8) := key_same (by omega) fun c c1 _ => uu.mem c (by omega)
    have kw := key_w x h hx ku
    have ky : readPubkey y' (x + 8) = readPubkey s (x + 8) := (key_same (by omega) fun c c1 _ => uy.mem c (by omega)).trans kw
    refine (key_same (by omega) fun c c1 c2 => wz.mem c ?_).trans ky
    rcases apartPool x h with rfl | ap
    · omega
    · rcases ap with ap | ap <;> simp only [extent] at ap <;> omega
  have pw : program.toNat = (program - 8).toNat + 8 := by
    have h : (program - 8 + 8).toNat = (program - 8).toNat + 8 := plus (by have := own.2; simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have prog_z : readPubkey z program = readPubkey s program := by
    have z := name_z (program - 8) (.inr (.inr rfl))
    rwa [UInt64.sub_add_cancel] at z
  have mine_z : readPubkey z (a 1 + 40) = readPubkey s program := by
    have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
    have ky : readPubkey y' (a 1 + 40) = readPubkey s program := (key_same (by omega) fun c c1 _ => uy.mem c (by omega)).trans mine_w
    exact (key_same (by omega) fun c _ c2 => wz.mem c (by omega)).trans ky
  -- the record address is not the pool: the pool has data
  have two : a 15 ≠ a 1 := fun same => by
    have z := checked.pool.2.1
    change s.readU64 (a 1 + 80) = poolSize at z
    rw [← same, fresh] at z
    exact absurd z (by decide)
  have rec_apart : LpFees.Apart (a 15) (a 1) := (i.apart 15 1 (by decide) (by decide)).resolve_left two
  have r15 := in' 15 (by decide)
  have r151 := r15.1; have r152 := r15.2
  have held : z.readU64 (a 15 + 72) = w.readU64 (a 15 + 72) := by
    have e72 : (a 15 + 72).toNat = (a 15).toNat + 72 := plus (by simp; omega)
    have ap : (a 15 + 72).toNat + 8 ≤ (a 1).toNat + 88 ∨ (a 1).toNat + extent ≤ (a 15 + 72).toNat := by
      have q := rec_apart
      unfold LpFees.Apart at q
      generalize (a 15 + 72).toNat = r at e72 ⊢
      generalize (a 15).toNat = m at q e72
      generalize (a 1).toNat = n at q ⊢
      omega
    exact (off _ ap (by omega)).trans (uy.r64 (by omega) (by omega))
  have shz : Shields z (readPubkey s program) (a 1) := sh.of hz
  have sys_z : readPubkey z (z.readU64 (arr + 8 * 16) + 8) ≠ readPubkey s program := by
    rw [slot_z 16 (by decide), name_z _ (.inl ⟨16, by simp [SettleKey], rfl⟩), checked.system]
    exact Ne.symm sys
  have made := end_created (arr := arr) (program := program) (fund := s.readU64 (data + 1)) (pay := pay') (bump := bump) (t := z)
    (key := readPubkey s program) (A := fun x => (∃ j : UInt64, SettleKey j ∧ x = a j) ∨ x = data - 7 ∨ x = program - 8)
    (W := fun x => Clear s arr 17 x) in_z (by decide) (by have := sz.low; have := sz.room; omega) own sys_z (all_keys.of hz)
    (by rw [slot_z 16 (by decide)]; exact .inl ⟨16, by simp [SettleKey], rfl⟩) (.inr (.inr rfl))
    (by rw [slot_z 1 (by decide)]; exact shz) (by rw [slot_z 1 (by decide)]; exact mine_z)
    (by rw [slot_z 1 (by decide)]; exact i.clear 1 (by decide))
    (by rw [slot_z 15 (by decide), slot_z 1 (by decide)]; exact rec_apart)
    (fun x c => by rw [slot_z 0 (by decide), slot_z 15 (by decide)]; exact ⟨c 0 (by decide), c 15 (by decide)⟩)
    (fun x m _ => by
      rw [slot_z 0 (by decide), slot_z 15 (by decide)]; exact ⟨clear_s x m 0 (by decide), clear_s x m 15 (by decide)⟩)
  simp only at made
  rw [slot_z 16 (by decide), slot_z 0 (by decide), slot_z 15 (by decide), slot_z 1 (by decide), held, prog_z, epoch_z, locked_z] at made
  refine .part made.1 fun x2 q ce => ?_
  obtain ⟨c, rc, lc, -, wr, hq, record⟩ := made.2 x2 q ce
  have e88 : (a 15 + 88).toNat = (a 15).toNat + 88 := plus (by simp; omega)
  have zq : Ran 712 z q := by
    refine ⟨fun m hm hm' => (wr.mem m (Or.inl (by omega))).trans (rc.mem m hm hm'), by rw [wr.sp]; exact rc.low,
      by rw [wr.sp]; exact rc.room⟩
  have qsp : q.stackSp.toNat ≤ z.stackSp.toNat ∧ z.stackSp.toNat ≤ q.stackSp.toNat + 712 := ⟨zq.low, zq.room⟩
  have slot_q (j : UInt64) (l : j.toNat < 17) : q.readU64 (arr + 8 * j) = a j := (i.same (sz.trans zq) j l)
  have zv : z.stackSp.toNat = vp.toNat := by rw [zsp]
  have slot_qb (j : UInt64) (l : j.toNat < 13) : q.readU64 (arr + 8 + 8 * j) = P j := b.same (sz.trans zq) l
  have bq : Block q (arr + 8) := by
    have := (sz.trans zq).low
    exact ⟨by omega, b.high, fun j l => by rw [slot_qb j l, ← slot_u j l]; exact bu.acc j l⟩
  have clear_q (x : UInt64) (c : Clear s arr 17 x) : Clear q (arr + 8) 13 x := fun j l => by
    rw [slot_qb j l]; exact block_clear c (by decide) j l
  refine next_acc ?_
  rw [slot_q 14 (by decide)]
  have out := withdraw_runs (block := arr + 8) (v := vp) (dest := a 14) (amount := pay') (s := q) bq (in' 14 (by decide))
    (by have := sz.low; have := sz.room; omega)
  have list := makes_weaker out.1 (payout_weaker (fun j => q.readU64 (arr + 8 + 8 * j)) (a 14) pay' (q.readU64 (vp + Val.positioned)))
  rw [payout_congr (P := fun j => q.readU64 (arr + 8 + 8 * j)) (Q := P) slot_qb] at list
  rw [← List.append_nil (payout P (a 14) pay')]
  refine .part list fun x3 r we => ?_
  obtain ⟨rr, funded, spares⟩ := out.2 x3 r we
  have hr : r.cpiHandler = q.cpiHandler := list.handler we
  have hq' : q.cpiHandler = s.cpiHandler := hq.trans (lc.handler.trans hz)
  have capital_q : q.readU64 (vp + Val.capital) = w.readU64 (a 4 + 88 + Pfl.capital) := by
    have e : (vp + Val.capital).toNat = vp.toNat + 24 := plus (by change vp.toNat + 24 < 2 ^ 64; omega)
    have hi : (vp + Val.capital).toNat + 8 ≤ (a 1).toNat + 88 := by omega
    exact (zq.r64 (by omega) (by omega)).trans ((off _ (.inl hi) (by omega)).trans capital_y)
  refine .next fun _ r1 st1 => ?_
  obtain rfl := store64_ok.mp st1
  refine ⟨.quiet (quiet _ _), fun _ t st2 => ?_⟩
  obtain rfl := store64_ok.mp st2
  -- the pool's words from the reservation to the end
  have pool_word (o : UInt64) (l : o.toNat ≤ 700) : r.readU64 (a 1 + 88 + o) = z.readU64 (a 1 + 88 + o) := by
    have kc : Kept (a 1) z c := lc.kept _ pa (i.clear 1 (by decide)) shz mine_z
    have eo := at' o l
    have cq : q.readU64 (a 1 + 88 + o) = c.readU64 (a 1 + 88 + o) := by
      have ap := rec_apart
      unfold LpFees.Apart at ap
      exact wr.r64 (by omega) (by omega)
    have owner_c : readPubkey c (a 1 + 40) = readPubkey s program := (kc.owner pa2).trans mine_z
    have owner_q : readPubkey q (a 1 + 40) = readPubkey s program := by
      have c40 : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
      refine (key_same (by omega) fun m m1 m2 => wr.mem m ?_).trans owner_c
      have ap := rec_apart
      unfold LpFees.Apart at ap
      omega
    have core_q : q.readU64 (arr + 8 + 8 * Blk.core) = a 12 := (slot_qb _ (by decide)).trans coreP
    have core_name : readPubkey q (a 12 + 8) ≠ readPubkey s program := by
      have ac := in' 12 (by decide)
      have c1 := ac.1; have c2 := ac.2
      have e8' : (a 12 + 8).toNat = (a 12).toNat + 8 := plus (by simp; omega)
      have kc' : readPubkey c (a 12 + 8) = readPubkey s (a 12 + 8) :=
        (lc.named _ (.inl ⟨12, by simp [SettleKey], rfl⟩) ac).trans (name_z _ (.inl ⟨12, by simp [SettleKey], rfl⟩))
      have kq : readPubkey q (a 12 + 8) = readPubkey c (a 12 + 8) := by
        refine key_same (by omega) fun m m1 m2 => wr.mem m ?_
        rcases i.apart 12 15 (by decide) (by decide) with same | ap
        · change a 12 = a 15 at same
          rw [same] at m1 m2 e8'
          omega
        · change (a 12).toNat + extent ≤ (a 15).toNat ∨ (a 15).toNat + extent ≤ (a 12).toNat at ap
          omega
      rw [kq, kc', checked.core]; exact Ne.symm ids.1
    have kr : Kept (a 1) q r := by
      refine spares.1 _ _ hr (sh.of hq') pa (beside_positioned (clear_q _ (i.clear 1 (by decide))) (i.clear 1 (by decide) 14 (by decide))) ?_ owner_q ?_
      · change Near q (q.readU64 (arr + 8 + 8 * Blk.core))
        rw [core_q]
        exact (near (in' 12 (by decide)) (by have := (sz.trans zq).low; omega)).1
      · change readPubkey q (q.readU64 (arr + 8 + 8 * Blk.core) + 8) ≠ _
        rw [core_q]; exact core_name
    have rq : r.readU64 (a 1 + 88 + o) = q.readU64 (a 1 + 88 + o) :=
      read64_same (by omega) fun m m1 m2 => kr.mem m ⟨by omega, by omega, by omega⟩
    exact rq.trans (cq.trans (kc.word pa2 (by omega)))
  have w1 := wrote64 r (p := a 1 + 88 + Pool.lockedShares) (v := 0) (by omega)
  have w2 := wrote64 (r.writeU64 (a 1 + 88 + Pool.lockedShares) 0) (p := a 1 + 88 + Pool.lockEpoch)
    (v := s.readU64 (a 1 + 88 + Pool.lockEpoch) + 1) (by omega)
  -- the values in whole numbers
  have P4 : x.readU64 (arr + 8 + 8 * Blk.portfolio) = a 4 := (slot_x _ (by decide)).trans P3
  have supplyX : x.readU64 (x.readU64 (arr + 8 + 8 * Blk.shareMint) + 88 + mintSupply) = w.readU64 (a 2 + 88 + mintSupply) := by
    rw [slot_x _ (by decide), P1, read_x 2 _ (by decide) (by decide)]
  have capX : x.readU64 (x.readU64 (arr + 8 + 8 * Blk.portfolio) + 88 + Pfl.capital) = w.readU64 (a 4 + 88 + Pfl.capital) := by
    rw [P4, read_x 4 _ (by decide) (by decide)]
  have profitY : y'.readU64 (vp + Val.profit) = profitOf w (a 4) := by
    rw [values.profit, P4]
    have low := uw.low
    exact profitOf_above (fun b l => ux.mem b (by have := ux.low; omega)) (in' 4 (by decide))
  have availableY : y'.readU64 (vp + Val.available) = availableQuote (w.readU64 (a 4 + 88 + Pfl.capital)) (poolEquity w a)
      (w.readU64 (a 4 + 88 + Pfl.margin)) := by
    rw [values.available, P4, read_x 4 _ (by decide) (by decide), read_x 4 _ (by decide) (by decide),
      read_x 4 _ (by decide) (by decide)]
    rfl
  have fitsT := values.fits
  rw [supplyX, total] at fitsT
  have fitsE := values.equityFits
  rw [capX, equity] at fitsE
  have sumT : (poolShares w a).toNat = (w.readU64 (a 2 + 88 + mintSupply)).toNat + (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat ∧
      (w.readU64 (a 2 + 88 + mintSupply)).toNat + (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat < 2 ^ 64 := by
    unfold poolShares at fitsT ⊢
    rw [locked_w, UInt64.toNat_add] at *
    have := (w.readU64 (a 2 + 88 + mintSupply)).toNat_lt
    have := (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat_lt
    omega
  have sumE : (poolEquity w a).toNat = (w.readU64 (a 4 + 88 + Pfl.capital)).toNat + (w.readU64 (a 4 + 88 + Pfl.lockedMm)).toNat ∧
      (w.readU64 (a 4 + 88 + Pfl.capital)).toNat + (w.readU64 (a 4 + 88 + Pfl.lockedMm)).toNat < 2 ^ 64 := by
    unfold poolEquity at fitsE ⊢
    rw [UInt64.toNat_add] at *
    have := (w.readU64 (a 4 + 88 + Pfl.capital)).toNat_lt
    have := (w.readU64 (a 4 + 88 + Pfl.lockedMm)).toNat_lt
    omega
  have positive : 0 < (poolShares w a).toNat := by
    have : (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat ≠ 0 := fun h => some (UInt64.toNat.inj h)
    omega
  have exactly (amount : UInt64) : (shareOf (s.readU64 (a 1 + 88 + Pool.lockedShares)) amount (poolShares w a)).toNat =
      (s.readU64 (a 1 + 88 + Pool.lockedShares)).toNat * amount.toNat / (poolShares w a).toNat := by
    refine LpModel.quotient_exact _ _ _ positive (Nat.lt_of_le_of_lt ?_ amount.toNat_lt)
    exact LpModel.floor_share_le _ (by rw [sumT.1]; exact Nat.le_add_left _ _)
  have run : SettleRun s w q ((r.writeU64 (a 1 + 88 + Pool.lockedShares) 0).writeU64 (a 1 + 88 + Pool.lockEpoch)
      (s.readU64 (a 1 + 88 + Pool.lockEpoch) + 1)) arr data program (worth w a (s.readU64 (a 1 + 88 + Pool.lockedShares))) := by
    rw [← dpay]
    exact ⟨_, _, _, _, _, _, _, _, e1, e2, e, al, rv, cp, ra, ce, we, rfl⟩
  have recordStays : Shields s (readPubkey s program) (a 15) → readPubkey q (a 15 + 40) = readPubkey s program →
      EndWritten ((r.writeU64 (a 1 + 88 + Pool.lockedShares) 0).writeU64 (a 1 + 88 + Pool.lockEpoch)
        (s.readU64 (a 1 + 88 + Pool.lockEpoch) + 1)) (a 15 + 88) (s.readU64 (a 1 + 88 + Pool.lockEpoch))
        (s.readU64 (a 1 + 88 + Pool.lockedShares)) pay' := by
    intro shr owned
    have ac := in' 12 (by decide)
    have core_q : q.readU64 (arr + 8 + 8 * Blk.core) = a 12 := (slot_qb _ (by decide)).trans coreP
    have core_name : readPubkey q (a 12 + 8) ≠ readPubkey s program := by
      have c1 := ac.1; have c2 := ac.2
      have e8' : (a 12 + 8).toNat = (a 12).toNat + 8 := plus (by simp; omega)
      have kc' : readPubkey c (a 12 + 8) = readPubkey s (a 12 + 8) :=
        (lc.named _ (.inl ⟨12, by simp [SettleKey], rfl⟩) ac).trans (name_z _ (.inl ⟨12, by simp [SettleKey], rfl⟩))
      have kq : readPubkey q (a 12 + 8) = readPubkey c (a 12 + 8) := by
        refine key_same (by omega) fun m m1 m2 => wr.mem m ?_
        rcases i.apart 12 15 (by decide) (by decide) with same | ap
        · change a 12 = a 15 at same
          rw [same] at m1 m2 e8'
          omega
        · change (a 12).toNat + extent ≤ (a 15).toNat ∨ (a 15).toNat + extent ≤ (a 12).toNat at ap
          omega
      rw [kq, kc', checked.core]; exact Ne.symm ids.1
    have kr : Kept (a 15) q r := by
      refine spares.1 _ _ hr (shr.of hq') r15 (beside_positioned (clear_q _ (i.clear 15 (by decide))) (i.clear 15 (by decide) 14 (by decide))) ?_ owned ?_
      · change Near q (q.readU64 (arr + 8 + 8 * Blk.core))
        rw [core_q]
        exact (near ac (by have := (sz.trans zq).low; omega)).1
      · change readPubkey q (q.readU64 (arr + 8 + 8 * Blk.core) + 8) ≠ _
        rw [core_q]; exact core_name
    have same (o : UInt64) (l : o.toNat ≤ 24) : ((r.writeU64 (a 1 + 88 + Pool.lockedShares) 0).writeU64 (a 1 + 88 + Pool.lockEpoch)
        (s.readU64 (a 1 + 88 + Pool.lockEpoch) + 1)).readU64 (a 15 + 88 + o) = q.readU64 (a 15 + 88 + o) := by
      have eo : (a 15 + 88 + o).toNat = (a 15).toNat + 88 + o.toNat := by rw [plus (by omega), e88]
      have ap := rec_apart
      unfold LpFees.Apart at ap
      rw [w2.r64 (by omega) (by omega), w1.r64 (by omega) (by omega)]
      exact read64_same (by omega) fun m m1 m2 => kr.mem m ⟨by omega, by omega, by omega⟩
    refine ⟨?_, (same _ (by decide)).trans record.epoch_, (same _ (by decide)).trans record.shares_,
      (same _ (by decide)).trans record.payment_⟩
    have z := same 0 (by decide)
    rw [UInt64.add_zero] at z
    exact z.trans record.magic
  have others : ∀ x, Account x → Shields s (readPubkey s program) x → readPubkey s (x + 40) = readPubkey s program →
      LpFees.Apart x (a 1) → LpFees.Apart x (a 15) → Clear s arr 17 x →
      Kept x s ((r.writeU64 (a 1 + 88 + Pool.lockedShares) 0).writeU64 (a 1 + 88 + Pool.lockEpoch)
        (s.readU64 (a 1 + 88 + Pool.lockEpoch) + 1)) := by
    intro x ax shx ownx ap1 ap15 cx
    have x1' := ax.1; have x2' := ax.2
    have e4' : extent = 10328 := rfl
    have far1 := ap1; have far15 := ap15
    unfold LpFees.Apart at far1 far15
    have inside (m : UInt64) (h : Inside x m) : ACC_MEM_LO.toNat ≤ m.toNat ∧ x.toNat ≤ m.toNat ∧ m.toNat < x.toNat + 4192 := by
      unfold Inside at h; omega
    have su : Kept x s u := ⟨fun m h => uu.mem m (by have := (inside m h).1; omega), h_2⟩
    have ownu : readPubkey u (x + 40) = readPubkey s program := (su.owner x2').trans ownx
    have uw' : Kept x u w := l3.kept x ax ⟨ap1, clear_u x cx⟩ (shx.of h_2) ownu
    have sw : Kept x s w := su.trans uw'
    have wy : Kept x w y' := ⟨fun m h => uy.mem m (by have := (inside m h).1; omega), hy.trans hw.symm⟩
    have yz : Kept x y' z := ⟨fun m h => wz.mem m (by have := inside m h; omega), hz.trans hy.symm⟩
    have sz' : Kept x s z := (sw.trans wy).trans yz
    have zc : Kept x z c := lc.kept x ax cx (shx.of hz) ((sz'.owner x2').trans ownx)
    have cq : Kept x c q := ⟨fun m h => wr.mem m (by have := inside m h; omega), hq⟩
    have sq : Kept x s q := (sz'.trans zc).trans cq
    have core_q : q.readU64 (arr + 8 + 8 * Blk.core) = a 12 := (slot_qb _ (by decide)).trans coreP
    have ac := in' 12 (by decide)
    have core_name : readPubkey q (a 12 + 8) ≠ readPubkey s program := by
      have c1 := ac.1; have c2 := ac.2
      have e8' : (a 12 + 8).toNat = (a 12).toNat + 8 := plus (by simp; omega)
      have kc' : readPubkey c (a 12 + 8) = readPubkey s (a 12 + 8) :=
        (lc.named _ (.inl ⟨12, by simp [SettleKey], rfl⟩) ac).trans (name_z _ (.inl ⟨12, by simp [SettleKey], rfl⟩))
      have kq : readPubkey q (a 12 + 8) = readPubkey c (a 12 + 8) := by
        refine key_same (by omega) fun m m1 m2 => wr.mem m ?_
        rcases i.apart 12 15 (by decide) (by decide) with same | ap
        · change a 12 = a 15 at same
          rw [same] at m1 m2 e8'
          omega
        · change (a 12).toNat + extent ≤ (a 15).toNat ∨ (a 15).toNat + extent ≤ (a 12).toNat at ap
          omega
      rw [kq, kc', checked.core]; exact Ne.symm ids.1
    have qr : Kept x q r := by
      refine spares.1 _ _ hr (shx.of hq') ax (beside_positioned (clear_q _ cx) (cx 14 (by decide))) ?_ ((sq.owner x2').trans ownx) ?_
      · change Near q (q.readU64 (arr + 8 + 8 * Blk.core))
        rw [core_q]
        exact (near ac (by have := (sz.trans zq).low; omega)).1
      · change readPubkey q (q.readU64 (arr + 8 + 8 * Blk.core) + 8) ≠ _
        rw [core_q]; exact core_name
    have rt : Kept x r ((r.writeU64 (a 1 + 88 + Pool.lockedShares) 0).writeU64 (a 1 + 88 + Pool.lockEpoch)
        (s.readU64 (a 1 + 88 + Pool.lockEpoch) + 1)) :=
      ⟨fun m h => (w2.mem m (by have := inside m h; omega)).trans (w1.mem m (by have := inside m h; omega)), rfl⟩
    exact (sq.trans qr).trans rt
  refine ⟨q, run, ?_, ?_, ?_, ?_, checked, some, fresh, ?_, ?_, ?_, ?_, ?_, others⟩
  · intro L E T
    have eq : (poolShares w a).toNat = T := sumT.1
    refine ⟨eq ▸ positive, sumE.2, sumT.2, ?_⟩
    rw [← dpay]
    have pay_is : pay' = shareOf (s.readU64 (a 1 + 88 + Pool.lockedShares)) (poolEquity w a) (poolShares w a) := by
      rw [dpay]; rfl
    rw [pay_is, exactly, sumE.1, eq]
  · have z := congrArg UInt64.toNat noProfit
    rw [lockedV, profitY, total, exactly, sumT.1] at z
    exact z
  · rw [← dpay]
    rw [availableY] at atMost
    exact atMost
  · rw [← dpay]; exact recordStays
  · rw [← dpay, ← capital_q]; exact funded
  · rw [← dpay]; exact record
  · rw [← dpay, w2.r64 (by omega) (by omega), w1.r64 (by omega) (by omega), pool_word _ (by decide), ez,
      SvmState.readU64_writeU64_same, fits, unpaid_y]
  · rw [w2.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [SvmState.readU64_writeU64_same]
    have ne : s.readU64 (a 1 + 88 + Pool.lockEpoch) ≠ 0xffffffffffffffff := bne_iff_ne.mp below
    have lt := (s.readU64 (a 1 + 88 + Pool.lockEpoch)).toNat_lt
    have : (s.readU64 (a 1 + 88 + Pool.lockEpoch)).toNat ≠ 18446744073709551615 := fun h =>
      ne (UInt64.toNat_inj.mp h)
    exact plus (by simp; omega)

/-- **A settlement changes no word of a request or of a reserved lot.** A successful `settleLocked` leaves every word of the
    data of any account `x` of this program that is apart from the pool and from the record of the epoch, **if** `Shields`
    holds for `x`: that the called programs change no account of this program is assumed, as elsewhere. -/
theorem settlement_leaves_requests {arr data program x o : UInt64} {s t : SvmState} (i : Input s arr 17)
    (room : 4096 ≤ s.stackSp.toNat) (dn : Near s data) (dd : DataKept s data arr 17)
    (dp : DataKept s (program - 1) arr 17) (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, SettleKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program)) (sys : readPubkey s program ≠ ⟨0, 0, 0, 0⟩)
    (ran : settleLocked arr data program s = .ok () t) (ax : Account x) (shx : Shields s (readPubkey s program) x)
    (own : readPubkey s (x + 40) = readPubkey s program) (pool : LpFees.Apart x (s.readU64 (arr + 8 * 1)))
    (record : LpFees.Apart x (s.readU64 (arr + 8 * 15)))
    (clear : ∀ j : UInt64, j.toNat < 17 → Aside (s.readU64 (arr + 8 * j)) x) (l : o.toNat ≤ 4096) :
    t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
  have run := settle_locked i room dn dd dp sh keys ids sys
  obtain ⟨q, h⟩ := run.2 () t ran
  exact (h.others x ax shx own pool record clear).word ax.2 l

end PerpUpG0003.LpRequests
