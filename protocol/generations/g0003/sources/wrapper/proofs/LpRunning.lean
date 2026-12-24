/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Paying out of a running pool: the execution of a redemption request.
-/
import PerpUpG0003.LpExits
import PerpUpG0003.LpReturn

namespace PerpUpG0003.LpRunning

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpPool PerpUpG0003.LpFees PerpUpG0003.LpExits PerpUpG0003.Wrapper
open PerpUpG0003.LpReturn (Party back_runs ended_ok ended_named record_ok record_elsewhere paid_holds data_word record_named Owes owed_ok raise_ok filled reserved_ok ran_refl paid
  Named named_kept named_above named_uses)

/-! ### Lists of calls that depend on what the instruction finds -/

/-- A step that calls nobody may decide which calls follow. -/
theorem chooses {α β : Type} {m : SolanaM β} [Silent m] {f : β → SolanaM α} {P : List Calls → SvmState → Prop} {s : SvmState}
    (h : ∀ x t, m s = .ok x t → ∃ l, Runs l (P l) (f x) t) : ∃ l, Runs l (P l) (m >>= f) s := by
  cases e : m s with
  | ok x t =>
    obtain ⟨l, r⟩ := h x t e
    exact ⟨l, .next fun y u e' => by rw [e] at e'; cases e'; exact r⟩
  | _ => exact ⟨[], .next fun y u e' => by rw [e] at e'; cases e'⟩

/-- The same after a part with known calls. -/
theorem chooses_after {α β : Type} {k : List Calls} {Q : SvmState → Prop} {m : SolanaM β} {f : β → SolanaM α}
    {P : List Calls → SvmState → Prop} {s : SvmState} (h1 : Runs k Q m s)
    (h : ∀ x t, m s = .ok x t → Q t → ∃ l, Runs l (P (k ++ l)) (f x) t) : ∃ l, Runs l (P l) (m >>= f) s := by
  cases e : m s with
  | ok x t =>
    obtain ⟨l, r⟩ := h x t e (h1.2 x t e)
    exact ⟨k ++ l, .part h1.1 fun y u e' => by rw [e] at e'; cases e'; exact r⟩
  | _ => exact ⟨k ++ [], .part h1.1 fun y u e' => by rw [e] at e'; cases e'⟩

/-! ### Writes to the data of records -/

/-- The bytes of the account at `x` that hold its key and its owner, and the bytes that hold the supply when it is a mint, are as
    they were. -/
def Framed (x : UInt64) (s t : SvmState) : Prop :=
  ∀ a : UInt64, x.toNat + 8 ≤ a.toNat ∧ a.toNat < x.toNat + 72 ∨ x.toNat + 124 ≤ a.toNat ∧ a.toNat < x.toNat + 132 → t.mem a = s.mem a

theorem Framed.refl (x : UInt64) (s : SvmState) : Framed x s s := fun _ _ => rfl

theorem Framed.trans {x : UInt64} {s t u : SvmState} (a : Framed x s t) (b : Framed x t u) : Framed x s u :=
  fun y h => (b y h).trans (a y h)

theorem Framed.owner {x : UInt64} {s t : SvmState} (h : Framed x s t) (ax : Account x) :
    readPubkey t (x + 40) = readPubkey s (x + 40) := by
  have x2 := ax.2
  have e : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  exact key_same (by omega) fun a l u => h a (.inl ⟨by omega, by omega⟩)

theorem Framed.name {x : UInt64} {s t : SvmState} (h : Framed x s t) (ax : Account x) :
    readPubkey t (x + 8) = readPubkey s (x + 8) := by
  have x2 := ax.2
  have e : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
  exact key_same (by omega) fun a l u => h a (.inl ⟨by omega, by omega⟩)

theorem Framed.supply {x : UInt64} {s t : SvmState} (h : Framed x s t) (ax : Account x) :
    t.readU64 (x + 88 + mintSupply) = s.readU64 (x + 88 + mintSupply) := by
  have f := field_high (o := mintSupply) ax (by decide)
  have x2 := ax.2
  have e88 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + mintSupply).toNat = x.toNat + 124 := by
    rw [plus (by rw [e88]; change x.toNat + 88 + 36 < 2 ^ 64; omega), e88]; rfl
  exact read64_same (by omega) fun a l u => h a (.inr ⟨by omega, by omega⟩)

/-- A word of the data of `b` that is not where a mint keeps its supply. -/
theorem framed64 {s : SvmState} {x b o v : UInt64} (_ax : Account x) (ab : Account b) (d : x = b ∨ LpFees.Apart x b)
    (l : o.toNat ≤ 4096) (clear : o.toNat + 8 ≤ 36 ∨ 44 ≤ o.toNat) : Framed x s (s.writeU64 (b + 88 + o) v) := by
  intro a ha
  have f := field_high (o := o) ab l
  have b2 := ab.2
  have e88 : (b + 88).toNat = b.toNat + 88 := plus (by simp; omega)
  have e : (b + 88 + o).toNat = b.toNat + 88 + o.toNat := by rw [plus (by omega), e88]
  refine (wrote64 s (p := b + 88 + o) (by omega)).mem a ?_
  rcases d with rfl | d
  · omega
  · simp only [LpFees.Apart, extent] at d; omega

theorem framed8 {s : SvmState} {x b o : UInt64} {v : UInt8} (_ax : Account x) (ab : Account b) (d : x = b ∨ LpFees.Apart x b)
    (l : o.toNat ≤ 4096) (clear : o.toNat + 1 ≤ 36 ∨ 44 ≤ o.toNat) : Framed x s (s.writeU8 (b + 88 + o) v) := by
  intro a ha
  have b2 := ab.2
  have e88 : (b + 88).toNat = b.toNat + 88 := plus (by simp; omega)
  have e : (b + 88 + o).toNat = b.toNat + 88 + o.toNat := by rw [plus (by omega), e88]
  refine (wrote8 s (p := b + 88 + o) (v := v)).mem a ?_
  rcases d with rfl | d
  · omega
  · simp only [LpFees.Apart, extent] at d; omega

/-- Ending a request writes counters of the pool and fields of the request, none where a mint keeps its supply. -/
theorem record_framed {way q h token pool owner request lot x : UInt64} {u : Unit} {s t : SvmState} (e : recordEnd way q h s = .ok u t)
    (p : Party s way token pool owner request lot) (ax : Account x) (dp : x = pool ∨ LpFees.Apart x pool)
    (dr : x = request ∨ LpFees.Apart x request) : Framed x s t := by
  have ap := p.accounts.1; have ar := p.accounts.2.2.1
  unfold recordEnd at e
  obtain ⟨_, _, a1, e1⟩ := bind_ok.mp e
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at e1
  obtain ⟨_, _, a2, e2⟩ := bind_ok.mp e1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2, p.words.2.1, p.words.2.2.2.1] at e2
  obtain ⟨_, t1, r1, e3⟩ := bind_ok.mp e2
  obtain ⟨_, t2, r2, e4⟩ := bind_ok.mp e3
  obtain ⟨_, _, a3, e5⟩ := bind_ok.mp e4
  rw [reads a3] at e5
  obtain ⟨_, _, a4, e6⟩ := bind_ok.mp e5
  rw [reads a4] at e6
  have z1 : Framed x s t1 := by rw [raise_ok r1]; exact framed64 ax ap dp (by decide) (by decide)
  have z2 : Framed x s t2 := by
    rw [raise_ok r2]; exact z1.trans (framed64 ax ap dp (by decide) (by decide))
  have last : ∃ t3, Framed x s t3 ∧ (if (q != 0 || h != 0) = true then do
      storeU8 (request + 88) Req.state stateCollectible.toUInt8
      storeU64 (request + 88) Req.owedQuote q
      storeU64 (request + 88) Req.owedShares h
      else pure () : SolanaM Unit) t3 = .ok u t := by
    dsimp only at e6
    split at e6
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact z2.trans (framed64 ax ap dp (by decide) (by decide)), e7⟩
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact z2.trans (framed64 ax ap dp (by decide) (by decide)), e7⟩
  obtain ⟨t3, z3, e⟩ := last
  split at e
  · steps [bind_ok] at e
    subst e
    exact ((z3.trans (framed8 ax ar dr (by decide) (by decide))).trans (framed64 ax ar dr (by decide) (by decide))).trans
      (framed64 ax ar dr (by decide) (by decide))
  · obtain ⟨-, rfl⟩ := pure_ok.mp e
    exact z3

/-- What `lockShares` leaves of the stack in use: all but the word that names the lot, which is now the request. -/
structure Locked (s t : SvmState) (way : UInt64) : Prop where
  stack : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → a.toNat < way.toNat + 32 ∨ way.toNat + 40 ≤ a.toNat →
    t.mem a = s.mem a
  sp : t.stackSp = s.stackSp
  handler : t.cpiHandler = s.cpiHandler

theorem lock_ok {arr way lock token pool owner request lot : UInt64} {u : Unit} {s t : SvmState} (h : lockShares arr way lock s = .ok u t)
    (p : Party s way token pool owner request lot) (i : Input s arr 21) (hp : pool = s.readU64 (arr + 8 * 1))
    (hr : request = s.readU64 (arr + 8 * 14)) :
    Locked s t way ∧ Party t way token pool owner request request ∧
      (∀ x, Account x → (x = pool ∨ LpFees.Apart x pool) → (x = lot ∨ LpFees.Apart x lot) → Framed x s t) ∧
      (LpFees.Apart request pool → Named request s t) ∧
      (∀ x, Account x → LpFees.Apart x pool → LpFees.Apart x lot →
        readPubkey t (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := p.low; have h2 := p.high
  have ap := p.accounts.1; have al := p.accounts.2.2.2
  have handler : t.cpiHandler = s.cpiHandler := by
    have : Silent (lockShares arr way lock) := by silent [lockShares]
    exact handler_ok h
  unfold lockShares at h
  obtain ⟨d, v1, a1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp a1
  rw [x1, e1, p.words.2.2.2.2] at h
  obtain ⟨field, v2, a2, h⟩ := bind_ok.mp h
  have f : v2 = s ∧ field = pool + 88 := by
    obtain ⟨d1, d2, a3, a4⟩ := bind_ok.mp a2
    obtain ⟨b1, b2⟩ := acc_ok.mp a3
    obtain ⟨b3, b4⟩ := pure_ok.mp a4
    exact ⟨b4.trans b2, by rw [b3, b1, hp]; rfl⟩
  rw [f.1, f.2] at h
  obtain ⟨epoch, v9, a9, h⟩ := bind_ok.mp h
  obtain ⟨b9, x9⟩ := load64_ok.mp a9
  rw [x9] at h
  obtain ⟨_, t0, w0, h⟩ := bind_ok.mp h
  have q0 : t0 = s.writeU64 (lot + 88 + Lot.epoch) epoch := store64_ok.mp w0
  obtain ⟨start, v3, a5, h⟩ := bind_ok.mp h
  obtain ⟨-, x3⟩ := load64_ok.mp a5
  rw [x3] at h
  obtain ⟨_, t1, w1, h⟩ := bind_ok.mp h
  have q1 : t1 = t0.writeU64 (lot + 88 + Lot.start) start := store64_ok.mp w1
  obtain ⟨_, t2, w2, h⟩ := bind_ok.mp h
  have q2 : t2 = t1.writeU64 (lot + 88 + Lot.lock) lock := store64_ok.mp w2
  obtain ⟨_, t3, r, h⟩ := bind_ok.mp h
  have q3 : t3 = t2.writeU64 (pool + 88 + Pool.lockedShares) (t2.readU64 (pool + 88 + Pool.lockedShares) + lock) := raise_ok r
  obtain ⟨last, v4, a6, h⟩ := bind_ok.mp h
  obtain ⟨e4, x4⟩ := acc_ok.mp a6
  rw [x4] at h
  have q4 : t = t3.writeU64 (way + Way.lot) last := store64_ok.mp h
  have ran2 : Ran 0 s t2 := by
    rw [q2, q1, q0]; exact ran_field (ran_field (ran_field (ran_refl s) al (by decide)) al (by decide)) al (by decide)
  have ran3 : Ran 0 s t3 := by rw [q3]; exact ran_field ran2 ap (by decide)
  have r14 : last = request := by rw [e4, hr]; exact i.same ran3 14 (by decide)
  rw [r14] at q4
  have sp3 : t3.stackSp = s.stackSp := by rw [q3, q2, q1, q0]; rfl
  have at' (o : UInt64) (l : o.toNat + 8 ≤ 40) : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
  have e32 : (way + Way.lot).toNat = way.toNat + 32 := at' 32 (by decide)
  have w4 := wrote64 t3 (p := way + Way.lot) (v := request) (by omega)
  rw [← q4] at w4
  have locked : Locked s t way := by
    refine ⟨fun a x y z => ?_, w4.sp.trans sp3, handler⟩
    exact (w4.mem a (by omega)).trans (ran3.mem a x y)
  have keep (o : UInt64) (l : o.toNat + 8 ≤ 32) : t.readU64 (way + o) = s.readU64 (way + o) := by
    have e := at' o (by omega)
    exact read64_same (by omega) fun a x y => locked.stack a (by omega) (by omega) (.inl (by omega))
  refine ⟨locked, ⟨by rw [locked.sp]; exact h1, h2, ⟨(keep _ (by decide)).trans p.words.1, (keep _ (by decide)).trans p.words.2.1,
    (keep _ (by decide)).trans p.words.2.2.1, (keep _ (by decide)).trans p.words.2.2.2.1,
    by rw [q4]; exact SvmState.readU64_writeU64_same ..⟩, ⟨p.accounts.1, p.accounts.2.1, p.accounts.2.2.1, p.accounts.2.2.1⟩,
    .inl rfl, p.apart.2.1, p.apart.2.1⟩, fun x ax dp dl => ?_, fun away => ?_, fun x ax dp dl => ?_⟩
  case refine_3 =>
    have x88 : (x + 88).toNat = x.toNat + 88 := by have := ax.2; exact plus (by simp; omega)
    have one (y : SvmState) (b o v : UInt64) (ab : Account b) (d : LpFees.Apart x b) (l : o.toNat ≤ 4096) :
        readPubkey (y.writeU64 (b + 88 + o) v) (x + 88 + Tok.owner) = readPubkey y (x + 88 + Tok.owner) := by
      have e1 : (88 + o).toNat = 88 + o.toNat := plus (by change 88 + o.toNat < 2 ^ 64; omega)
      have e : (b + 88 + o).toNat = b.toNat + 88 + o.toNat := by
        have := ab.2
        rw [UInt64.add_assoc, plus (by omega), e1]; omega
      have := ab.2
      have xe : extent = 10328 := rfl
      unfold LpFees.Apart at d
      exact owner_past (by omega) (by omega) ax
    have s0 : readPubkey t0 (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
      rw [q0]; exact one _ _ _ _ al dl (by decide)
    have s1 : readPubkey t1 (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
      rw [q1]; exact (one _ _ _ _ al dl (by decide)).trans s0
    have s2 : readPubkey t2 (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
      rw [q2]; exact (one _ _ _ _ al dl (by decide)).trans s1
    have s3 : readPubkey t3 (x + 88 + Tok.owner) = readPubkey s (x + 88 + Tok.owner) := by
      rw [q3]; exact (one _ _ _ _ ap dp (by decide)).trans s2
    have := ax.1
    rw [q4]; exact (owner_past (by omega) (by omega) ax).trans s3
  case refine_2 =>
    have ar := p.accounts.2.2.1
    have x : extent = 10328 := rfl
    have far : lot = request ∨ lot.toNat + extent ≤ request.toNat ∨ request.toNat + extent ≤ lot.toNat := p.apart.1
    have clear (y : SvmState) (f v : UInt64) (k : f.toNat + 8 < 2 ^ 64)
        (d : f.toNat + 8 ≤ request.toNat + 40 ∨ request.toNat + 168 ≤ f.toNat) : Named request y (y.writeU64 f v) :=
      fun a r => (wrote64 y (p := f) (v := v) k).mem a (by omega)
    have field (b o : UInt64) (ab : Account b) (l : o.toNat ≤ 4096) : (b + 88 + o).toNat = b.toNat + 88 + o.toNat := by
      have e1 : (88 + o).toNat = 88 + o.toNat := plus (by change 88 + o.toNat < 2 ^ 64; omega)
      have := ab.2
      rw [UInt64.add_assoc, plus (by omega), e1]; omega
    have lotField (y : SvmState) (o v : UInt64) (l : o.toNat ≤ 4096) (h : 80 ≤ o.toNat) : Named request y (y.writeU64 (lot + 88 + o) v) := by
      have e := field lot o al l
      refine clear y _ v (field_high al l).2 ?_
      rcases far with rfl | far
      · exact .inr (by omega)
      · omega
    -- The epoch word lies before the names a request holds, also where the lot is the request.
    have n0 : Named request s t0 := by
      rw [q0]
      intro a r
      have e := field lot Lot.epoch al (by decide)
      have k : (lot + 88 + Lot.epoch).toNat + 8 < 2 ^ 64 := (field_high al (by decide)).2
      refine (wrote64 s (p := lot + 88 + Lot.epoch) (v := epoch) k).mem a ?_
      have : Lot.epoch.toNat = 16 := rfl
      rcases far with rfl | far <;> omega
    have n1 : Named request s t1 := by rw [q1]; exact n0.trans (lotField _ _ _ (by decide) (by decide))
    have n2 : Named request s t2 := by rw [q2]; exact n1.trans (lotField _ _ _ (by decide) (by decide))
    have n3 : Named request s t3 := by
      rw [q3]
      refine n2.trans (clear _ _ _ (field_high ap (by decide)).2 ?_)
      have e := field pool Pool.lockedShares ap (by decide)
      have : Pool.lockedShares.toNat + 88 + 8 ≤ extent := by decide
      have := away
      unfold LpFees.Apart at this
      omega
    refine n3.trans ?_
    rw [q4]
    refine clear _ _ _ (by omega) (.inl ?_)
    have := ar.1; omega
  have z0 : Framed x s t0 := by rw [q0]; exact framed64 ax al dl (by decide) (by decide)
  have z1 : Framed x s t1 := by rw [q1]; exact z0.trans (framed64 ax al dl (by decide) (by decide))
  have z2 : Framed x s t2 := by rw [q2]; exact z1.trans (framed64 ax al dl (by decide) (by decide))
  have z3 : Framed x s t3 := by rw [q3]; exact z2.trans (framed64 ax ap dp (by decide) (by decide))
  refine z3.trans fun a ha => w4.mem a (.inr ?_)
  have := ax.1; omega

instance (a w l : UInt64) : Silent (lockShares a w l) := by silent [lockShares]

/-- The words that a lock leaves as they are, the pool's lock epoch and settled unpaid amount, and the lot's epoch, which the
    lock writes: the pool's lock epoch of that moment. -/
structure LockStays (s t : SvmState) (lot pool : UInt64) : Prop where
  epoch : t.readU64 (pool + 88 + Pool.lockEpoch) = s.readU64 (pool + 88 + Pool.lockEpoch)
  unpaid : t.readU64 (pool + 88 + Pool.settledUnpaid) = s.readU64 (pool + 88 + Pool.settledUnpaid)
  lotEpoch : t.readU64 (lot + 88 + Lot.epoch) = s.readU64 (pool + 88 + Pool.lockEpoch)

/-- `lockShares` leaves the pool's other words and writes the lot's epoch. -/
theorem lock_stays {arr way lock token pool owner request lot : UInt64} {u : Unit} {s t : SvmState}
    (h : lockShares arr way lock s = .ok u t) (p : Party s way token pool owner request lot)
    (hp : pool = s.readU64 (arr + 8 * 1)) (away : LpFees.Apart lot pool) : LockStays s t lot pool := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := p.low; have h2 := p.high
  have ap := p.accounts.1; have al := p.accounts.2.2.2
  have x : extent = 10328 := rfl
  unfold LpFees.Apart at away
  unfold lockShares at h
  obtain ⟨d, v1, a1, h1'⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp a1
  rw [x1, e1, p.words.2.2.2.2] at h1'
  obtain ⟨field, v2, a2, h2'⟩ := bind_ok.mp h1'
  have f : v2 = s ∧ field = pool + 88 := by
    obtain ⟨d1, d2, a3, a4⟩ := bind_ok.mp a2
    obtain ⟨b1, b2⟩ := acc_ok.mp a3
    obtain ⟨b3, b4⟩ := pure_ok.mp a4
    exact ⟨b4.trans b2, by rw [b3, b1, hp]; rfl⟩
  rw [f.1, f.2] at h2'
  obtain ⟨epoch, v9, a9, h8'⟩ := bind_ok.mp h2'
  obtain ⟨b9, x9⟩ := load64_ok.mp a9
  rw [x9] at h8'
  obtain ⟨_, t0, w0, h9'⟩ := bind_ok.mp h8'
  have q0 : t0 = s.writeU64 (lot + 88 + Lot.epoch) epoch := store64_ok.mp w0
  obtain ⟨start, v3, a5, h3'⟩ := bind_ok.mp h9'
  obtain ⟨-, x3⟩ := load64_ok.mp a5
  rw [x3] at h3'
  obtain ⟨_, t1, w1, h4'⟩ := bind_ok.mp h3'
  have q1 : t1 = t0.writeU64 (lot + 88 + Lot.start) start := store64_ok.mp w1
  obtain ⟨_, t2, w2, h5'⟩ := bind_ok.mp h4'
  have q2 : t2 = t1.writeU64 (lot + 88 + Lot.lock) lock := store64_ok.mp w2
  obtain ⟨_, t3, r, h6'⟩ := bind_ok.mp h5'
  have q3 : t3 = t2.writeU64 (pool + 88 + Pool.lockedShares) (t2.readU64 (pool + 88 + Pool.lockedShares) + lock) := raise_ok r
  obtain ⟨last, v4, a6, h7'⟩ := bind_ok.mp h6'
  obtain ⟨-, x4⟩ := acc_ok.mp a6
  rw [x4] at h7'
  have q4 : t = t3.writeU64 (way + Way.lot) last := store64_ok.mp h7'
  have es : (lot + 88 + Lot.start).toNat = lot.toNat + 88 + 88 := data_word al (by decide)
  have el : (lot + 88 + Lot.lock).toNat = lot.toNat + 88 + 96 := data_word al (by decide)
  have eo : (lot + 88 + Lot.epoch).toNat = lot.toNat + 88 + 16 := data_word al (by decide)
  have ep : (pool + 88 + Pool.lockedShares).toNat = pool.toNat + 88 + 504 := data_word ap (by decide)
  have ee : (pool + 88 + Pool.lockEpoch).toNat = pool.toNat + 88 + 512 := data_word ap (by decide)
  have eu : (pool + 88 + Pool.settledUnpaid).toNat = pool.toNat + 88 + 608 := data_word ap (by decide)
  have e32 : (way + Way.lot).toNat = way.toNat + 32 := plus (by change way.toNat + 32 < 2 ^ 64; omega)
  have lb := al.1; have pb := ap.1; have lb' := al.2; have pb' := ap.2
  have w0' := wrote64 s (p := lot + 88 + Lot.epoch) (v := epoch) (by omega)
  have w1' := wrote64 t0 (p := lot + 88 + Lot.start) (v := start) (by omega)
  have w2' := wrote64 t1 (p := lot + 88 + Lot.lock) (v := lock) (by omega)
  have w3 := wrote64 t2 (p := pool + 88 + Pool.lockedShares) (v := t2.readU64 (pool + 88 + Pool.lockedShares) + lock) (by omega)
  have w4 := wrote64 t3 (p := way + Way.lot) (v := last) (by omega)
  rw [← q0] at w0'
  rw [← q1] at w1'
  rw [← q2] at w2'
  rw [← q3] at w3
  rw [← q4] at w4
  have later (z : UInt64) (above : ACC_MEM_LO.toNat ≤ z.toNat) (top : z.toNat + 8 < 2 ^ 64)
      (d1 : z.toNat + 8 ≤ lot.toNat + 176 ∨ lot.toNat + 184 ≤ z.toNat)
      (d2 : z.toNat + 8 ≤ lot.toNat + 184 ∨ lot.toNat + 192 ≤ z.toNat)
      (d3 : z.toNat + 8 ≤ pool.toNat + 592 ∨ pool.toNat + 600 ≤ z.toNat) : t.readU64 z = t0.readU64 z :=
    (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans
      ((w2'.r64 (by omega) (by omega)).trans (w1'.r64 (by omega) (by omega))))
  have kept (z : UInt64) (above : ACC_MEM_LO.toNat ≤ z.toNat) (top : z.toNat + 8 < 2 ^ 64)
      (d0 : z.toNat + 8 ≤ lot.toNat + 104 ∨ lot.toNat + 112 ≤ z.toNat)
      (d1 : z.toNat + 8 ≤ lot.toNat + 176 ∨ lot.toNat + 184 ≤ z.toNat)
      (d2 : z.toNat + 8 ≤ lot.toNat + 184 ∨ lot.toNat + 192 ≤ z.toNat)
      (d3 : z.toNat + 8 ≤ pool.toNat + 592 ∨ pool.toNat + 600 ≤ z.toNat) : t.readU64 z = s.readU64 z :=
    (later z above top d1 d2 d3).trans (w0'.r64 (by omega) (by omega))
  refine ⟨kept _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    kept _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  refine (later _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  rw [q0, ← b9]
  exact SvmState.readU64_writeU64_same ..

/-! ### The record of the locked shares -/

/-- The lot and the pool in `t` after `lock` shares were locked while the pool counted `before` locked shares: the lot starts
    at `before` and holds `lock`, and the pool counts exactly that many more. -/
structure LockedLot (t : SvmState) (lot pool before lock : UInt64) : Prop where
  start : t.readU64 (lot + 88 + Lot.start) = before
  lock_ : t.readU64 (lot + 88 + Lot.lock) = lock
  counted : (t.readU64 (pool + 88 + Pool.lockedShares)).toNat = before.toNat + lock.toNat

/-- `LockedLot` when shares are locked, on the conditions that the lot and the pool are accounts of this program for which
    `Shields` holds, and that the lot is not the pool and not the request. -/
def Creates (s t : SvmState) (key : Pubkey) (lot pool request before lock : UInt64) : Prop :=
  lock ≠ 0 → lot ≠ pool → lot ≠ request → Shields s key lot → readPubkey s (lot + 40) = key → Shields s key pool →
    readPubkey s (pool + 40) = key → LockedLot t lot pool before lock ∧ LockStays s t lot pool

/-- `lockShares` writes the lot's start and share count and raises the pool's locked shares, which fit 64 bits. -/
theorem lock_written {arr way lock token pool owner request lot : UInt64} {u : Unit} {s t : SvmState}
    (h : lockShares arr way lock s = .ok u t) (p : Party s way token pool owner request lot)
    (hp : pool = s.readU64 (arr + 8 * 1)) (away : LpFees.Apart lot pool) :
    LockedLot t lot pool (s.readU64 (pool + 88 + Pool.lockedShares)) lock := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := p.low; have h2 := p.high
  have ap := p.accounts.1; have al := p.accounts.2.2.2
  have x : extent = 10328 := rfl
  unfold LpFees.Apart at away
  unfold lockShares at h
  obtain ⟨d, v1, a1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp a1
  rw [x1, e1, p.words.2.2.2.2] at h
  obtain ⟨field, v2, a2, h⟩ := bind_ok.mp h
  have f : v2 = s ∧ field = pool + 88 := by
    obtain ⟨d1, d2, a3, a4⟩ := bind_ok.mp a2
    obtain ⟨b1, b2⟩ := acc_ok.mp a3
    obtain ⟨b3, b4⟩ := pure_ok.mp a4
    exact ⟨b4.trans b2, by rw [b3, b1, hp]; rfl⟩
  rw [f.1, f.2] at h
  obtain ⟨epoch, v9, a9, h⟩ := bind_ok.mp h
  obtain ⟨b9, x9⟩ := load64_ok.mp a9
  rw [x9] at h
  obtain ⟨_, t0, w0, h⟩ := bind_ok.mp h
  have q0 : t0 = s.writeU64 (lot + 88 + Lot.epoch) epoch := store64_ok.mp w0
  obtain ⟨start, v3, a5, h⟩ := bind_ok.mp h
  obtain ⟨b5, x3⟩ := load64_ok.mp a5
  rw [x3] at h
  obtain ⟨_, t1, w1, h⟩ := bind_ok.mp h
  have q1 : t1 = t0.writeU64 (lot + 88 + Lot.start) start := store64_ok.mp w1
  obtain ⟨_, t2, w2, h⟩ := bind_ok.mp h
  have q2 : t2 = t1.writeU64 (lot + 88 + Lot.lock) lock := store64_ok.mp w2
  obtain ⟨_, t3, r, h⟩ := bind_ok.mp h
  have q3 : t3 = t2.writeU64 (pool + 88 + Pool.lockedShares) (t2.readU64 (pool + 88 + Pool.lockedShares) + lock) := raise_ok r
  have fits : (t2.readU64 (pool + 88 + Pool.lockedShares)).toNat + lock.toNat < 2 ^ 64 := by
    have k := r
    steps [raise] at k
    exact of_decide_eq_true (LpModel.held_exact .. ▸ k.1)
  obtain ⟨last, v4, a6, h⟩ := bind_ok.mp h
  obtain ⟨-, x4⟩ := acc_ok.mp a6
  rw [x4] at h
  have q4 : t = t3.writeU64 (way + Way.lot) last := store64_ok.mp h
  have es : (lot + 88 + Lot.start).toNat = lot.toNat + 88 + 88 := data_word al (by decide)
  have el : (lot + 88 + Lot.lock).toNat = lot.toNat + 88 + 96 := data_word al (by decide)
  have ep : (pool + 88 + Pool.lockedShares).toNat = pool.toNat + 88 + 504 := data_word ap (by decide)
  have e32 : (way + Way.lot).toNat = way.toNat + 32 := plus (by change way.toNat + 32 < 2 ^ 64; omega)
  have lb := al.1; have pb := ap.1; have lb' := al.2; have pb' := ap.2
  have eo : (lot + 88 + Lot.epoch).toNat = lot.toNat + 88 + 16 := data_word al (by decide)
  have w0' := wrote64 s (p := lot + 88 + Lot.epoch) (v := epoch) (by omega)
  rw [← q0] at w0'
  have started : t0.readU64 (pool + 88 + Pool.lockedShares) = s.readU64 (pool + 88 + Pool.lockedShares) :=
    w0'.r64 (by omega) (by omega)
  have before : t2.readU64 (pool + 88 + Pool.lockedShares) = s.readU64 (pool + 88 + Pool.lockedShares) := by
    have w1' := wrote64 t0 (p := lot + 88 + Lot.start) (v := start) (by omega)
    have w2' := wrote64 t1 (p := lot + 88 + Lot.lock) (v := lock) (by omega)
    rw [← q1] at w1'
    rw [← q2] at w2'
    exact (w2'.r64 (by omega) (by omega)).trans ((w1'.r64 (by omega) (by omega)).trans started)
  have w3 := wrote64 t2 (p := pool + 88 + Pool.lockedShares) (v := t2.readU64 (pool + 88 + Pool.lockedShares) + lock) (by omega)
  rw [← q3] at w3
  have w4 := wrote64 t3 (p := way + Way.lot) (v := last) (by omega)
  rw [← q4] at w4
  refine ⟨?_, ?_, ?_⟩
  · have z1 : t1.readU64 (lot + 88 + Lot.start) = start := by rw [q1]; exact SvmState.readU64_writeU64_same ..
    have w2' := wrote64 t1 (p := lot + 88 + Lot.lock) (v := lock) (by omega)
    rw [← q2] at w2'
    refine (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans ((w2'.r64 (by omega) (by omega)).trans (z1.trans ?_)))
    rw [UInt64.add_zero] at b5
    exact b5.trans started
  · have z2 : t2.readU64 (lot + 88 + Lot.lock) = lock := by rw [q2]; exact SvmState.readU64_writeU64_same ..
    exact (w4.r64 (by omega) (by omega)).trans ((w3.r64 (by omega) (by omega)).trans z2)
  · have z3 : t3.readU64 (pool + 88 + Pool.lockedShares) = t2.readU64 (pool + 88 + Pool.lockedShares) + lock := by
      rw [q3]; exact SvmState.readU64_writeU64_same ..
    rw [w4.r64 (by omega) (by omega), z3, UInt64.toNat_add, Nat.mod_eq_of_lt fits, before]

/-- **A lock enters the cohort that is open at that moment.** The lot takes the pool's lock epoch and starts at the count
    of locked shares that the pool held. -/
theorem lock_epoch_written {arr way lock token pool owner request lot : UInt64} {u : Unit} {s t : SvmState}
    (h : lockShares arr way lock s = .ok u t) (p : Party s way token pool owner request lot)
    (hp : pool = s.readU64 (arr + 8 * 1)) (away : LpFees.Apart lot pool) :
    t.readU64 (lot + 88 + Lot.epoch) = s.readU64 (pool + 88 + Pool.lockEpoch) ∧
      t.readU64 (lot + 88 + Lot.start) = s.readU64 (pool + 88 + Pool.lockedShares) :=
  ⟨(lock_stays h p hp away).lotEpoch, (lock_written h p hp away).start⟩

/-- The bytes of the account at `x` and the lamports of the account at `y`. -/
def ClosedRegion (x y : UInt64) (a : Nat) : Prop :=
  x.toNat ≤ a ∧ a < x.toNat + 10328 ∨ y.toNat + 72 ≤ a ∧ a < y.toNat + 80

theorem cleared_at {x y p : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : clearKey p s = .ok u t) (e : p.toNat = x.toNat + n)
    (fit : n + 32 ≤ 10328) (small : x.toNat < 2 ^ 62) : Touched (ClosedRegion x y) s t :=
  LpReturn.into (clear_ok h (by omega)) fun a k => Or.inl ⟨by omega, by omega⟩

theorem wrote_at {x y p v : UInt64} {n : Nat} {s : SvmState} (e : p.toNat = x.toNat + n) (fit : n + 8 ≤ 10328) (small : x.toNat < 2 ^ 62) :
    Touched (ClosedRegion x y) s (s.writeU64 p v) :=
  LpReturn.into (wrote64 s (p := p) (v := v) (by omega)) fun a k => Or.inl ⟨by omega, by omega⟩

theorem wrote_lamports {x y p v : UInt64} {s : SvmState} (e : p.toNat = y.toNat + 72) (small : y.toNat < 2 ^ 62) :
    Touched (ClosedRegion x y) s (s.writeU64 p v) :=
  LpReturn.into (wrote64 s (p := p) (v := v) (by omega)) fun a k => Or.inr ⟨by omega, by omega⟩

/-- Handing a record back changes the bytes of its account and the lamports of the receiver only. -/
theorem given_elsewhere {x y : UInt64} {u : Unit} {s t : SvmState} (h : giveBack x y s = .ok u t) (ax : Account x) (ay : Account y) :
    Touched (ClosedRegion x y) s t := by
  have rb := ax.2; have ob := ay.2
  have o40 : (AccountView.ownerPtr x).toNat = x.toNat + 40 := plus (n := 40) (by simp; omega)
  have o80 : (x + ABI.accDataLenOffset).toNat = x.toNat + 80 := plus (n := 80) (by simp; omega)
  have o72 : (x + ABI.accLamportsOffset).toNat = x.toNat + 72 := plus (n := 72) (by simp; omega)
  have e72 : (y + ABI.accLamportsOffset).toNat = y.toNat + 72 := plus (n := 72) (by simp; omega)
  steps [giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, m, c, -, rfl⟩ := h
  refine LpReturn.touched_both (wrote_at (x := x) (v := 0) o80 (by decide) rb) ?_
  refine LpReturn.touched_both (cleared_at (x := x) c o40 (by decide) rb) ?_
  exact LpReturn.touched_both (wrote_at (x := x) (v := 0) o72 (by decide) rb) (wrote_lamports e72 ob)

/-- Closing a request changes the bytes of its account and the lamports of the receiver only. -/
theorem request_elsewhere {request owner : UInt64} {u : Unit} {s t : SvmState} (h : closeRequest request owner s = .ok u t)
    (ar : Account request) (ao : Account owner) : Touched (ClosedRegion request owner) s t := by
  have rb := ar.2
  have hb : (request + 88).toNat = request.toNat + 88 := plus (n := 88) (by simp; omega)
  have data : AccountView.dataPtr request = request + 88 := rfl
  unfold closeRequest at h
  rw [data] at h
  clear data
  generalize request + 88 = b at h hb
  have at3 (o : UInt64) (l : o.toNat ≤ 512) : (b + o).toNat = request.toNat + 88 + o.toNat := by
    rw [plus (by omega), hb]
  obtain ⟨_, s1, c1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, c2, h⟩ := bind_ok.mp h
  obtain ⟨_, s3, c3, h⟩ := bind_ok.mp h
  obtain ⟨_, s4, c4, h⟩ := bind_ok.mp h
  obtain ⟨_, s5, c5, h⟩ := bind_ok.mp h
  obtain ⟨_, s6, c6, h⟩ := bind_ok.mp h
  obtain ⟨_, s7, c7, h⟩ := bind_ok.mp h
  obtain ⟨_, s8, c8, h⟩ := bind_ok.mp h
  have q : s7 = s6.writeU64 (b + 192) 0 := store64_ok.mp c7
  have q' : s8 = s7.writeU64 (b + 200) 0 := store64_ok.mp c8
  have after : Touched (ClosedRegion request owner) s7 s8 := by
    rw [q']
    exact wrote_at (x := request) (v := 0) (n := 288) (at3 200 (by decide)) (by decide) rb
  have last : Touched (ClosedRegion request owner) s6 s7 := by
    rw [q]
    exact wrote_at (x := request) (v := 0) (n := 280) (at3 192 (by decide)) (by decide) rb
  refine LpReturn.touched_both (cleared_at (x := request) (n := 88) c1 hb (by decide) rb) ?_
  refine LpReturn.touched_both (cleared_at (x := request) (n := 120) c2 (at3 32 (by decide)) (by decide) rb) ?_
  refine LpReturn.touched_both (cleared_at (x := request) (n := 152) c3 (at3 64 (by decide)) (by decide) rb) ?_
  refine LpReturn.touched_both (cleared_at (x := request) (n := 184) c4 (at3 96 (by decide)) (by decide) rb) ?_
  refine LpReturn.touched_both (cleared_at (x := request) (n := 216) c5 (at3 128 (by decide)) (by decide) rb) ?_
  refine LpReturn.touched_both (cleared_at (x := request) (n := 248) c6 (at3 160 (by decide)) (by decide) rb) ?_
  exact LpReturn.touched_both last (LpReturn.touched_both after (given_elsewhere h ar ao))

/-- When the reserved lot has taken shares, the way names the request as lot, so closing changes the request's account and
    the lamports of its owner only. -/
theorem closed_elsewhere {way token pool owner request : UInt64} {u : Unit} {s t : SvmState} (h : closeEnded way s = .ok u t)
    (p : Party s way token pool owner request request) (a : UInt64)
    (nr : a.toNat < request.toNat ∨ request.toNat + extent ≤ a.toNat) (no : a.toNat < owner.toNat + 72 ∨ owner.toNat + 80 ≤ a.toNat) :
    t.mem a = s.mem a := by
  obtain ⟨-, ao, ar, -⟩ := p.accounts
  have rb := ar.2; have ob := ao.2
  have x : extent = 10328 := rfl
  unfold closeEnded at h
  obtain ⟨_, _, a1, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at h1
  obtain ⟨_, _, a2, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2] at h2
  obtain ⟨_, _, a3, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, k3⟩ := load64_ok.mp a3
  rw [k3, p.words.2.2.2.1, p.words.2.2.1, p.words.2.2.2.2] at h3
  dsimp only at h3
  rw [ite_eq_right (show ¬ (request != request) = true by simp)] at h3
  obtain ⟨_, _, st, h'⟩ := bind_ok.mp h3
  obtain ⟨rfl, k⟩ := load8_ok.mp st
  rw [k] at h'
  split at h'
  · refine (request_elsewhere h' ar ao).mem a ?_
    unfold ClosedRegion
    omega
  · obtain ⟨-, rfl⟩ := pure_ok.mp h'
    rfl

/-! ### The shares burn and the payment leaves the pool -/

/-- What holds when `redeem` succeeds. `P` are the accounts of the pool block, `shares` the amount of the request. -/
structure Burned (s t : SvmState) (program : Pubkey) (request mint vp shares owed pay lot pool lock : UInt64) : Prop where
  /-- The shares that do not leave are recorded in the reserved lot (`Creates`). -/
  creates : Creates s t program lot pool request (s.readU64 (pool + 88 + Pool.lockedShares)) lock
  /-- The program's own check of the burn passed, and the burn of the Token program did not raise the supply: the burned
      shares were a part of the supply. -/
  burned : shares ≤ s.readU64 (mint + 88 + mintSupply) ∧
    ∃ left : UInt64, left + shares = s.readU64 (mint + 88 + mintSupply)
  /-- Never more than the capital of the pool's portfolio that the program had read. -/
  funded : pay ≤ s.readU64 (vp + Val.capital)
  /-- Money that does not go to the user at once is recorded on the request as owed. -/
  owes : owed ≠ 0 → Owes t request owed 0
  /-- Then the request still names the owner program and the user that it named. -/
  named : owed ≠ 0 → Named request s t

/-- At the order that pays the pool's capital to `dest`: unless `dest` is the pool's deposit escrow `escrow`, the token
    owner of `dest` is `user`. On two conditions: `lot` holds, and the Token program's burn of the shares, the order `burn`
    that runs before the payment, changes no token owner of `dest`. -/
def PaysUser (s : SvmState) (burn : Order) (dest escrow : UInt64) (user : Pubkey) (lot : Prop) (m : UInt64 → UInt8) : Prop :=
  dest ≠ escrow → lot → KeepsOwner s (OnInput s (Placed burn)) dest → ownerIn m dest = user

/-- The pool block, in a state with the same words, holds only accounts of the instruction. -/
theorem block_in {s t : SvmState} {arr x : UInt64} (c : Clear s arr 21 x)
    (slot : ∀ j : UInt64, j.toNat < 13 → t.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j)) : Clear t (arr + 8) 13 x :=
  fun j l => by rw [slot j l]; exact block_clear c (by decide) j l

theorem beside_shares {s : SvmState} {block tokens op amount x : UInt64} (c : Clear s block 13 x) (d : Aside tokens x) :
    Beside (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount) x := by
  simp only [Beside, LpPool.shares, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, c _ (by decide)⟩
  · split <;> first | exact c _ (by decide) | exact d
  · split <;> first | exact c _ (by decide) | exact d

theorem redeem_runs {arr way vp pay lock : UInt64} {s : SvmState} {key : Pubkey} (i : Input s arr 21)
    (p : Party s way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 20)))
    (above : way.toNat + 40 ≤ arr.toNat) (vlow : s.stackSp.toNat ≤ vp.toNat) (vhigh : vp.toNat + 64 ≤ way.toNat)
    (room : 1192 ≤ s.stackSp.toNat)
    (ordinary : s.readU64 (vp + Val.ordinary) = s.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply))
    (sh : Shields s key (s.readU64 (arr + 8 * 14))) (own : readPubkey s (s.readU64 (arr + 8 * 14) + 40) = key)
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 11) ∨ x = s.readU64 (arr + 8 * 12)))
    (token : readPubkey s (s.readU64 (arr + 8 * 11) + 8) = tokenProgram) (core : readPubkey s (s.readU64 (arr + 8 * 12) + 8) = coreProgram)
    (ids : key ≠ coreProgram ∧ key ≠ tokenProgram)
    (burns : BurnSupply s (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
      (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount))) (s.readU64 (arr + 8 * 2)))
    (away : LpFees.Apart (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)))
    (poolOwn : readPubkey s (s.readU64 (arr + 8 * 1) + 40) = key) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
    let n := s.readU64 (a 14 + 88 + Req.amount)
    let owed := pay - paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) pay
    let dest := if owed = 0 then a 16 else a 18
    Runs ([Placed (shares P (a 19) 8 n)] ++ payoutTo P dest pay
        (PaysUser s (shares P (a 19) 8 n) dest (a 18) (readPubkey s (a 15 + 8)) (lock ≠ 0 → readPubkey s (a 20 + 40) = key)))
      (fun t => Burned s t key (a 14) (a 2) vp n owed pay (a 20) (a 1) lock) (redeem arr way vp pay lock) s := by
  intro a P n owed dest
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have wl := p.low; have wh := p.high
  have in' (k : UInt64) (l : k.toNat < 21) : Account (a k) := i.acc k l
  have near' (k : UInt64) (l : k.toNat < 21) : Near s (a k) ∧ Near s (a k + 88) := near (in' k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  have p1 : P Blk.shareMint = a 2 := by simp only [P, a, shift]; rfl
  have p10 : P Blk.token = a 11 := by simp only [P, a, shift]; rfl
  have p11 : P Blk.core = a 12 := by simp only [P, a, shift]; rfl
  have apart (j k : UInt64) (lj : j.toNat < 21) (lk : k.toNat < 21) : a j = a k ∨ LpFees.Apart (a j) (a k) := i.apart j k lj lk
  unfold redeem
  refine .next fun r0 u0 d0 => ?_
  have found : u0 = s ∧ r0 = a 14 + 88 := by
    obtain ⟨d1, d2, d3, d4⟩ := bind_ok.mp d0
    obtain ⟨b1, b2⟩ := acc_ok.mp d3
    obtain ⟨b3, b4⟩ := pure_ok.mp d4
    exact ⟨b4.trans b2, by rw [b3, b1]; rfl⟩
  obtain ⟨q1, q2⟩ := found
  subst u0
  subst r0
  clear d0
  refine next_load64 ?_
  refine next_acc ?_
  refine next_acc ?_
  refine next_acc ?_
  refine .next fun got u1 g => ?_
  obtain ⟨quiet1, gv⟩ := owed_ok g p
  subst u1
  change got = owed at gv
  subst got
  clear g
  let Q := PaysUser s (shares P (a 19) 8 n) dest (a 18) (readPubkey s (a 15 + 8)) (lock ≠ 0 → readPubkey s (a 20 + 40) = key)
  -- where the payment is made to the quote account, that account holds quote of the user and is none of the program's
  have holds16 (o0 : owed = 0) (np : pay ≠ 0) : Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) := by
    refine paid_holds (amount := pay) fun none => np ?_
    have q : pay - paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) pay = 0 := o0
    rw [none] at q
    simpa using q
  have away16 (o0 : owed = 0) (np : pay ≠ 0) (k : UInt64) (lk : k.toNat < 21) (mine : readPubkey s (a k + 40) = key) :
      LpFees.Apart (a 16) (a k) :=
    (apart 16 k (by decide) lk).resolve_left fun e => ids.2 (mine.symm.trans (by rw [← e]; exact (holds16 o0 np).1))
  -- everything after the optional locking of shares, from any state that it can leave
  have after_lock (t : SvmState) (lot' : UInt64)
      (stack : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → x.toNat < way.toNat + 32 ∨ way.toNat + 40 ≤ x.toNat →
        t.mem x = s.mem x) (sp : t.stackSp = s.stackSp) (handler : t.cpiHandler = s.cpiHandler)
      (pt : Party t way (a 11) (a 1) (a 15) (a 14) lot')
      (framed : ∀ k : UInt64, k.toNat < 21 → Framed (a k) s t) (kept : Named (a 14) s t)
      (locked : lock ≠ 0 → lot' = a 14 ∧
        (a 20 ≠ a 1 → a 20 ≠ a 14 → LockedLot t (a 20) (a 1) (s.readU64 (a 1 + 88 + Pool.lockedShares)) lock ∧
          LockStays s t (a 20) (a 1)))
      (moved : owed = 0 → pay ≠ 0 → (lock ≠ 0 → readPubkey s (a 20 + 40) = key) →
        readPubkey t (a 16 + 88 + Tok.owner) = readPubkey s (a 16 + 88 + Tok.owner)) :
      Runs ([Placed (shares P (a 19) 8 n)] ++ payoutTo P dest pay Q) (fun t => Burned s t key (a 14) (a 2) vp n owed pay (a 20) (a 1) lock)
        (do
          recordEnd way owed 0
          changeShares (arr + 8) (← acc arr 19) 8 n
          SolanaM.require ((← loadU64 vp Val.ordinary) - (← supply (← acc arr 2)) == n) errAccounting
          withdraw (arr + 8) vp (if owed == 0 then a 16 else a 18) pay
          closeEnded way) t := by
    refine .next fun _ t2 r => ?_
    have silent : t2.cpiHandler = t.cpiHandler := handler_ok r
    have ended := record_ok r pt
    have fr (k : UInt64) (l : k.toNat < 21) : Framed (a k) s t2 :=
      (framed k l).trans (record_framed r pt (in' k l) (apart k 1 l (by decide)) (apart k 14 l (by decide)))
    have h2' : t2.cpiHandler = s.cpiHandler := silent.trans handler
    have sp2 : t2.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t2.stackSp.toNat := by
      have x := ended.1.low; have y := ended.1.room; rw [sp] at x y; omega
    have keep (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) (h : x.toNat + 8 ≤ ACC_MEM_LO.toNat)
        (d : x.toNat + 8 ≤ way.toNat + 32 ∨ way.toNat + 40 ≤ x.toNat) : t2.readU64 x = s.readU64 x := by
      refine (ended.1.r64 (by rw [sp]; omega) h).trans (read64_same (by omega) fun y y1 y2 => stack y (by omega) (by omega) (by omega))
    have slot2 (j : UInt64) (l : j.toNat < 13) : t2.readU64 (arr + 8 + 8 * j) = P j := by
      have e := slot b.high l
      exact keep _ (by omega) (by omega) (.inr (by omega))
    have arr2 (j : UInt64) (l : j.toNat < 21) : t2.readU64 (arr + 8 * j) = a j := by
      have e : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by
        have e8j : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
        rw [plus (by omega), e8j]
      exact keep _ (by omega) (by omega) (.inr (by omega))
    have val2 (o : UInt64) (l : o.toNat ≤ 56) : t2.readU64 (vp + o) = s.readU64 (vp + o) := by
      have e : (vp + o).toNat = vp.toNat + o.toNat := plus (by omega)
      exact keep _ (by omega) (by omega) (.inl (by omega))
    refine next_acc ?_
    rw [arr2 19 (by decide)]
    have b2 : Block t2 (arr + 8) := ⟨by omega, b.high, fun j l => by rw [slot2 j l]; exact b.acc j l⟩
    have burn := shares_full (block := arr + 8) (tokens := a 19) (op := 8) (amount := n) (s := t2) b2 (in' 19 (by decide)) (by omega)
    have order : shares (fun j => t2.readU64 (arr + 8 + 8 * j)) (a 19) 8 n = shares P (a 19) 8 n := by
      simp only [shares]
      rw [slot2 _ (by decide), slot2 _ (by decide), slot2 _ (by decide)]
    rw [order] at burn
    refine .part burn.1 fun _ t3 e => ?_
    obtain ⟨r3, spares, c, ix, infos, m, seeds, q, uc, placed, listed, ran⟩ := burn.2 _ t3 e
    have shareBeside {x : UInt64} (cx : Clear s arr 21 x) : Beside (shares P (a 19) 8 n) x := by
      have z := beside_shares (tokens := a 19) (op := 8) (amount := n) (block_in (t := t2) cx slot2) (cx 19 (by decide))
      rwa [order] at z
    have h3 : t3.cpiHandler = s.cpiHandler := (burn.1.handler e).trans h2'
    have hc : c.cpiHandler = s.cpiHandler := (call_handler ran).symm.trans h3
    have c40 := r3.low; have c41 := r3.room
    have prog : readPubkey c ((shares P (a 19) 8 n).program + 8) = tokenProgram := by
      have z := near (in' 11 (by decide)) (s := t2) (by have := sp2.1; omega)
      rw [show (shares P (a 19) 8 n).program = a 11 from p10, uc.name z.1 (by decide), (fr 11 (by decide)).name (in' 11 (by decide))]
      exact token
    have lower := burns c t3 ix infos m seeds q hc placed prog ran
    have mf := field_high (o := mintSupply) (in' 2 (by decide)) (by decide)
    have supply_c : c.readU64 (a 2 + 88 + mintSupply) = s.readU64 (a 2 + 88 + mintSupply) :=
      (uc.r64 (by omega) (by omega)).trans ((fr 2 (by decide)).supply (in' 2 (by decide)))
    rw [supply_c] at lower
    have b3 := b2.keep r3
    have slot3 (j : UInt64) (l : j.toNat < 13) : t3.readU64 (arr + 8 + 8 * j) = P j := (b2.same r3 l).trans (slot2 j l)
    have arr3 (j : UInt64) (l : j.toNat < 21) : t3.readU64 (arr + 8 * j) = a j := by
      have e : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by
        have e8j : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
        rw [plus (by omega), e8j]
      exact (r3.r64 (by omega) (by omega)).trans (arr2 j l)
    have val3 (o : UInt64) (l : o.toNat ≤ 56) : t3.readU64 (vp + o) = s.readU64 (vp + o) := by
      have e : (vp + o).toNat = vp.toNat + o.toNat := plus (by omega)
      exact (r3.r64 (by omega) (by omega)).trans (val2 o l)
    refine next_load64 <| next_acc <| next_load64 <| next_require fun checked => ?_
    rw [arr3 2 (by decide), val3 _ (by decide), ordinary] at checked
    have burned : n ≤ s.readU64 (a 2 + 88 + mintSupply) ∧ ∃ left : UInt64, left + n = s.readU64 (a 2 + 88 + mintSupply) := by
      have q : s.readU64 (a 2 + 88 + mintSupply) - t3.readU64 (a 2 + 88 + mintSupply) = n := eq_of_beq checked
      have le : n ≤ s.readU64 (a 2 + 88 + mintSupply) := by
        rw [← q, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ lower]; exact Nat.sub_le _ _
      exact ⟨le, s.readU64 (a 2 + 88 + mintSupply) - n, UInt64.sub_add_cancel ..⟩
    have dest_acc : Account (if owed == 0 then a 16 else a 18) := by
      split
      · exact in' 16 (by decide)
      · exact in' 18 (by decide)
    have same : (if owed == 0 then a 16 else a 18) = dest := by simp only [dest, beq_iff_eq]
    have owner (o0 : owed = 0) (np : pay ≠ 0) (lotOwned : lock ≠ 0 → readPubkey s (a 20 + 40) = key)
        (keeps : KeepsOwner s (OnInput s (Placed (shares P (a 19) 8 n))) (a 16)) :
        readPubkey t3 (a 16 + 88 + Tok.owner) = readPubkey s (a 15 + 8) := by
      have a16 := in' 16 (by decide)
      have big := a16.2
      have xe : extent = 10328 := rfl
      have e88 : (a 16 + 88).toNat = (a 16).toNat + 88 := plus (by simp; omega)
      have e120 : (a 16 + 88 + Tok.owner).toNat = (a 16).toNat + 120 := by rw [plus (by simp [Tok.owner]; omega), e88]; rfl
      have fromPool := away16 o0 np 1 (by decide) poolOwn
      have fromRequest := away16 o0 np 14 (by decide) own
      unfold LpFees.Apart at fromPool fromRequest
      have ended2 : readPubkey t2 (a 16 + 88 + Tok.owner) = readPubkey t (a 16 + 88 + Tok.owner) :=
        key_same (by omega) fun y y1 y2 => record_elsewhere r pt y (by omega) (by omega)
      have called : readPubkey c (a 16 + 88 + Tok.owner) = readPubkey t2 (a 16 + 88 + Tok.owner) := by
        have k := above_key (s := t2) (t := c) (fun y l => uc.mem y (by have := sp2.1; omega)) a16 (o := 88 + Tok.owner) (by decide)
        rw [← UInt64.add_assoc] at k
        exact k
      have named : NamesInput s c.mem (callOf c ix infos m seeds q) := by
        refine names_of placed fun seat member writable => ?_
        have at_call (j : UInt64) (l : j.toNat < 21) : memReadPubkey c.mem (a j + 8) = readPubkey s (a j + 8) := by
          have z := near (in' j l) (s := t2) (by have := sp2.1; omega)
          exact (uc.name z.1 (by decide)).trans ((fr j l).name (in' j l))
        simp only [shares, show ((8 : UInt64) == 7) = false from rfl, Bool.false_eq_true, ite_false, List.mem_cons,
          List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact at_call 19 (by decide)
        · dsimp only; rw [p1]; exact at_call 2 (by decide)
        · exact absurd rfl writable
      exact (keeps.owner hc ⟨placed, named⟩ ran a16 (listed.mono fun y member => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp member
        exact shareBeside (i.clear 16 (by decide)) b hb)).trans (called.trans (ended2.trans ((moved o0 np lotOwned).trans (holds16 o0 np).2.2.2.1)))
    have out := withdraw_as (block := arr + 8) (v := vp) (dest := if owed == 0 then a 16 else a 18) (amount := pay) (s := t3)
      (c' := fun m inv => (Placed (moves P dest 7 pay) m inv ∨ Placed (movesPositioned P dest pay) m inv) ∧ Q m)
      b3 dest_acc (by have := sp2.2; have := r3.room; omega) (fun np m j k p => by
        rw [same] at p
        have P3 : ∀ x : UInt64, x.toNat < 13 → (fun j => t3.readU64 (arr + 8 + 8 * j)) x = P x := slot3
        refine ⟨?_, fun other lotOwned keeps => ?_⟩
        · split at p
          · refine .inl ?_
            simp only [moves] at p ⊢
            rw [slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide),
              slot3 _ (by decide), slot3 _ (by decide)] at p
            exact p
          · refine .inr ?_
            simp only [movesPositioned, moves] at p ⊢
            rw [slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide),
              slot3 _ (by decide), slot3 _ (by decide), slot3 _ (by decide)] at p
            exact p
        · have o0 : owed = 0 := Classical.byContradiction fun h => other (by simp only [dest, ite_eq_right h])
          have d16 : dest = a 16 := by simp only [dest, ite_eq_left o0]
          rw [d16] at keeps ⊢
          exact (ownerIn_unwritten k (by have := sp2.1; have := r3.low; omega) (in' 16 (by decide))).trans (owner o0 np lotOwned keeps))
    have list : Runs (payoutTo P dest pay Q)
        (fun t => Ran 776 t3 t ∧ pay ≤ t3.readU64 (vp + Val.capital) ∧
          Spares (movesPositioned (fun i => t3.readU64 (arr + 8 + 8 * i)) (if owed == 0 then a 16 else a 18) pay) t3 t)
        (withdraw (arr + 8) vp (if owed == 0 then a 16 else a 18) pay) t3 := by
      unfold payoutTo
      exact out
    rw [same] at list ⊢
    rw [← List.append_nil (payoutTo P dest pay Q)]
    refine .part list.1 fun _ t4 e4 => .done fun _ t5 e5 => ?_
    obtain ⟨r4, funded, spares4⟩ := list.2 _ t4 e4
    have h4 : t4.cpiHandler = t3.cpiHandler := list.1.handler e4
    have moveBeside {x : UInt64} (cx : Clear s arr 21 x) :
        Beside (movesPositioned (fun i => t3.readU64 (arr + 8 + 8 * i)) dest pay) x :=
      beside_positioned (block_in cx slot3) (by rw [← same]; split <;> first | exact cx 16 (by decide) | exact cx 18 (by decide))
    rw [val3 _ (by decide)] at funded
    have party4 : Party t4 way (a 11) (a 1) (a 15) (a 14) lot' := ((pt.keep ended.1).keep r3).keep r4
    have creates : Creates s t5 key (a 20) (a 1) (a 14) (s.readU64 (a 1 + 88 + Pool.lockedShares)) lock := by
      intro nz ne1 ne14 lsh lown psh pown
      obtain ⟨isRequest, written⟩ := locked nz
      obtain ⟨w, ws⟩ := written ne1 ne14
      have al := in' 20 (by decide); have ap := in' 1 (by decide); have ar := in' 14 (by decide); have ao := in' 15 (by decide)
      have x : extent = 10328 := rfl
      have lp : LpFees.Apart (a 20) (a 1) := (apart 20 1 (by decide) (by decide)).resolve_left ne1
      have lr : LpFees.Apart (a 20) (a 14) := (apart 20 14 (by decide) (by decide)).resolve_left ne14
      have pr : LpFees.Apart (a 14) (a 1) := away
      unfold LpFees.Apart at lp lr pr
      have lb := al.2; have pb := ap.2
      have record (z : UInt64)
          (np : z.toNat < (a 1).toNat + 88 + 560 ∨ (a 1).toNat + 88 + 592 ≤ z.toNat)
          (nr : z.toNat < (a 14).toNat + 88 ∨ (a 14).toNat + 288 ≤ z.toNat) : t2.mem z = t.mem z :=
        record_elsewhere r pt z np nr
      -- the two accounts across the two calls
      have z := near (in' 11 (by decide)) (s := t2) (by have := sp2.1; omega)
      have core2 : readPubkey t2 (a 12 + 8) = coreProgram := ((fr 12 (by decide)).name (in' 12 (by decide))).trans core
      have core3 : readPubkey t3 (a 12 + 8) = coreProgram :=
        (spares.2 (fun x => x = a 11 ∨ x = a 12) (a 12) (burn.1.handler e) (keys.of h2') (.inr rfl) (in' 12 (by decide))
          (shareBeside (i.clear 12 (by decide)))).trans core2
      have isReq : lot' = a 14 := isRequest
      have party : Party t4 way (a 11) (a 1) (a 15) (a 14) (a 14) := isReq ▸ party4
      have carried (y : UInt64) (ay : Account y) (yc : Clear s arr 21 y) (ysh : Shields s key y) (yown : readPubkey t2 (y + 40) = key) :
          Steps.Kept y t2 t4 := by
        have k3 : Steps.Kept y t2 t3 := by
          refine spares.1 key y (burn.1.handler e) (ysh.of h2') ay (shareBeside yc) ?_ yown ?_
          · rw [show (shares P (a 19) 8 n).program = a 11 from p10]; exact z.1
          · rw [show (shares P (a 19) 8 n).program = a 11 from p10, (fr 11 (by decide)).name (in' 11 (by decide)), token]
            exact Ne.symm ids.2
        have z' := near (in' 12 (by decide)) (s := t3) (by omega)
        have prog : (movesPositioned (fun j => t3.readU64 (arr + 8 + 8 * j)) (if owed == 0 then a 16 else a 18) pay).program = a 12 :=
          (slot3 _ (by decide)).trans p11
        rw [same] at prog
        have k4 : Steps.Kept y t3 t4 := by
          refine spares4.1 key y h4 (ysh.of h3) ay (moveBeside yc) (by rw [prog]; exact z'.1) ((k3.owner ay.2).trans yown) ?_
          rw [prog, core3]; exact Ne.symm ids.1
        exact k3.trans k4
      have lotKept := carried (a 20) al (i.clear 20 (by decide)) lsh (((fr 20 (by decide)).owner al).trans lown)
      have poolKept := carried (a 1) ap (i.clear 1 (by decide)) psh (((fr 1 (by decide)).owner ap).trans pown)
      -- one byte of the lot's data or of the pool's locked shares, from the locking to the end
      have byte (y : UInt64) (ay : Account y) (ky : Steps.Kept y t2 t4) (c : UInt64) (lo' : y.toNat + 88 ≤ c.toNat) (hi : c.toNat < y.toNat + 720)
          (np : c.toNat < (a 1).toNat + 88 + 560 ∨ (a 1).toNat + 88 + 592 ≤ c.toNat)
          (nr : c.toNat < (a 14).toNat ∨ (a 14).toNat + extent ≤ c.toNat)
          (no : c.toNat < (a 15).toNat + 72 ∨ (a 15).toNat + 80 ≤ c.toNat) : t5.mem c = t.mem c := by
        refine (closed_elsewhere e5 party c nr no).trans ((ky.mem c ⟨by omega, by omega, by omega⟩).trans (record c np ?_))
        omega
      have word (y : UInt64) (ay : Account y) (ky : Steps.Kept y t2 t4) (o : UInt64) (l : o.toNat ≤ 608)
          (np : y.toNat + 88 + o.toNat + 8 ≤ (a 1).toNat + 88 + 560 ∨ (a 1).toNat + 88 + 592 ≤ y.toNat + 88 + o.toNat)
          (nr : LpFees.Apart y (a 14)) (no : y = a 15 ∨ LpFees.Apart y (a 15)) : t5.readU64 (y + 88 + o) = t.readU64 (y + 88 + o) := by
        have e := data_word (o := o) ay (by omega)
        have yb := ay.2
        unfold LpFees.Apart at nr no
        refine read64_same (by omega) fun c c1 c2 => byte y ay ky c (by omega) (by omega) (by omega) (by omega) ?_
        rcases no with rfl | no <;> omega
      have lotOwner : a 20 = a 15 ∨ LpFees.Apart (a 20) (a 15) := apart 20 15 (by decide) (by decide)
      have poolOwner : a 1 = a 15 ∨ LpFees.Apart (a 1) (a 15) := apart 1 15 (by decide) (by decide)
      have lotWord (o : UInt64) (l : o.toNat ≤ 96) : t5.readU64 (a 20 + 88 + o) = t.readU64 (a 20 + 88 + o) :=
        word (a 20) al lotKept o (by omega) (by omega) lr lotOwner
      have poolWord : t5.readU64 (a 1 + 88 + Pool.lockedShares) = t.readU64 (a 1 + 88 + Pool.lockedShares) :=
        word (a 1) ap poolKept _ (by decide) (.inl (by change (a 1).toNat + 88 + 504 + 8 ≤ _; omega))
          ((apart 1 14 (by decide) (by decide)).resolve_left fun q => by
            rw [← q] at pr; omega) poolOwner
      have poolOther (o : UInt64) (l : o.toNat = 512 ∨ o.toNat = 608) : t5.readU64 (a 1 + 88 + o) = t.readU64 (a 1 + 88 + o) :=
        word (a 1) ap poolKept o (by omega) (by omega)
          ((apart 1 14 (by decide) (by decide)).resolve_left fun q => by
            rw [← q] at pr; omega) poolOwner
      exact ⟨⟨(lotWord _ (by decide)).trans w.start, (lotWord _ (by decide)).trans w.lock_,
        (congrArg UInt64.toNat poolWord).trans w.counted⟩,
        (poolOther _ (.inl rfl)).trans ws.epoch, (poolOther _ (.inr rfl)).trans ws.unpaid,
        (lotWord _ (by decide)).trans ws.lotEpoch⟩
    suffices h : owed ≠ 0 → Owes t4 (a 14) owed 0 ∧ Named (a 14) s t4 from
      ⟨creates, burned, funded, fun nz => (ended_ok e5 party4).2 _ _ (h nz).1, fun nz => (h nz).2.trans (ended_named e5 party4 (h nz).1)⟩
    intro nz
    have owes2 := ended.2 (.inl nz)
    have a14 := in' 14 (by decide)
    have carried {x y : SvmState} (k : Steps.Kept (a 14) x y) (o : Owes x (a 14) owed 0) : Owes y (a 14) owed 0 :=
      ⟨(k.byte a14.2 (by decide)).trans o.1, (k.word a14.2 (by decide)).trans o.2.1, (k.word a14.2 (by decide)).trans o.2.2⟩
    have own2 : readPubkey t2 (a 14 + 40) = key := ((fr 14 (by decide)).owner a14).trans own
    have core2 : readPubkey t2 (a 12 + 8) = coreProgram := ((fr 12 (by decide)).name (in' 12 (by decide))).trans core
    have k3 : Steps.Kept (a 14) t2 t3 := by
      have z := near (in' 11 (by decide)) (s := t2) (by have := sp2.1; omega)
      refine spares.1 key (a 14) (burn.1.handler e) (sh.of h2') a14 (shareBeside (i.clear 14 (by decide))) ?_ own2 ?_
      · rw [show (shares P (a 19) 8 n).program = a 11 from p10]; exact z.1
      · rw [show (shares P (a 19) 8 n).program = a 11 from p10, (fr 11 (by decide)).name (in' 11 (by decide)), token]
        exact Ne.symm ids.2
    have core3 : readPubkey t3 (a 12 + 8) = coreProgram := by
      refine (spares.2 (fun x => x = a 11 ∨ x = a 12) (a 12) (burn.1.handler e) (keys.of h2') (.inr rfl) (in' 12 (by decide))
        (shareBeside (i.clear 12 (by decide)))).trans core2
    have k4 : Steps.Kept (a 14) t3 t4 := by
      have z := near (in' 12 (by decide)) (s := t3) (by omega)
      have prog : (movesPositioned (fun j => t3.readU64 (arr + 8 + 8 * j)) (if owed == 0 then a 16 else a 18) pay).program = a 12 :=
        (slot3 _ (by decide)).trans p11
      rw [same] at prog
      refine spares4.1 key (a 14) h4 (sh.of h3) a14 (moveBeside (i.clear 14 (by decide))) (by rw [prog]; exact z.1) ((k3.owner a14.2).trans own2) ?_
      rw [prog, core3]; exact Ne.symm ids.1
    exact ⟨carried k4 (carried k3 owes2),
      ((kept.trans (record_named r pt away)).trans (named_kept a14 k3)).trans (named_kept a14 k4)⟩
  change Runs _ _ _ s
  by_cases z : lock = 0
  · have skip : ¬ (lock != 0) = true := by simp [z]
    rw [ite_eq_right skip]
    exact after_lock s (a 20) (fun _ _ _ _ => rfl) rfl rfl p (fun k _ => Framed.refl _ _) (Named.refl _ _) (fun nz => absurd z nz)
      (fun _ _ _ => rfl)
  · have go : (lock != 0) = true := by simpa using z
    rw [ite_eq_left go]
    refine .next fun _ t e => ?_
    obtain ⟨locked, pt, framed, kept, owners⟩ := lock_ok e p i rfl rfl
    refine after_lock t (a 14) locked.stack locked.sp locked.handler pt (fun k l => ?_) (kept away) (fun _ => ⟨rfl, fun ne _ => ?_⟩)
      (fun o0 np lotOwned => owners (a 16) (in' 16 (by decide)) (away16 o0 np 1 (by decide) poolOwn)
        (away16 o0 np 20 (by decide) (lotOwned z)))
    · exact framed (a k) (in' k l) (apart k 1 l (by decide)) (apart k 20 l (by decide))
    · exact ⟨lock_written e p rfl ((apart 20 1 (by decide) (by decide)).resolve_left ne),
        lock_stays e p rfl ((apart 20 1 (by decide) (by decide)).resolve_left ne)⟩

/-! ### The redemption quotient writes only its own block -/

instance (p x : UInt64) : Silent (productFits p x) := by silent [productFits]
instance (p x : UInt64) : Reads (productFits p x) := by only_reads [productFits]

theorem search_same {p low high r : UInt64} {s t : SvmState} (h : searchQuotient p low high s = .ok r t) : t = s := by
  unfold searchQuotient at h
  split at h
  · rename_i lt
    obtain ⟨fit, u, a, h⟩ := bind_ok.mp h
    obtain rfl := (reads a).symm
    split at h
    · exact search_same h
    · exact search_same h
  · exact (pure_ok.mp h).2
termination_by high.toNat - low.toNat
decreasing_by
  · exact search_up (by assumption)
  · exact search_down (by assumption)

theorem search_silent (p low high : UInt64) : Silent (searchQuotient p low high) := by
  unfold searchQuotient
  split
  · refine @silent_bind _ _ _ _ inferInstance (fun fits => ?_)
    split
    · exact search_silent ..
    · exact search_silent ..
  · infer_instance
termination_by high.toNat - low.toNat
decreasing_by
  · exact search_up (by assumption)
  · exact search_down (by assumption)

instance (p low high : UInt64) : Silent (searchQuotient p low high) := search_silent p low high
instance (x a b c d : UInt64) : Silent (payableShares x a b c d) := by silent [payableShares]

theorem payable_uses {x a b c d r : UInt64} {s t : SvmState} (h : payableShares x a b c d s = .ok r t) (room : 40 ≤ s.stackSp.toNat) :
    Uses 40 s t := by
  unfold payableShares at h
  obtain ⟨terms, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : (40 : UInt64).toNat = 40 := rfl
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  split at h
  · rw [(pure_ok.mp h).2]; exact us
  dsimp only at h
  split at h
  · rw [(pure_ok.mp h).2]; exact us
  split at h
  · rw [(pure_ok.mp h).2]; exact us
  obtain ⟨_, t1, w1, h⟩ := bind_ok.mp h
  obtain ⟨_, t2, w2, h⟩ := bind_ok.mp h
  obtain ⟨_, t3, w3, h⟩ := bind_ok.mp h
  obtain ⟨_, t4, w4, h⟩ := bind_ok.mp h
  obtain ⟨_, t5, w5, h⟩ := bind_ok.mp h
  have q := search_same h
  have q1 := store64_ok.mp w1; have q2 := store64_ok.mp w2; have q3 := store64_ok.mp w3; have q4 := store64_ok.mp w4
  have q5 := store64_ok.mp w5
  have fit : terms.toNat + 40 < 2 ^ 64 := by omega
  have u1 : Wrote terms.toNat 40 s0 t1 := by rw [q1]; exact in64 (by decide) fit
  have u2 : Wrote terms.toNat 40 t1 t2 := by rw [q2]; exact in64 (by decide) fit
  have u3 : Wrote terms.toNat 40 t2 t3 := by rw [q3]; exact in64 (by decide) fit
  have u4 : Wrote terms.toNat 40 t3 t4 := by rw [q4]; exact in64 (by decide) fit
  have u5 : Wrote terms.toNat 40 t4 t5 := by rw [q5]; exact in64 (by decide) fit
  rw [q]
  exact us.wrote ((((u1.also u2).also u3).also u4).also u5) (by omega)

/-! ### A request of no shares -/

theorem quotient_zero (b d : UInt64) : quotient 0 b d = 0 := by
  have h : productHigh 0 b = 0 := by simp [productHigh]
  unfold quotient
  rw [h]
  simp

theorem payable_zero {o t e q r : UInt64} {s u : SvmState} (h : payableShares 0 o t e q s = .ok r u) : r = 0 := by
  unfold payableShares at h
  obtain ⟨terms, s0, al, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h
  · exact (pure_ok.mp h).1
  split at h
  · exact (pure_ok.mp h).1
  split at h
  · rw [quotient_zero] at h; exact (pure_ok.mp h).1
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  unfold searchQuotient at h
  rw [dite_eq_right (show ¬ (0 : UInt64) < 0 by decide)] at h
  exact (pure_ok.mp h).1

/-! ### The execution of a redemption, from the pool's values on -/

/-- The request at `x` still has the owner program and names the user that it had and named in `s`. -/
def SameNames (s t : SvmState) (x : UInt64) : Prop :=
  readPubkey t (x + 40) = readPubkey s (x + 40) ∧ readPubkey t (x + 88 + Req.user) = readPubkey s (x + 88 + Req.user)

/-- What a redemption pays. `s` is the state that holds the request; `supply` is the supply of the share mint, `T` the
    total of shares, `E` the equity, `capital` the capital of the pool's portfolio, `Q` the quote a payout may take and
    `R` the pending profit, as the program read them. `n` is the number of shares of the request, `x` the number that is
    paid, `pay` the money. -/
structure Priced (s t : SvmState) (request supply T E capital Q R dest quoteAcc escrow n x pay : UInt64) (holds recorded : Prop) :
    Prop where
  /-- The program's check of the burn passed: the burned shares were a part of the supply, not above `T`. -/
  burned : n ≤ supply ∧ n ≤ T
  /-- `x` is what `payableShares` computes: `min n (floor (n Q T / (supply E)))`, and `n` when `E` is zero. -/
  calculated : x.toNat = LpModel.payable n.toNat supply.toNat T.toNat E.toNat Q.toNat
  /-- The part that is paid is a part of the shares, and the payment is exactly its part of `E`, rounded down, so never more
      than the part of all the shares. The other `n - x` shares are the locked ones. -/
  part : x.toNat ≤ n.toNat ∧ pay.toNat = x.toNat * E.toNat / T.toNat ∧ pay.toNat ≤ n.toNat * E.toNat / T.toNat
  /-- The pending profit that the paid shares leave behind is within what the request allows. -/
  forfeit : x.toNat * R.toNat / T.toNat ≤ (s.readU64 (request + 88 + Req.maxForfeit)).toNat
  /-- Shares are locked only if the request allows it. -/
  locked : n - x ≠ 0 → (s.readU8 (request + 88 + Req.flags)).toUInt64 &&& 4 = 0
  funded : pay ≤ capital
  /-- What is written for the shares that do not leave (`Creates`). -/
  written : recorded
  /-- At least what the request asked for, and zero only if the request allowed it. -/
  asked : s.readU64 (request + 88 + Req.minOut) ≤ pay ∧ (pay = 0 → (s.readU8 (request + 88 + Req.flags)).toUInt64 &&& 1 ≠ 0)
  /-- The money goes to the account fixed in the request, which the user owned as usable when the program looked, or it
      stays in the pool's deposit escrow and the request records it as owed, still a request of the same owner program
      that names the same user. -/
  dest : (dest = quoteAcc ∧ holds) ∨ (dest = escrow ∧ Owes t request pay 0 ∧ SameNames s t request) ∨ pay = 0

theorem redemption_runs {arr way vp : UInt64} {s : SvmState} {key : Pubkey} (i : Input s arr 21)
    (p : Party s way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14))
      (s.readU64 (arr + 8 * 20)))
    (above : way.toNat + 40 ≤ arr.toNat) (vlow : s.stackSp.toNat ≤ vp.toNat) (vhigh : vp.toNat + 64 ≤ way.toNat)
    (room : 1232 ≤ s.stackSp.toNat)
    (ordinary : s.readU64 (vp + Val.ordinary) = s.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply))
    (total : (s.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply)).toNat ≤ (s.readU64 (vp + Val.total)).toNat)
    (sh : Shields s key (s.readU64 (arr + 8 * 14))) (own : readPubkey s (s.readU64 (arr + 8 * 14) + 40) = key)
    (kind : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) ≠ 0)
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 11) ∨ x = s.readU64 (arr + 8 * 12)))
    (token : readPubkey s (s.readU64 (arr + 8 * 11) + 8) = tokenProgram) (core : readPubkey s (s.readU64 (arr + 8 * 12) + 8) = coreProgram)
    (ids : key ≠ coreProgram ∧ key ≠ tokenProgram)
    (burns : BurnSupply s (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
      (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount))) (s.readU64 (arr + 8 * 2)))
    (away : LpFees.Apart (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)))
    (poolOwn : readPubkey s (s.readU64 (arr + 8 * 1) + 40) = key)
    -- the names under which the orders are stated: the runtime, the burn, the user and a condition on the shares paid
    (rt : SvmState) (hrt : s.cpiHandler = rt.cpiHandler) (burn : Order)
    (hkeys : ∀ j : UInt64, j = 2 ∨ j = 19 → readPubkey s (s.readU64 (arr + 8 * j) + 8) = readPubkey rt (s.readU64 (arr + 8 * j) + 8))
    (hburn : shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
      (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount)) = burn)
    (user : Pubkey) (huser : readPubkey s (s.readU64 (arr + 8 * 15) + 8) = user) (lotOk : UInt64 → Prop)
    (hlot : ∀ x, lotOk x → s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x ≠ 0 →
      (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.flags)).toUInt64 &&& 4 = 0 → readPubkey s (s.readU64 (arr + 8 * 20) + 40) = key) :
    let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
    let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
    let n := s.readU64 (a 14 + 88 + Req.amount)
    ∃ l, Runs l (fun t =>
        (∃ back, l = paidTo ⟨a 11, a 19, a 2, a 17, a 1, back⟩ user ∧ (back = n ∨ back = 0) ∧
          LpReturn.Kept t (a 14) (s.readU8 (a 14 + 88 + Req.kind)) (n - back) ∧ (n - back ≠ 0 → SameNames s t (a 14))) ∨
        (∃ x pay dest, l = Placed (shares P (a 19) 8 n) :: payoutTo P dest pay (PaysUser rt burn dest (a 18) user (lotOk x)) ∧
          Priced s t (a 14) (s.readU64 (a 2 + 88 + mintSupply)) (s.readU64 (vp + Val.total)) (s.readU64 (vp + Val.equity))
            (s.readU64 (vp + Val.capital)) (s.readU64 (vp + Val.available)) (s.readU64 (vp + Val.profit)) dest (a 16) (a 18) n x pay
            (Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)))
            (Creates s t key (a 20) (a 1) (a 14) (s.readU64 (a 1 + 88 + Pool.lockedShares)) (n - x))))
      (executeRedemption arr way (s.readU64 (arr + 8 * 14) + 88) vp) s := by
  intro a P n
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have wl := p.low; have wh := p.high
  have in' (k : UInt64) (l : k.toNat < 21) : Account (a k) := i.acc k l
  have near' (k : UInt64) (l : k.toNat < 21) : Near s (a k) ∧ Near s (a k + 88) := near (in' k l) top
  unfold executeRedemption
  refine chooses fun r0 u0 d0 => ?_
  obtain ⟨e1, q1⟩ := load64_ok.mp d0
  subst u0
  refine chooses fun total' u0 d0 => ?_
  obtain ⟨e2, q2⟩ := load64_ok.mp d0
  subst u0
  refine chooses fun equity u0 d0 => ?_
  obtain ⟨e3, q3⟩ := load64_ok.mp d0
  subst u0
  refine chooses fun ord u0 d0 => ?_
  obtain ⟨e4, q4⟩ := load64_ok.mp d0
  subst u0
  refine chooses fun avail u0 d0 => ?_
  obtain ⟨e5, q5⟩ := load64_ok.mp d0
  subst u0
  refine chooses fun x t ex => ?_
  have us := payable_uses ex (by omega)
  have r1 : r0 = n := e1
  subst r0
  have eT : total' = s.readU64 (vp + Val.total) := e2
  have eE : equity = s.readU64 (vp + Val.equity) := e3
  have eA : ord = s.readU64 (a 2 + 88 + mintSupply) := e4.trans ordinary
  have ut := us.low; have ur := us.room
  have pt : Party t way (a 11) (a 1) (a 15) (a 14) (a 20) := p.keep us.ran
  have at' (k o : UInt64) (l : k.toNat < 21) (h : o.toNat ≤ 4096) : t.readU64 (a k + 88 + o) = s.readU64 (a k + 88 + o) :=
    us.word (near' k l).2 h
  have val (o : UInt64) (l : o.toNat ≤ 56) : t.readU64 (vp + o) = s.readU64 (vp + o) := by
    have e : (vp + o).toNat = vp.toNat + o.toNat := plus (by omega)
    exact us.r64 (by omega) (by omega)
  refine chooses fun forfeit u0 d0 => ?_
  obtain ⟨e6, q6⟩ := load64_ok.mp d0
  subst u0
  have handler : t.cpiHandler = s.cpiHandler := handler_ok ex
  have supplyT : t.readU64 (a 2 + 88 + mintSupply) = s.readU64 (a 2 + 88 + mintSupply) := at' 2 _ (by decide) (by decide)
  have slot (j : UInt64) (l : j.toNat < 21) : t.readU64 (arr + 8 * j) = a j := i.same us.ran j l
  have input : Input t arr 21 := ⟨by omega, i.high, fun j l => by rw [slot j l]; exact in' j l,
    fun j k lj lk => by rw [slot j lj, slot k lk]; exact i.apart j k lj lk⟩
  have named (k : UInt64) (l : k.toNat < 21) : readPubkey t (a k + 8) = readPubkey s (a k + 8) := us.name (near' k l).1 (by decide)
  dsimp only
  refine chooses fun flags u0 d0 => ?_
  obtain ⟨f1, q11⟩ := load8_ok.mp d0
  subst u0
  refine chooses fun least u0 d0 => ?_
  obtain ⟨m1, q12⟩ := load64_ok.mp d0
  subst u0
  refine chooses fun most u0 d0 => ?_
  obtain ⟨m3, q13⟩ := load64_ok.mp d0
  subst u0
  have eF : flags = s.readU8 (a 14 + 88 + Req.flags) := f1.trans (us.byte (near' 14 (by decide)).2 (by decide))
  have eM : least = s.readU64 (a 14 + 88 + Req.minOut) := m1.trans (at' 14 _ (by decide) (by decide))
  have eM' : most = s.readU64 (a 14 + 88 + Req.maxForfeit) := m3.trans (at' 14 _ (by decide) (by decide))
  split
  · -- the whole request goes back
    have knd : t.readU8 (a 14 + 88 + Req.kind) = s.readU8 (a 14 + 88 + Req.kind) := us.byte (near' 14 (by decide)).2 (by decide)
    unfold returnAsset
    refine chooses fun k u0 d0 => ?_
    obtain ⟨k1, q14⟩ := load8_ok.mp d0
    subst u0
    have nz : ¬ (k == 0) = true := by
      rw [beq_iff_eq, k1]; change t.readU8 (a 14 + 88 + Req.kind) ≠ 0; rw [knd]; exact kind
    rw [ite_eq_right nz]
    refine chooses fun escrow u0 d0 => ?_
    obtain ⟨b1, q15⟩ := acc_ok.mp d0
    subst u0
    refine chooses fun dest u0 d0 => ?_
    obtain ⟨b2, q16⟩ := acc_ok.mp d0
    subst u0
    refine chooses fun mint u0 d0 => ?_
    obtain ⟨b3, q17⟩ := acc_ok.mp d0
    subst u0
    rw [b1, b2, b3, slot 19 (by decide), slot 17 (by decide), slot 2 (by decide)]
    have back := back_runs (escrow := a 19) (dest := a 17) (mint := a 2) pt (by omega) (by omega) (in' 19 (by decide))
      (in' 17 (by decide)) (in' 2 (by decide))
      (fun h => by
        have k := paid_holds h
        have other (y : UInt64) (l : y.toNat < 21) (mine : readPubkey t (a y + 40) = key) : LpFees.Apart (a 17) (a y) :=
          (i.apart 17 y (by decide) l).resolve_left fun e => ids.2 (mine.symm.trans (by
            have q : a 17 = a y := e
            rw [← q]; exact k.1))
        exact ⟨other 1 (by decide) ((us.name (near' 1 (by decide)).1 (by decide)).trans poolOwn),
          other 14 (by decide) ((us.name (near' 14 (by decide)).1 (by decide)).trans own)⟩)
    dsimp only at back
    have amount : t.readU64 (a 14 + 88 + Req.amount) = n := at' 14 _ (by decide) (by decide)
    rw [amount, knd, named 15 (by decide), huser] at back
    refine ⟨_, back.1, fun r v e => .inl ⟨_, rfl, ?_, (back.2 r v e).1,
      fun nz => ((named_uses (in' 14 (by decide)) top us).trans ((back.2 r v e).2 nz away)).keys (in' 14 (by decide))⟩⟩
    exact LpReturn.paid_or
  · rename_i go
    have decided : redemptionReturns (shareOf x equity total') (n - x) (shareOf x forfeit total') least most flags.toUInt64 = false := by
      rw [Bool.not_eq_true] at go; exact go
    have accepted := LpModel.executed_redemption _ _ _ _ _ _ decided
    have slotP (j : UInt64) (l : j.toNat < 13) : t.readU64 (arr + 8 + 8 * j) = P j := by
      have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
      simp only [P, shift]; exact slot (j + 1) (by omega)
    have burnsT : BurnSupply t (shares (fun j => t.readU64 (arr + 8 + 8 * j)) (t.readU64 (arr + 8 * 19)) 8
        (t.readU64 (t.readU64 (arr + 8 * 14) + 88 + Req.amount))) (t.readU64 (arr + 8 * 2)) := by
      have order : shares (fun j => t.readU64 (arr + 8 + 8 * j)) (a 19) 8 n = shares P (a 19) 8 n := by
        simp only [LpPool.shares]
        rw [slotP _ (by decide), slotP _ (by decide), slotP _ (by decide)]
      rw [slot 19 (by decide), slot 14 (by decide), slot 2 (by decide), at' 14 _ (by decide) (by decide), order]
      intro u v ix infos m seeds q h
      exact burns u v ix infos m seeds q (h.trans handler)
    have run := redeem_runs (arr := arr) (way := way) (vp := vp) (pay := shareOf x equity total') (lock := n - x) (s := t) (key := key)
      input
      (by rw [slot 11 (by decide), slot 1 (by decide), slot 15 (by decide), slot 14 (by decide), slot 20 (by decide)]; exact pt)
      above (by omega) vhigh (by omega)
      (by rw [val _ (by decide), slot 2 (by decide), supplyT]; exact ordinary)
      (by rw [slot 14 (by decide)]; exact sh.of handler)
      (by rw [slot 14 (by decide), us.name (near' 14 (by decide)).1 (by decide)]; exact own)
      (by rw [slot 11 (by decide), slot 12 (by decide)]; exact keys.of handler)
      (by rw [slot 11 (by decide), named 11 (by decide)]; exact token)
      (by rw [slot 12 (by decide), named 12 (by decide)]; exact core)
      ids burnsT (by rw [slot 14 (by decide), slot 1 (by decide)]; exact away)
      (by rw [slot 1 (by decide), us.name (near' 1 (by decide)).1 (by decide)]; exact poolOwn)
    have order : shares (fun j => t.readU64 (arr + 8 + 8 * j)) (a 19) 8 n = shares P (a 19) 8 n := by
      simp only [LpPool.shares]
      rw [slotP _ (by decide), slotP _ (by decide), slotP _ (by decide)]
    have held : paid t (a 16) (readPubkey t (a 10 + 8)) (readPubkey t (a 15 + 8)) (shareOf x equity total') =
        paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (shareOf x equity total') := by
      rw [named 10 (by decide), named 15 (by decide)]
      exact LpReturn.paid_same us (near' 16 (by decide))
    have s14 := slot 14 (by decide); have s16 := slot 16 (by decide); have s18 := slot 18 (by decide)
    have s19 := slot 19 (by decide); have s10 := slot 10 (by decide); have s15 := slot 15 (by decide)
    have s2 := slot 2 (by decide); have am := at' 14 Req.amount (by decide) (by decide)
    simp only [a] at s14 s16 s18 s19 s10 s15 s2 am held order
    simp only [s14, s16, s18, s19, s10, s15, s2, am, held,
      payoutTo_congr (P := fun j => t.readU64 (arr + 8 + 8 * j)) (R := P) slotP] at run
    rw [order] at run
    -- what the program knows of the request and of the reserved lot gives the conditions that the order was given with
    generalize hD : (if shareOf x equity total' - paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (shareOf x equity total') = 0 then a 16 else a 18) = D at run
    have listed : Makes (Placed (shares P (a 19) 8 n) :: payoutTo P D (shareOf x equity total')
        (PaysUser rt burn D (a 18) user (lotOk x))) (redeem arr way vp (shareOf x equity total') (n - x)) t := by
      have shape : Makes (Placed (shares P (a 19) 8 n) :: payoutTo P D (shareOf x equity total')
          (PaysUser t (shares P (a 19) 8 n) D (a 18) (readPubkey t (a 15 + 8)) (n - x ≠ 0 → readPubkey t (t.readU64 (arr + 8 * 20) + 40) = key)))
          (redeem arr way vp (shareOf x equity total') (n - x)) t := run.1
      refine makes_weaker shape (.cons (fun _ _ h => h) (payoutTo_weaker P D (shareOf x equity total') fun m q other lot keeps => ?_))
      have q' := q other (fun nz => by
        have e := hlot x lot nz (by rw [← eF]; exact accepted.2.2.2 nz)
        rw [slot 20 (by decide), us.name (near' 20 (by decide)).1 (by decide)]
        exact e) (by
        have burned : shares P (a 19) 8 n = burn := hburn
        rw [← burned] at keeps
        refine (keeps.of (handler.trans hrt)).fewer fun mem inv ⟨placed, names⟩ => ⟨placed, fun meta' member writable => ?_⟩
        refine (names meta' member writable).trans ?_
        obtain ⟨-, len, metas, -⟩ := placed
        rw [len, metas] at member
        obtain ⟨seat, inside, rfl⟩ := List.mem_map.mp member
        have both (j : UInt64) (which : j = 2 ∨ j = 19) : readPubkey t (a j + 8) = readPubkey rt (a j + 8) :=
          (named j (by rcases which with rfl | rfl <;> decide)).trans (hkeys j which)
        have p1 : P Blk.shareMint = a 2 := by simp only [P, a, shift]; rfl
        simp only [shares, show ((8 : UInt64) == 7) = false from rfl, Bool.false_eq_true, ite_false, List.mem_cons,
          List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl
        · exact both 19 (.inr rfl)
        · simp only [seen, p1]; exact both 2 (.inl rfl)
        · cases writable)
      rw [named 15 (by decide), huser] at q'
      exact q'
    refine ⟨_, listed, fun r v e => .inr ⟨x, shareOf x equity total', D, rfl, ?_⟩⟩
    rw [← hD]
    have h := run.2 r v e
    have burned : n ≤ s.readU64 (a 2 + 88 + mintSupply) := by
      have q := h.burned.1
      rw [supplyT] at q
      exact q
    have inT : n ≤ s.readU64 (vp + Val.total) :=
      UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp burned) total)
    have value : x.toNat = LpModel.payable n.toNat (s.readU64 (a 2 + 88 + mintSupply)).toNat (s.readU64 (vp + Val.total)).toNat
          (s.readU64 (vp + Val.equity)).toNat (s.readU64 (vp + Val.available)).toNat ∧ x.toNat ≤ n.toNat ∧
        (shareOf x equity total').toNat = x.toNat * (s.readU64 (vp + Val.equity)).toNat / (s.readU64 (vp + Val.total)).toNat ∧
        (shareOf x forfeit total').toNat = x.toNat * (s.readU64 (vp + Val.profit)).toNat / (s.readU64 (vp + Val.total)).toNat := by
      have eR : forfeit = s.readU64 (vp + Val.profit) := e6.trans (val _ (by decide))
      by_cases nz : n = 0
      · have zero : x = 0 := by
          rw [show s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) = 0 from nz] at ex
          exact payable_zero ex
        have none (b : UInt64) : shareOf 0 b total' = 0 := quotient_zero _ _
        have payable0 (A T E Q : Nat) : LpModel.payable 0 A T E Q = 0 := by unfold LpModel.payable; split <;> simp
        rw [zero, nz, none, none]
        exact ⟨(payable0 _ _ _ _).symm, Nat.le_refl _, by simp, by simp⟩
      have positive : 0 < n.toNat := Nat.pos_of_ne_zero fun z => nz (UInt64.toNat.inj z)
      have supplied : 0 < ord.toNat := by rw [eA]; exact Nat.lt_of_lt_of_le positive (UInt64.le_iff_toNat_le.mp burned)
      obtain ⟨y, v', ran, exact'⟩ := LpModel.payable_exact n ord total' equity avail s supplied (by omega)
      rw [ex] at ran
      cases ran
      have below : x.toNat ≤ n.toNat := by
        rw [exact']; unfold LpModel.payable; split
        · exact Nat.le_refl _
        · exact Nat.min_le_left ..
      have some' : 0 < total'.toNat := by rw [eT]; exact Nat.lt_of_lt_of_le positive (UInt64.le_iff_toNat_le.mp inT)
      have fits : x.toNat ≤ total'.toNat := by rw [eT]; exact Nat.le_trans below (UInt64.le_iff_toNat_le.mp inT)
      have paidValue := LpModel.share_exact x equity total' some' fits
      have lost := LpModel.share_exact x forfeit total' some' fits
      rw [eE, eT] at paidValue
      rw [eR, eT] at lost
      refine ⟨?_, below, ?_, ?_⟩
      · rw [exact', eA, eT, eE, show avail = s.readU64 (vp + Val.available) from e5]
      · rw [eE, eT]; exact paidValue
      · rw [eR, eT]; exact lost
    have part : x.toNat ≤ n.toNat ∧
        (shareOf x equity total').toNat = x.toNat * (s.readU64 (vp + Val.equity)).toNat / (s.readU64 (vp + Val.total)).toNat ∧
        (shareOf x equity total').toNat ≤ n.toNat * (s.readU64 (vp + Val.equity)).toNat / (s.readU64 (vp + Val.total)).toNat :=
      ⟨value.2.1, value.2.2.1, Nat.le_trans (Nat.le_of_eq value.2.2.1) (Nat.div_le_div_right (Nat.mul_le_mul_right _ value.2.1))⟩
    have written : Creates s v key (a 20) (a 1) (a 14) (s.readU64 (a 1 + 88 + Pool.lockedShares)) (n - x) :=
      fun nz ne1 ne14 lsh lown psh pown => by
        have q := h.creates
        rw [slot 20 (by decide), slot 1 (by decide), at' 1 Pool.lockedShares (by decide) (by decide)] at q
        obtain ⟨locked, stays⟩ := q nz ne1 ne14 (lsh.of handler) ((us.name (near' 20 (by decide)).1 (by decide)).trans lown)
          (psh.of handler) ((us.name (near' 1 (by decide)).1 (by decide)).trans pown)
        exact ⟨locked, stays.epoch.trans (at' 1 _ (by decide) (by decide)), stays.unpaid.trans (at' 1 _ (by decide) (by decide)),
          stays.lotEpoch.trans (at' 1 _ (by decide) (by decide))⟩
    refine ⟨⟨burned, inT⟩, value.1, part, ?_, ?_, ?_, written, ?_, ?_⟩
    · have q := UInt64.le_iff_toNat_le.mp accepted.1
      rw [value.2.2.2, eM'] at q
      exact q
    · intro nz
      have q := accepted.2.2.2 nz
      rw [← eF]
      exact q
    · have q := h.funded
      rw [val _ (by decide)] at q
      exact q
    · rw [← eF, ← eM]; exact ⟨accepted.2.1, accepted.2.2.1⟩
    · by_cases own' : Holds s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8))
      · have all : paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (shareOf x equity total') =
            shareOf x equity total' := ite_eq_left own'
        rw [all, UInt64.sub_self]
        exact .inl ⟨ite_eq_left rfl, own'⟩
      · by_cases z : shareOf x equity total' = 0
        · exact .inr (.inr z)
        · have none' : paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (shareOf x equity total') = 0 := ite_eq_right own'
          have q : shareOf x equity total' -
                paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (shareOf x equity total') ≠ 0 →
              Owes v (a 14) (shareOf x equity total' -
                paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (shareOf x equity total')) 0 := h.owes
          rw [none', UInt64.sub_zero] at q ⊢
          have k : Named (a 14) t v := by
            have z' : shareOf x equity total' -
                paid s (a 16) (readPubkey s (a 10 + 8)) (readPubkey s (a 15 + 8)) (shareOf x equity total') ≠ 0 := by
              rw [none', UInt64.sub_zero]; exact z
            exact h.named z'
          exact .inr (.inl ⟨ite_eq_right z, q z, ((named_uses (in' 14 (by decide)) top us).trans k).keys (in' 14 (by decide))⟩)

/-! ### 21 ExecuteLpRequest, for a redemption -/

theorem of_acc {α : Type} {arr i : UInt64} {f : UInt64 → SolanaM α} {s t : SvmState} {x : α} (h : (acc arr i >>= f) s = .ok x t) :
    f (s.readU64 (arr + 8 * i)) s = .ok x t := by
  obtain ⟨y, u, a, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := acc_ok.mp a
  exact h

/-- What the program has checked about the accounts when it passes `checkExecution`. -/
structure Executable (s : SvmState) (program : UInt64) (a : UInt64 → UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  /-- The pool is a pool of this program; the share mint, the quote mint and the Token program are the right ones, the
      market and the portfolio are the pool's, and Core is the Core program. -/
  pool : IsPool s (a 1) program
  mint : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  quote : readPubkey s (a 10 + 8) = quoteMint
  token : readPubkey s (a 11 + 8) = tokenProgram
  market : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  portfolio : readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.portfolio)
  core : readPubkey s (a 12 + 8) = coreProgram
  /-- Accounts 18 and 19 are the pool's two escrows. -/
  escrows : readPubkey s (a 18 + 8) = readPubkey s (a 1 + 88 + Pool.depositEscrow) ∧
    readPubkey s (a 19 + 8) = readPubkey s (a 1 + 88 + Pool.shareEscrow)

theorem execution_ok {arr program count : UInt64} {u : Unit} {s t : SvmState} (h : checkExecution arr program count s = .ok u t)
    (i : Input s arr 21) (room : 1024 ≤ s.stackSp.toNat) :
    Uses 368 s t ∧ Executable s program (fun j => s.readU64 (arr + 8 * j)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 21) : Near s (s.readU64 (arr + 8 * k)) ∧ Near s (s.readU64 (arr + 8 * k) + 88) := near (i.acc k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  unfold checkExecution at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t0, c, h⟩ := h
  obtain ⟨signed, e0⟩ := signed_ok.mp c
  rw [e0] at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t1, c, h⟩ := h
  rw [writes_ok c] at h
  replace h := bind_ok.mp h
  obtain ⟨_, t2, c, h⟩ := h
  rw [block_writable c] at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t3, c, h⟩ := h
  rw [writes_ok c] at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t4, c, h⟩ := h
  rw [writes_ok c] at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t5, c, h⟩ := h
  rw [writes_ok c] at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t6, c, h⟩ := h
  rw [writes_ok c] at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t7, c, h⟩ := h
  rw [writes_ok c] at h
  replace h := of_acc h
  replace h := bind_ok.mp h
  obtain ⟨_, t8, c, h⟩ := h
  rw [writes_ok c] at h
  have go : (do
      let p ← lpPool (← acc arr 1) program
      blockBindings (arr + 8) p program
      requireKey (← acc arr 18) (p + Pool.depositEscrow) errPosition
      requireKey (← acc arr 19) (p + Pool.shareEscrow) errPosition : SolanaM Unit) s = .ok u t := by
    split at h
    · replace h := of_acc h
      replace h := bind_ok.mp h
      obtain ⟨_, t9, c, h⟩ := h
      rw [writes_ok c] at h
      exact h
    · exact h
  replace go := of_acc go
  replace go := bind_ok.mp go
  obtain ⟨p, t1', c, go⟩ := go
  obtain ⟨rfl, u1, isPool⟩ := pool_ok c (by omega)
  replace go := bind_ok.mp go
  obtain ⟨_, t2', c, go⟩ := go
  have q1 := u1.room; have q1' := u1.low
  obtain ⟨u2, share, quote, token, market, portfolio, core⟩ := bindings_ok c (b.keep u1.ran) (by omega)
  have uu := u1.trans u2
  have n1 := in' 1 (by decide)
  replace go := of_acc go
  replace go := bind_ok.mp go
  obtain ⟨_, t3', c, go⟩ := go
  obtain ⟨dep, e1⟩ := key_ok.mp c
  rw [e1] at go
  replace go := of_acc go
  obtain ⟨shr, e2⟩ := key_ok.mp go
  rw [e2]
  have ut := uu
  have at1 (j : UInt64) (l : j.toNat < 21) := i.same u1.ran j l
  have at2 (j : UInt64) (l : j.toNat < 21) := i.same uu.ran j l
  rw [shift, show Blk.shareMint + 1 = (2 : UInt64) by decide, at1 2 (by decide), u1.name (in' 2 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at share
  rw [shift, show Blk.quote + 1 = (10 : UInt64) by decide, at1 10 (by decide), u1.name (in' 10 (by decide)).1 (by decide)] at quote
  rw [shift, show Blk.token + 1 = (11 : UInt64) by decide, at1 11 (by decide), u1.name (in' 11 (by decide)).1 (by decide)] at token
  rw [shift, show Blk.market + 1 = (3 : UInt64) by decide, at1 3 (by decide), u1.name (in' 3 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at market
  rw [shift, show Blk.portfolio + 1 = (4 : UInt64) by decide, at1 4 (by decide), u1.name (in' 4 (by decide)).1 (by decide),
    u1.name (in' 1 (by decide)).2 (by decide)] at portfolio
  rw [shift, show Blk.core + 1 = (12 : UInt64) by decide, at1 12 (by decide), u1.name (in' 12 (by decide)).1 (by decide)] at core
  rw [at2 18 (by decide), uu.name (in' 18 (by decide)).1 (by decide),
    show s.readU64 (arr + 8 * 1) + 88 + Pool.depositEscrow = s.readU64 (arr + 8 * 1) + 88 + Pool.depositEscrow from rfl,
    uu.name (in' 1 (by decide)).2 (by decide)] at dep
  rw [at2 19 (by decide), uu.name (in' 19 (by decide)).1 (by decide), uu.name (in' 1 (by decide)).2 (by decide)] at shr
  exact ⟨ut, signed, isPool, share, quote, token, market, portfolio, core, dep, shr⟩

instance (a : UInt64) : Silent (knownMarket a) := by silent [knownMarket, marketStatus]
instance (a : UInt64) : Reads (knownMarket a) := by only_reads [knownMarket, marketStatus]
instance (a b c : UInt64) : Silent (pricesRequest a b c) := by silent [pricesRequest]
instance (a b c : UInt64) : Silent (checkExecution a b c) := by silent [checkExecution]

/-- Asking whether this execution prices the request writes only the forty bytes of the clock. -/
theorem prices_wrote {arr r clock : UInt64} {b : Bool} {s t : SvmState} (h : pricesRequest arr r clock s = .ok b t)
    (fit : clock.toNat + 40 < 2 ^ 64) : Wrote clock.toNat 40 s t := by
  unfold pricesRequest at h
  replace h := of_acc h
  obtain ⟨k, t0, c, h⟩ := bind_ok.mp h
  rw [reads c] at h
  have none : Wrote clock.toNat 40 s s := ⟨fun _ _ => rfl, rfl, rfl⟩
  split at h
  · rw [(pure_ok.mp h).2]; exact none
  obtain ⟨_, t1, c, h⟩ := bind_ok.mp h
  unfold readClock at c
  obtain ⟨rc, t2, g, c⟩ := bind_ok.mp c
  obtain ⟨_, t3, q, c⟩ := bind_ok.mp c
  obtain ⟨now, t4, l, c⟩ := bind_ok.mp c
  have e1 : t1 = t2 := by
    rw [(require_ok.mp c).2, (load64_ok.mp l).2, (require_ok.mp q).2]
  have e2 : t = t1 := by
    obtain ⟨x, t5, l1, h⟩ := bind_ok.mp h
    obtain ⟨y, t6, l2, h⟩ := bind_ok.mp h
    rw [(pure_ok.mp h).2, (load64_ok.mp l2).2, (load64_ok.mp l1).2]
  rw [e2, e1]
  exact clock_wrote g fit

/-! ### Account memory across writes to the stack -/

theorem above_holds {s t : SvmState} (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) {x : UInt64}
    (ax : Account x) {m o : Pubkey} (k : Holds t x m o) : Holds s x m o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := k
  have at88 : t.readU64 (x + 80) = s.readU64 (x + 80) := above_word h ax (by decide)
  have mint := above_key h ax (o := 88) (by decide)
  have owner := above_key h ax (o := 88 + Tok.owner) (by decide)
  rw [← UInt64.add_assoc] at owner
  have state := above_record h ax (o := Tok.state) (by decide)
  exact ⟨(above_key h ax (by decide)).symm.trans h1, at88.symm.trans h2, mint.symm.trans h3, owner.symm.trans h4, state.symm.trans h5⟩

/-! ### The whole instruction -/

/-- The accounts whose keys the proof reads again after the program has called somebody: the share mint, the quote mint,
    the Token program, Core and the owner of the request. -/
def RunningKey (j : UInt64) : Prop := j = 2 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 15 ∨ j = 19

instance : DecidablePred RunningKey := fun j => by unfold RunningKey; infer_instance

theorem RunningKey.low {j : UInt64} (h : RunningKey j) : j.toNat < 21 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### The part of the execution before the fee settlement

The same steps as `executeLpRequest`, with what follows the checks of the valuation left open as `k`, which gets the
record of the payment accounts, the request's data, the block for the pool's values and the request's kind.
`through` shows that with the program's own continuation in place of `k` this is the program. -/

def pricedThrough (k : UInt64 → UInt64 → UInt64 → UInt8 → SolanaM Unit) (arr way r clock : UInt64) : SolanaM Unit := do
  let block := arr + 8
  let v ← stackAlloc Val.block
  let e ← dataAt arr 5
  let kind ← loadU8 r Req.kind
  SolanaM.require (priceQualifies (← loadU64 e Price.postedSlot) (← loadU64 e Price.publishTime) (← loadU64 r Req.requestSlot) (← loadU64 r Req.requestTime)) errNoRound
  checkValuation block clock 0 true
  if kind == 0 then SolanaM.require (!(← overdue (← acc arr 3) (← loadU64 clock 0))) errDepositStale
  k way r v kind

def priceThrough (k : UInt64 → UInt64 → UInt64 → UInt8 → SolanaM Unit) (arr way r clock : UInt64) : SolanaM Unit := do
  if ← pricesRequest arr r clock then pricedThrough k arr way r clock
  else returnAsset arr way r

def executeThrough (k : UInt64 → UInt64 → UInt64 → UInt8 → SolanaM Unit) (arr program count : UInt64) : SolanaM Unit := do
  checkExecution arr program count
  let pool ← acc arr 1
  let request ← acc arr 14
  let r ← lpRequest request pool program
  SolanaM.require ((← loadU8 r Req.state).toUInt64 == statePending) errNotPending
  let lotted ← hasLot r
  SolanaM.require (count == (if lotted then 21 else 20)) errAccounts
  requireKey (← acc arr 15) (r + Req.user) errRequest
  requireKey (← acc arr 16) (r + Req.quoteAcc) errRequest
  requireKey (← acc arr 17) (r + Req.shareAcc) errRequest
  let way ← stackAlloc Way.block
  storeU64 way Way.token (← acc arr 11)
  storeU64 way Way.pool pool
  storeU64 way Way.owner (← acc arr 15)
  storeU64 way Way.request request
  storeU64 way Way.lot (← acc arr 20)
  if lotted then reservedLot (← acc arr 20) pool r program
  priceThrough k arr way r (← stackAlloc 40)

/-- **The program is its own steps up to the fee settlement, followed by settlement, valuation and the execution.** -/
theorem through (arr program count : UInt64) :
    executeLpRequest arr program count = executeThrough (fun way r v kind => do
      settleFees (arr + 8) (← dataAt arr 1)
      readValues (arr + 8) v
      if kind == 0 then executeDeposit arr way r v else executeRedemption arr way r v) arr program count := by
  unfold executeLpRequest executeThrough priceOrReturn priceThrough executePriced pricedThrough
  rfl

/-- The fee settlement of this very execution. `q` is a state in which the instruction, started in `s`, calls
    `settleFees`. `s` runs into `q` by the program's own steps: whatever `k` stands for the rest of the instruction
    after its checks (`executeThrough`, `through`), it is run in `q`. So what is left to run in `q` is that settlement,
    the reading of the pool's values into `vp` and `exec`, which is `executeDeposit` or `executeRedemption`. `q` has the runtime of `s`, has made no call, and differs from
    `s` below the stack in use only. `w` is the state after the settlement, in which the program reads the pool's values. -/
structure Settles (exec : UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (s : SvmState) (arr program count : UInt64)
    (q w : SvmState) (way vp : UInt64) : Prop where
  reached : ∀ k : UInt64 → UInt64 → UInt64 → UInt8 → SolanaM Unit, executeThrough k arr program count s =
    k way (s.readU64 (arr + 8 * 14) + 88) vp (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind)) q
  rest : executeLpRequest arr program count s = (do
    settleFees (arr + 8) (s.readU64 (arr + 8 * 1) + 88)
    readValues (arr + 8) vp
    exec arr way (s.readU64 (arr + 8 * 14) + 88) vp) q
  runtime : q.cpiHandler = s.cpiHandler
  quiet : Uses 1400 s q
  settled : settleFees (arr + 8) (s.readU64 (arr + 8 * 1) + 88) q = .ok () w

/-- How an execution of a redemption request ends when it succeeds. `l` are the calls the program gives. -/
def OutcomeWith (pays : UInt64 → Prop → (UInt64 → UInt8) → Prop) (s : SvmState) (arr program count : UInt64) (l : List Calls)
    (t : SvmState) : Prop :=
  let a := fun j : UInt64 => s.readU64 (arr + 8 * j)
  let P := fun j : UInt64 => s.readU64 (arr + 8 + 8 * j)
  let n := s.readU64 (a 14 + 88 + Req.amount)
  -- the shares go back
  (∃ pre back, l = pre ++ paidTo ⟨a 11, a 19, a 2, a 17, a 1, back⟩ (readPubkey s (a 14 + 88 + Req.user)) ∧ (back = n ∨ back = 0) ∧
    (pre = [] ∨ ∃ q w way vp, Settles executeRedemption s arr program count q w way vp ∧ pre = settleCalls P (arr + 8) q) ∧
    LpReturn.Kept t (a 14) (s.readU8 (a 14 + 88 + Req.kind)) (n - back) ∧ (n - back ≠ 0 → SameNames s t (a 14))) ∨
  -- the request is redeemed
  (∃ q w way vp x pay dest, Settles executeRedemption s arr program count q w way vp ∧
    l = settleCalls P (arr + 8) q ++ (Placed (shares P (a 19) 8 n) :: payoutTo P dest pay
      (pays dest (n - x ≠ 0 → Shields s (readPubkey s program) (a 20)))) ∧
    let T := w.readU64 (a 2 + 88 + mintSupply) + w.readU64 (a 1 + 88 + Pool.lockedShares)
    let E := w.readU64 (a 4 + 88 + Pfl.capital) + w.readU64 (a 4 + 88 + Pfl.lockedMm)
    let F := w.readU64 (a 4 + 88 + Pfl.capital)
    Priced s t (a 14) (w.readU64 (a 2 + 88 + mintSupply)) T E F (availableQuote F E (w.readU64 (a 4 + 88 + Pfl.margin)))
      (profitOf w (a 4)) dest (a 16) (a 18) n x pay (Holds w (a 16) quoteMint (readPubkey s (a 15 + 8)))
      (Creates s t (readPubkey s program) (a 20) (a 1) (a 14) (w.readU64 (a 1 + 88 + Pool.lockedShares)) (n - x)) ∧
    -- where shares are locked, the program's own checks make the reserved lot another account than the pool and the
    -- request, and an account of this program
    (n - x ≠ 0 → a 20 ≠ a 1 ∧ a 20 ≠ a 14 ∧ readPubkey s (a 20 + 40) = readPubkey s program ∧ s.readU64 (a 20 + 88 + Lot.lock) = 0))

/-- The outcome with the condition the program's own order carries at the payment (`PaysUser`). -/
def Outcome (s : SvmState) (arr program count : UInt64) (l : List Calls) (t : SvmState) : Prop :=
  OutcomeWith (fun dest lot => PaysUser s (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
      (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount))) dest (s.readU64 (arr + 8 * 18))
    (readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.user)) lot) s arr program count l t

/-- A bind that has run its first part is the rest of it. -/
theorem via {β γ : Type} {M : SvmStep γ} {m : SolanaM β} {f : β → SolanaM γ} {s u : SvmState} {x : β}
    (E : M = (m >>= f) s) (h : m s = .ok x u) : M = f x u := by
  exact E.trans (bind_err h)

/-- A request that the program reads is a deposit (0) or a redemption (1). -/
theorem request_kind {a pool program r : UInt64} {s t : SvmState} (h : lpRequest a pool program s = .ok r t) (room : 232 ≤ s.stackSp.toNat)
    (n : Near s a ∧ Near s (a + 88)) : s.readU8 (a + 88 + Req.kind) ≤ 1 := by
  have u : Uses 232 s t := (request_ok h room).2.1
  steps [lpRequest, requestSeeds] at h
  obtain ⟨-, -, -, -, m, _, al, _, _, ⟨_, _, h1, _, _, h2, h3⟩, _, _, h4, kind, -, -, rfl, rfl⟩ := h
  have small := of_decide_eq_true kind
  change t.readU8 (a + 88 + Req.kind) ≤ 1 at small
  rwa [u.byte n.2 (by decide)] at small

/-- `reservedLot` passes no lot that holds shares. -/
theorem reserved_unlocked {lot pool r program : UInt64} {u : Unit} {s t : SvmState} (h : reservedLot lot pool r program s = .ok u t) :
    s.readU64 (lot + 88 + Lot.lock) = 0 := by
  steps [reservedLot, lotSeeds, key_ok] at h
  obtain ⟨-, -, held, -⟩ := h
  simp only [Bool.and_eq_true] at held
  exact eq_of_beq held.2

/-- `reservedLot` passes only an account of the lot's size that this program owns. -/
theorem reserved_is {lot pool r program : UInt64} {u : Unit} {s t : SvmState} (h : reservedLot lot pool r program s = .ok u t) :
    s.readU64 (lot + 80) = lotSize ∧ readPubkey s (lot + 40) = readPubkey s program ∧ s.readU64 (lot + 88 + Lot.lock) = 0 := by
  have empty := reserved_unlocked h
  steps [reservedLot, lotSeeds, key_ok] at h
  obtain ⟨owner, size, -⟩ := h
  exact ⟨eq_of_beq size, of_decide_eq_true owner, empty⟩

/-- For a redemption request whose flags let shares be locked, the account at position 20 has the size of a lot and is an
    account of this program. -/
def LotChecked (s : SvmState) (arr program : UInt64) : Prop :=
  s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 1 →
  (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.flags)).toUInt64 &&& 4 = 0 →
    s.readU64 (s.readU64 (arr + 8 * 20) + 80) = lotSize ∧ readPubkey s (s.readU64 (arr + 8 * 20) + 40) = readPubkey s program ∧
      s.readU64 (s.readU64 (arr + 8 * 20) + 88 + Lot.lock) = 0

/-- What the program has checked before it decides between pricing the request and giving the shares back. -/
structure Accepted (s : SvmState) (arr program : UInt64) : Prop where
  accounts : Executable s program (fun j => s.readU64 (arr + 8 * j))
  /-- Account 14 is a pending request of this pool; accounts 15 to 17 are the ones fixed in it. -/
  request : IsRequest s (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)) program
  pending : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.state)).toUInt64 = statePending
  user : readPubkey s (s.readU64 (arr + 8 * 15) + 8) = readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.user)
  quoteAcc : readPubkey s (s.readU64 (arr + 8 * 16) + 8) = readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.quoteAcc)
  shareAcc : readPubkey s (s.readU64 (arr + 8 * 17) + 8) = readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.shareAcc)
  /-- Account 14 is a deposit or a redemption. -/
  kind : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) ≤ 1

instance (a b : UInt64) : Reads (overdue a b) := by only_reads [overdue]
instance (a b : UInt64) : Silent (overdue a b) := by silent [overdue]

/-- What holds in the state `y` in which the program, after the fee settlement that ended in `w`, has read the pool's
    values into `vp` and goes on to the deposit or the redemption. `way` holds the accounts of the delivery. -/
structure Reading (s w y : SvmState) (arr program way vp : UInt64) : Prop where
  input : Input y arr 21
  party : Party y way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14))
    (s.readU64 (arr + 8 * 20))
  above : way.toNat + 40 ≤ arr.toNat
  low : y.stackSp.toNat ≤ vp.toNat
  high : vp.toNat + 64 ≤ way.toNat
  room : s.stackSp.toNat ≤ y.stackSp.toNat + 2624
  /-- A deposit has no lot to check, so less of the stack is in use. -/
  depositRoom : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true → s.stackSp.toNat ≤ y.stackSp.toNat + 2272
  runtime : y.cpiHandler = s.cpiHandler
  slots : ∀ j : UInt64, j.toNat < 21 → y.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j)
  /-- The values are those of the accounts as they stand in `w`. -/
  values : Values w y (arr + 8) vp
  /-- `y` is what the reading of the values left, from `w`. -/
  read : readValues (arr + 8) vp w = .ok () y
  kept : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → y.mem a = w.mem a
  block : ∀ j : UInt64, j.toNat < 13 → w.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j)
  request : ∀ o : UInt64, o.toNat ≤ 4096 → y.readU64 (s.readU64 (arr + 8 * 14) + 88 + o) = s.readU64 (s.readU64 (arr + 8 * 14) + 88 + o)
  requestByte : ∀ o : UInt64, o.toNat ≤ 4000 →
    y.readU8 (s.readU64 (arr + 8 * 14) + 88 + o) = s.readU8 (s.readU64 (arr + 8 * 14) + 88 + o)
  owner : readPubkey y (s.readU64 (arr + 8 * 14) + 40) = readPubkey s program
  names : ∀ k : UInt64, RunningKey k → readPubkey y (s.readU64 (arr + 8 * k) + 8) = readPubkey s (s.readU64 (arr + 8 * k) + 8)
  upto : Named (s.readU64 (arr + 8 * 14)) s y
  poolOwner : readPubkey y (s.readU64 (arr + 8 * 1) + 40) = readPubkey s program
  /-- The reserved lot is still an account of this program. -/
  lotOwner : s.readU64 (arr + 8 * 20) ≠ s.readU64 (arr + 8 * 1) → Shields s (readPubkey s program) (s.readU64 (arr + 8 * 20)) →
    readPubkey s (s.readU64 (arr + 8 * 20) + 40) = readPubkey s program →
    readPubkey y (s.readU64 (arr + 8 * 20) + 40) = readPubkey s program
  /-- Where shares can be locked, the program has checked the reserved lot. -/
  lotChecked : LotChecked s arr program

/-- **The execution of a request, up to the point where deposit and redemption part.** `G` is what is to be shown of the
    calls and the last state. `unpriced` is the case in which the request is not priced and its asset goes back: from the
    deposit escrow for a deposit, from the share escrow otherwise. `priced` is the case in which the fees are settled, the
    pool's values are read and the deposit or the redemption follows. -/
theorem execute_running {arr program count : UInt64} {s : SvmState} {G : List Calls → SvmState → Prop} (i : Input s arr 21)
    (own : Near s program) (room : 4096 ≤ s.stackSp.toNat)
    (poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (requestShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 14)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program))
    (unpriced : Accepted s arr program → ∀ back t,
      back = s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) ∨ back = 0 →
      LpReturn.Kept t (s.readU64 (arr + 8 * 14)) (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind))
        (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - back) →
      (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - back ≠ 0 → SameNames s t (s.readU64 (arr + 8 * 14))) →
      (back ≠ 0 → Holds s (s.readU64 (arr + 8 * (if s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0 then (16 : UInt64) else 17)))
        (readPubkey s (s.readU64 (arr + 8 * (if s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0 then (10 : UInt64) else 2)) + 8))
        (readPubkey s (s.readU64 (arr + 8 * 15) + 8))) →
      let j := if s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0 then ((18 : UInt64), (16 : UInt64), (10 : UInt64))
        else (19, 17, 2)
      G (paidTo ⟨s.readU64 (arr + 8 * 11), s.readU64 (arr + 8 * j.1), s.readU64 (arr + 8 * j.2.2), s.readU64 (arr + 8 * j.2.1),
        s.readU64 (arr + 8 * 1), back⟩ (readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.user))) t)
    (follows : Accepted s arr program → ∀ q w y way vp,
      executeLpRequest arr program count s = (do
        settleFees (arr + 8) (s.readU64 (arr + 8 * 1) + 88)
        readValues (arr + 8) vp
        if (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true
        then executeDeposit arr way (s.readU64 (arr + 8 * 14) + 88) vp
        else executeRedemption arr way (s.readU64 (arr + 8 * 14) + 88) vp) q →
      (∀ k : UInt64 → UInt64 → UInt64 → UInt8 → SolanaM Unit, executeThrough k arr program count s =
        k way (s.readU64 (arr + 8 * 14) + 88) vp (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind)) q) →
      q.cpiHandler = s.cpiHandler → Uses 1400 s q → settleFees (arr + 8) (s.readU64 (arr + 8 * 1) + 88) q = .ok () w →
      Reading s w y arr program way vp →
      ∃ l, Runs l (G (settleCalls (fun j => s.readU64 (arr + 8 + 8 * j)) (arr + 8) q ++ l))
        (if (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true
          then executeDeposit arr way (s.readU64 (arr + 8 * 14) + 88) vp
          else executeRedemption arr way (s.readU64 (arr + 8 * 14) + 88) vp) y) :
    ∃ l, Runs l (fun t => Accepted s arr program ∧ G l t) (executeLpRequest arr program count) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 21) : Account (s.readU64 (arr + 8 * k)) := i.acc k l
  have near' (k : UInt64) (l : k.toNat < 21) : Near s (s.readU64 (arr + 8 * k)) ∧ Near s (s.readU64 (arr + 8 * k) + 88) :=
    near (in' k l) top
  generalize hM : executeLpRequest arr program count s = M
  have E : M = executeLpRequest arr program count s := hM.symm
  generalize hN : (fun k => executeThrough k arr program count s) = N
  have P : ∀ k, N k = executeThrough k arr program count s := fun k => by rw [← hN]
  unfold executeThrough at P
  unfold executeLpRequest at E ⊢
  refine chooses fun _ t1 k1 => ?_
  have E := via E k1
  have P := fun k => via (P k) k1
  obtain ⟨u1, checked⟩ := execution_ok k1 i (by omega)
  have q1 := u1.room; have q1' := u1.low
  refine chooses fun pool u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨p1, p2⟩ := acc_ok.mp d
  rw [p2, show pool = s.readU64 (arr + 8 * 1) from p1.trans (i.same u1.ran 1 (by decide))] at E P ⊢
  clear p1 p2 d
  refine chooses fun request u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨p1, p2⟩ := acc_ok.mp d
  rw [p2, show request = s.readU64 (arr + 8 * 14) from p1.trans (i.same u1.ran 14 (by decide))] at E P ⊢
  clear p1 p2 d
  refine chooses fun r t2 k2 => ?_
  have E := via E k2
  have P := fun k => via (P k) k2
  obtain ⟨er, u2, isReq⟩ := request_ok k2 (by omega)
  rw [er] at E P ⊢
  clear er
  have u := u1.trans u2
  have q := u.room; have q' := u.low
  have n14 := near' 14 (by decide); have n1 := near' 1 (by decide)
  have kindLe : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) ≤ 1 := by
    have small := request_kind k2 (by omega) ⟨⟨Nat.le_trans u1.low n14.1.1, n14.1.2⟩, ⟨Nat.le_trans u1.low n14.2.1, n14.2.2⟩⟩
    rwa [u1.byte n14.2 (by decide)] at small
  refine chooses fun state u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨st1, p2⟩ := load8_ok.mp d
  rw [p2] at E P ⊢; clear p2 d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨pend, p2⟩ := require_ok.mp d
  rw [p2] at E P ⊢; clear p2 d
  refine chooses fun lotted u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  have p2 : u0 = t2 := by
    have : Reads (hasLot (s.readU64 (arr + 8 * 14) + 88)) := by only_reads [hasLot]
    exact reads d
  have noLot : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true → lotted = false := fun zero => by
    have h := d
    unfold hasLot at h
    obtain ⟨k, v1, a1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, b1⟩ := load8_ok.mp a1
    have z : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 0 := eq_of_beq zero
    rw [b1, u.byte n14.2 (by decide), z] at h
    obtain ⟨f, v2, a2, h⟩ := bind_ok.mp h
    exact (pure_ok.mp h).1
  have mustLot : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 1 →
      (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.flags)).toUInt64 &&& 4 = 0 → lotted = true := fun one flags => by
    have h := d
    unfold hasLot at h
    obtain ⟨k, v1, a1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, b1⟩ := load8_ok.mp a1
    rw [b1, u.byte n14.2 (by decide), one] at h
    obtain ⟨f, v2, a2, h⟩ := bind_ok.mp h
    obtain ⟨rfl, b2⟩ := load8_ok.mp a2
    rw [b2, u.byte n14.2 (by decide)] at h
    refine (pure_ok.mp h).1.trans ?_
    rw [show flagNoLock = 4 from rfl, flags]
    rfl
  rw [p2] at E P ⊢; clear p2 d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  have p2 : u0 = t2 := (require_ok.mp d).2
  rw [p2] at E P ⊢; clear p2 d
  -- the three accounts fixed in the request
  have fixed (j : UInt64) (l : j.toNat < 21) (f : UInt64) (fl : f.toNat ≤ 4096) {x : UInt64} {v : Unit} {y z : SvmState}
      (hx : x = t2.readU64 (arr + 8 * j)) (h : requireKey x (s.readU64 (arr + 8 * 14) + 88 + f) errRequest y = .ok v z)
      (hy : y = t2) :
      readPubkey s (s.readU64 (arr + 8 * j) + 8) = readPubkey s (s.readU64 (arr + 8 * 14) + 88 + f) ∧ z = t2 := by
    obtain ⟨k, e⟩ := key_ok.mp h
    rw [hx, i.same u.ran j l, hy, u.name (near' j l).1 (by decide), u.name n14.2 fl] at k
    exact ⟨k, e.trans hy⟩
  refine chooses fun x u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨x1, p2⟩ := acc_ok.mp d
  rw [p2] at E P ⊢; clear p2 d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨user, p2⟩ := fixed 15 (by decide) Req.user (by decide) x1 d rfl
  rw [p2] at E P ⊢; clear p2 d x1
  refine chooses fun x u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨x1, p2⟩ := acc_ok.mp d
  rw [p2] at E P ⊢; clear p2 d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨quoteAcc, p2⟩ := fixed 16 (by decide) Req.quoteAcc (by decide) x1 d rfl
  rw [p2] at E P ⊢; clear p2 d x1
  refine chooses fun x u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨x1, p2⟩ := acc_ok.mp d
  rw [p2] at E P ⊢; clear p2 d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨shareAcc, p2⟩ := fixed 17 (by decide) Req.shareAcc (by decide) x1 d rfl
  rw [p2] at E P ⊢; clear p2 d x1
  have accepted : Accepted s arr program := by
    refine ⟨checked, isReq.same u1 n14 n1 own, ?_, user, quoteAcc, shareAcc, kindLe⟩
    rw [st1, u.byte n14.2 (by decide)] at pend
    exact eq_of_beq pend
  clear fixed
  -- the record of the accounts for a payment
  refine chooses fun way s0 al => ?_
  have E := via E al
  have P := fun k => via (P k) al
  obtain ⟨low, sp, v0, v1, v2, v3, v4, v5, w1, w2, w3, w4, w5⟩ := filled (a := s.readU64 (arr + 8 * 11)) (b := s.readU64 (arr + 8 * 1))
    (c := s.readU64 (arr + 8 * 15)) (d := s.readU64 (arr + 8 * 14)) (e := s.readU64 (arr + 8 * 20)) al (by omega)
  have stored {i' : UInt64} (li : i'.toNat < 21) {x : UInt64} {y z : SvmState} {k : Nat} (v : Uses k t2 y)
      (d : acc arr i' y = .ok x z) : x = s.readU64 (arr + 8 * i') ∧ z = y := by
    obtain ⟨p1, p2⟩ := acc_ok.mp d
    exact ⟨p1.trans (i.same (u.trans v).ran i' li), p2⟩
  refine chooses fun x u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨x1, p2⟩ := stored (by decide) v0 d
  rw [p2, x1] at E P ⊢; clear p2 x1 d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  rw [store64_ok.mp d] at E P ⊢; clear d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  rw [store64_ok.mp d] at E P ⊢; clear d
  refine chooses fun x u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨x1, p2⟩ := stored (by decide) v2 d
  rw [p2, x1] at E P ⊢; clear p2 x1 d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  rw [store64_ok.mp d] at E P ⊢; clear d
  refine chooses fun _ u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  rw [store64_ok.mp d] at E P ⊢; clear d
  refine chooses fun x u0 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  obtain ⟨x1, p2⟩ := stored (by decide) v4 d
  rw [p2, x1] at E P ⊢; clear p2 x1 d
  refine chooses fun _ t5 d => ?_
  have E := via E d
  have P := fun k => via (P k) d
  have e5 := store64_ok.mp d; clear d
  change t5 = _ at e5
  have u5 := u.trans v5
  have party : Party t5 way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14))
      (s.readU64 (arr + 8 * 20)) := by
    rw [e5]
    exact ⟨Nat.le_of_eq (congrArg UInt64.toNat sp), by omega, ⟨w1, w2, w3, w4, w5⟩,
      ⟨in' 1 (by decide), in' 15 (by decide), in' 14 (by decide), in' 20 (by decide)⟩, i.apart 20 14 (by decide) (by decide),
      i.apart 14 15 (by decide) (by decide), i.apart 20 15 (by decide) (by decide)⟩
  rw [← e5] at u5
  have ht5 : t5.cpiHandler = s0.cpiHandler := by rw [e5]; rfl
  have way40 : way.toNat + 40 = t2.stackSp.toNat := low
  have sp5 : t5.stackSp = way := by rw [e5]; exact sp
  clear e5 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 sp stored
  -- from here on `t5`, in which the record stands
  have a14 := in' 14 (by decide)
  have different : s.readU64 (arr + 8 * 14) ≠ s.readU64 (arr + 8 * 1) := fun e => by
    have a := accepted.request.2.1
    have b := checked.pool.2.1
    rw [e, b] at a
    exact absurd a (by decide)
  have away : LpFees.Apart (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)) :=
    (i.apart 14 1 (by decide) (by decide)).resolve_left different
  have finish (t6 : SvmState) (k : Nat) (z : Uses k s t6) (kb : k ≤ 920)
      (kz : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true → k ≤ 688) (pt : Party t6 way (s.readU64 (arr + 8 * 11))
      (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 20)))
      (above : way.toNat + 40 ≤ arr.toNat) (handler6 : t6.cpiHandler = s.cpiHandler) (chk : LotChecked s arr program)
      (E : M = (do priceOrReturn arr way (s.readU64 (arr + 8 * 14) + 88) (← stackAlloc 40)) t6)
      (P : ∀ k, N k = (do priceThrough k arr way (s.readU64 (arr + 8 * 14) + 88) (← stackAlloc 40)) t6) :
      ∃ l, Runs l (fun t => Accepted s arr program ∧ G l t) (do
        priceOrReturn arr way (s.readU64 (arr + 8 * 14) + 88) (← stackAlloc 40)) t6 := by
    have q := z.room; have q' := z.low
    have n14 := near' 14 (by decide)
    refine chooses fun clock s0 al => ?_
    have E := via E al
    have P := fun k => via (P k) al
    obtain ⟨ce, csp, cu⟩ := alloc_ok al (by decide) (by change 40 ≤ t6.stackSp.toNat; omega)
    have n40 : (40 : UInt64).toNat = 40 := rfl
    have n64 : (64 : UInt64).toNat = 64 := rfl
    unfold priceOrReturn at E ⊢
    unfold priceThrough at P
    refine chooses fun priced t7 pr => ?_
    have E := via E pr
    have P := fun k => via (P k) pr
    have cw := prices_wrote pr (by omega)
    have z7 : Uses (k + 40) s t7 := z.trans (cu.wrote cw (by omega))
    have pt7 : Party t7 way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14))
        (s.readU64 (arr + 8 * 20)) := pt.keep (cu.wrote cw (by omega)).ran
    have h7 : t7.cpiHandler = s.cpiHandler := (handler_ok pr).trans ((handler_ok al).trans handler6)
    have q7 := z7.room; have q7' := z7.low
    have slot7 (j : UInt64) (l : j.toNat < 21) : t7.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) := i.same z7.ran j l
    split
    case isFalse no =>
      rw [ite_eq_right no] at E
      -- not priced: the shares go back
      have knd : t7.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) :=
        z7.byte n14.2 (by decide)
      unfold returnAsset at E ⊢
      refine chooses fun kind u0 d => ?_
      have E := via E d
      obtain ⟨k1, p2⟩ := load8_ok.mp d
      rw [p2] at E ⊢; clear p2 d
      have give (escrow dest mint : UInt64) (le : escrow.toNat < 21) (ld : dest.toNat < 21) (lm : mint.toNat < 21)
          (chosen : (if s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0 then ((18 : UInt64), (16 : UInt64), (10 : UInt64))
            else (19, 17, 2)) = (escrow, dest, mint)) :
          ∃ l, Runs l (fun t => Accepted s arr program ∧ G l t)
            (giveAssetBack way (s.readU64 (arr + 8 * escrow)) (s.readU64 (arr + 8 * dest)) (s.readU64 (arr + 8 * mint))) t7 := by
        have back := back_runs (escrow := s.readU64 (arr + 8 * escrow)) (dest := s.readU64 (arr + 8 * dest))
          (mint := s.readU64 (arr + 8 * mint)) pt7 (by omega) (by omega) (in' escrow le) (in' dest ld) (in' mint lm)
          (fun pays => by
            have held := LpReturn.paid_holds pays
            have other (y : UInt64) (l : y.toNat < 21) (mine : readPubkey s (s.readU64 (arr + 8 * y) + 40) = readPubkey s program) :
                LpFees.Apart (s.readU64 (arr + 8 * dest)) (s.readU64 (arr + 8 * y)) :=
              (i.apart dest y ld l).resolve_left fun e => ids.2 (mine.symm.trans (by
                rw [← e, ← z7.name (near' dest ld).1 (o := 40) (by decide)]; exact held.1))
            exact ⟨other 1 (by decide) accepted.accounts.pool.1, other 14 (by decide) accepted.request.1⟩)
        dsimp only at back
        have amount : t7.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) = s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) :=
          z7.word n14.2 (by decide)
        rw [amount, knd, z7.name (near' 15 (by decide)).1 (o := 8) (by decide), accepted.user] at back
        refine ⟨_, back.1, fun r v e => ⟨accepted, ?_⟩⟩
        have h := unpriced accepted _ v LpReturn.paid_or (back.2 r v e).1
          (fun nz' => ((named_uses a14 top z7).trans ((back.2 r v e).2 nz' away)).keys a14)
          (fun pays => by
            have ed : (if s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0 then (16 : UInt64) else 17) = dest := by
              have q := congrArg (fun p => p.2.1) chosen
              split at q <;> rename_i k <;> simp only [k] <;> exact q
            have em : (if s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0 then (10 : UInt64) else 2) = mint := by
              have q := congrArg (fun p => p.2.2) chosen
              split at q <;> rename_i k <;> simp only [k] <;> exact q
            rw [ed, em]
            have held := LpReturn.paid_holds pays
            have m := z7.name (near' mint lm).1 (o := 8) (by decide)
            rw [m, ← accepted.user] at held
            exact Holds.same held z7 (near' dest ld))
        rw [chosen] at h
        exact h
      split
      case isTrue zero =>
        have z : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true := by rw [← knd, ← k1]; exact zero
        rw [ite_eq_left zero] at E
        refine chooses fun escrow u0 d => ?_
        have E := via E d
        obtain ⟨x1, p2⟩ := acc_ok.mp d
        rw [p2, x1, slot7 18 (by decide)] at E ⊢; clear p2 x1 d
        refine chooses fun dest u0 d => ?_
        have E := via E d
        obtain ⟨x1, p2⟩ := acc_ok.mp d
        rw [p2, x1, slot7 16 (by decide)] at E ⊢; clear p2 x1 d
        refine chooses fun mint u0 d => ?_
        have E := via E d
        obtain ⟨x1, p2⟩ := acc_ok.mp d
        rw [p2, x1, slot7 10 (by decide)] at E ⊢; clear p2 x1 d
        exact give 18 16 10 (by decide) (by decide) (by decide) (ite_eq_left z)
      case isFalse other =>
        have z : ¬ (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true := by rw [← knd, ← k1]; exact other
        rw [ite_eq_right other] at E
        refine chooses fun escrow u0 d => ?_
        have E := via E d
        obtain ⟨x1, p2⟩ := acc_ok.mp d
        rw [p2, x1, slot7 19 (by decide)] at E ⊢; clear p2 x1 d
        refine chooses fun dest u0 d => ?_
        have E := via E d
        obtain ⟨x1, p2⟩ := acc_ok.mp d
        rw [p2, x1, slot7 17 (by decide)] at E ⊢; clear p2 x1 d
        refine chooses fun mint u0 d => ?_
        have E := via E d
        obtain ⟨x1, p2⟩ := acc_ok.mp d
        rw [p2, x1, slot7 2 (by decide)] at E ⊢; clear p2 x1 d
        exact give 19 17 2 (by decide) (by decide) (by decide) (ite_eq_right z)
    case isTrue yes =>
      simp only [ite_eq_left yes] at E P
      unfold executePriced at E ⊢
      unfold pricedThrough at P
      refine chooses fun vp s1 al2 => ?_
      have E := via E al2
      have P := fun k => via (P k) al2
      obtain ⟨ve, vsp, vu⟩ := alloc_ok al2 (by decide) (by change 64 ≤ t7.stackSp.toNat; omega)
      have z8 : Uses (k + 40 + 64) s s1 := z7.trans vu
      have q8 := z8.room; have q8' := z8.low
      refine chooses fun e u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      have p2 : u0 = s1 := by
        obtain ⟨d1, d2, d3, d4⟩ := bind_ok.mp d
        exact (pure_ok.mp d4).2.trans (acc_ok.mp d3).2
      rw [p2] at E P ⊢; clear p2 d
      refine chooses fun kind u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      obtain ⟨k1, p2⟩ := load8_ok.mp d
      rw [p2] at E P ⊢; clear p2 d
      have knd : kind = s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) := k1.trans (z8.byte n14.2 (by decide))
      -- the checks of the round and of the valuation write nothing
      refine chooses fun _ u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      have p2 : u0 = s1 := (load64_ok.mp d).2
      rw [p2] at E P ⊢; clear p2 d
      refine chooses fun _ u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      have p2 : u0 = s1 := (load64_ok.mp d).2
      rw [p2] at E P ⊢; clear p2 d
      refine chooses fun _ u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      have p2 : u0 = s1 := (load64_ok.mp d).2
      rw [p2] at E P ⊢; clear p2 d
      refine chooses fun _ u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      have p2 : u0 = s1 := (load64_ok.mp d).2
      rw [p2] at E P ⊢; clear p2 d
      refine chooses fun _ u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      have p2 : u0 = s1 := (require_ok.mp d).2
      rw [p2] at E P ⊢; clear p2 d
      refine chooses fun _ u0 d => ?_
      have E := via E d
      have P := fun k => via (P k) d
      have p2 : u0 = s1 := reads d
      rw [p2] at E P ⊢; clear p2 d
      subst knd
      -- what follows the checks, for both kinds
      have settled (tail : SolanaM Unit) (which : (if (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true
            then executeDeposit arr way (s.readU64 (arr + 8 * 14) + 88) vp
            else executeRedemption arr way (s.readU64 (arr + 8 * 14) + 88) vp) = tail)
          (reach : ∀ k : UInt64 → UInt64 → UInt64 → UInt8 → SolanaM Unit, N k =
            k way (s.readU64 (arr + 8 * 14) + 88) vp (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind)) s1) :
          M = (dataAt arr 1 >>= fun data => settleFees (arr + 8) data >>= fun _ => readValues (arr + 8) vp >>= fun _ => tail) s1 →
          ∃ l, Runs l (fun t => Accepted s arr program ∧ G l t)
            (dataAt arr 1 >>= fun data => settleFees (arr + 8) data >>= fun _ => readValues (arr + 8) vp >>= fun _ => tail) s1 := by
        subst which
        intro E
        refine chooses fun data u0 d => ?_
        have E := via E d
        have p2 : u0 = s1 ∧ data = s1.readU64 (arr + 8 * 1) + 88 := by
          obtain ⟨d1, d2, d3, d4⟩ := bind_ok.mp d
          obtain ⟨b1, b2⟩ := acc_ok.mp d3
          obtain ⟨b3, b4⟩ := pure_ok.mp d4
          exact ⟨b4.trans b2, by rw [b3, b1]; rfl⟩
        obtain ⟨p2, ed⟩ := p2
        rw [p2, ed] at E ⊢; clear p2 ed d
        -- the fees are settled
        have handler1 : s1.cpiHandler = s.cpiHandler := (handler_ok al2).trans h7
        have vpl : vp.toNat + 64 = t7.stackSp.toNat := ve
        have key_s1 (k : UInt64) (l : k.toNat < 21) : readPubkey s1 (s.readU64 (arr + 8 * k) + 8) = readPubkey s (s.readU64 (arr + 8 * k) + 8) :=
          z8.name (near' k l).1 (by decide)
        have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
        have bs : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
          have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
          rw [shift]; exact i.acc (j + 1) (by omega)⟩
        have b1 := bs.keep z8.ran
        have slot1 (j : UInt64) (l : j.toNat < 13) : s1.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j) := bs.same z8.ran l
        have named (j k : UInt64) (e : j + 1 = k) : s.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 * k) := by rw [shift, e]
        have poolP := named Blk.pool 1 (by decide)
        have coreP := named Blk.core 12 (by decide)
        have pool1 : s1.readU64 (arr + 8 + 8 * Blk.pool) = s.readU64 (arr + 8 * 1) := (slot1 _ (by decide)).trans poolP
        have core1 : s1.readU64 (arr + 8 + 8 * Blk.core) = s.readU64 (arr + 8 * 12) := (slot1 _ (by decide)).trans coreP
        have settle := settle_step (block := arr + 8) (v := s1) (key := readPubkey s program)
          (A := fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)) (W := fun x => x = s.readU64 (arr + 8 * 14) ∨
            (x = s.readU64 (arr + 8 * 20) ∧ s.readU64 (arr + 8 * 20) ≠ s.readU64 (arr + 8 * 1))) b1
          (by omega)
          (by rw [pool1]; exact (z8.name (near' 1 (by decide)).1 (by decide)).trans checked.pool.1)
          (by rw [pool1]; exact (z8.word (near' 1 (by decide)).1 (by decide)).trans checked.pool.2.1)
          (by rw [pool1]
              have z := z8.word (o := 0) (near' 1 (by decide)).2 (by decide)
              rw [UInt64.add_zero] at z
              exact z.trans checked.pool.2.2)
          (by rw [pool1]; exact poolShield.of handler1) (keys.of handler1) ⟨12, by decide, core1⟩
          (by rw [core1, key_s1 12 (by decide), checked.core]; exact Ne.symm ids.1)
          (by rw [pool1]; exact block_in (i.clear 1 (by decide)) slot1)
          (by rw [pool1]; rintro x ⟨j, l, rfl⟩; exact i.apart j 1 l.low (by decide))
          (by rw [pool1]; rintro x (rfl | ⟨rfl, ne⟩)
              · exact away
              · exact (i.apart 20 1 (by decide) (by decide)).resolve_left ne)
          (by rintro x (rfl | ⟨rfl, -⟩)
              · exact block_in (i.clear 14 (by decide)) slot1
              · exact block_in (i.clear 20 (by decide)) slot1)
          (by rintro x ⟨j, l, rfl⟩ _; exact block_in (i.clear j l.low) slot1)
        rw [settleCalls_congr (block := arr + 8) (v := s1) (P := fun j => s1.readU64 (arr + 8 + 8 * j))
          (Q := fun j => s.readU64 (arr + 8 + 8 * j)) slot1, pool1] at settle
        rw [show s1.readU64 (arr + 8 * 1) = s.readU64 (arr + 8 * 1) from i.same z8.ran 1 (by decide)] at E ⊢
        refine chooses_after settle fun _ w se _ => ?_
        have tie := E
        have E := via E se
        obtain ⟨ran, leaves, rest⟩ := settle.2 _ w se
        have hw : w.cpiHandler = s.cpiHandler := leaves.handler.trans handler1
        have bw := b1.keep ran
        have key_w (k : UInt64) (l : RunningKey k) : readPubkey w (s.readU64 (arr + 8 * k) + 8) = readPubkey s (s.readU64 (arr + 8 * k) + 8) :=
          (leaves.named _ ⟨k, l, rfl⟩ (in' k l.low)).trans (key_s1 k l.low)
        have slot_w (j : UInt64) (l : j.toNat < 13) : w.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j) :=
          (b1.same ran l).trans (slot1 j l)
        have at_w (j k : UInt64) (l : j.toNat < 13) (e : j + 1 = k) : w.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 * k) :=
          (slot_w j l).trans (named j k e)
        -- the pool's values
        refine chooses fun _ y rv => ?_
        have E := via E rv
        have low := ran.low; have room' := ran.room
        have values := values_ok rv (by omega) (by rw [at_w Blk.portfolio 4 (by decide) (by decide)]; exact in' 4 (by decide))
        have vfit : vp.toNat + 64 ≤ ACC_MEM_LO.toNat := by omega
        have above_w : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → y.mem a = w.mem a := fun a la => values.wrote.mem a (.inr (by omega))
        have hy : y.cpiHandler = s.cpiHandler := (handler_ok rv).trans hw
        have ry : Ran (k + 40 + 64 + 1480) s y := by
          refine ⟨fun x hx hl => ?_, ?_, ?_⟩
          · exact (values.wrote.mem x (.inr (by omega))).trans ((ran.mem x (by omega) hl).trans (z8.ran.mem x hx hl))
          · rw [values.wrote.sp]; exact Nat.le_trans ran.low z8.low
          · rw [values.wrote.sp]
            refine Nat.le_trans z8.room (Nat.le_trans (Nat.add_le_add_right ran.room _) (Nat.le_of_eq ?_))
            ac_rfl
        have s1sp : s1.stackSp.toNat = vp.toNat := by rw [vsp]
        have ysp : y.stackSp.toNat ≤ vp.toNat := by rw [values.wrote.sp, ← s1sp]; exact ran.low
        have yroom : s.stackSp.toNat ≤ y.stackSp.toNat + 2624 := Nat.le_trans ry.room (Nat.add_le_add_left (by omega) _)
        have slot_y (j : UInt64) (l : j.toNat < 21) : y.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) := i.same ry j l
        have slotP (j : UInt64) (l : j.toNat < 13) : y.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j) := by
          have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
          rw [shift]; exact slot_y (j + 1) (by omega)
        have input : Input y arr 21 := ⟨by omega, i.high, fun j l => by rw [slot_y j l]; exact in' j l,
          fun j k lj lk => by rw [slot_y j lj, slot_y k lk]; exact i.apart j k lj lk⟩
        have party : Party y way (s.readU64 (arr + 8 * 11)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 15)) (s.readU64 (arr + 8 * 14))
            (s.readU64 (arr + 8 * 20)) := by
          have p1 := (pt7.keep vu.ran).keep ran
          have wh := p1.high
          have wl := p1.low
          refine ⟨by rw [values.wrote.sp]; exact wl, p1.high, ?_, p1.accounts, p1.apart⟩
          have keep (o : UInt64) (l : o.toNat ≤ 32) : y.readU64 (way + o) = w.readU64 (way + o) := by
            have e : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
            have := pt7.low
            exact values.wrote.r64 (.inr (by omega)) (by omega)
          rw [keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide), keep _ (by decide)]
          exact p1.words
        -- what the request says, as the program sees it now
        have own14 : readPubkey s (s.readU64 (arr + 8 * 14) + 40) = readPubkey s program := accepted.request.1
        have own1 : readPubkey s1 (s.readU64 (arr + 8 * 14) + 40) = readPubkey s program :=
          (z8.name n14.1 (by decide)).trans own14
        have sw : Kept (s.readU64 (arr + 8 * 14)) s1 w := leaves.kept _ a14 (.inl rfl) (requestShield.of handler1) own1
        have request (o : UInt64) (l : o.toNat ≤ 4096) :
            y.readU64 (s.readU64 (arr + 8 * 14) + 88 + o) = s.readU64 (s.readU64 (arr + 8 * 14) + 88 + o) := by
          exact (above_data above_w a14 l).trans ((sw.word a14.2 l).trans (z8.word n14.2 l))
        have request_byte (o : UInt64) (l : o.toNat ≤ 4000) :
            y.readU8 (s.readU64 (arr + 8 * 14) + 88 + o) = s.readU8 (s.readU64 (arr + 8 * 14) + 88 + o) :=
          (above_record above_w a14 l).trans ((sw.byte a14.2 (by omega)).trans (z8.byte n14.2 (by omega)))
        have amount := request Req.amount (by decide)
        have name_y (k : UInt64) (l : RunningKey k) : readPubkey y (s.readU64 (arr + 8 * k) + 8) = readPubkey s (s.readU64 (arr + 8 * k) + 8) :=
          (above_key above_w (in' k l.low) (by decide)).trans (key_w k l)
        have upto : Named (s.readU64 (arr + 8 * 14)) s y :=
          ((named_uses a14 top z8).trans (named_kept a14 sw)).trans (named_above a14 above_w)
        have uq : Uses 1400 s s1 := z8.more (by omega)
        have a1 := in' 1 (by decide)
        have poolOwner : readPubkey y (s.readU64 (arr + 8 * 1) + 40) = readPubkey s program := by
          refine (above_key above_w a1 (by decide)).trans (Eq.trans ?_ ((z8.name (near' 1 (by decide)).1 (by decide)).trans checked.pool.1))
          have at1 := a1.2
          have e40 : (s.readU64 (arr + 8 * 1) + 40).toNat = (s.readU64 (arr + 8 * 1)).toNat + 40 :=
            plus (n := 40) (by change (s.readU64 (arr + 8 * 1)).toNat + 40 < 2 ^ 64; omega)
          refine key_same (by omega) fun x x1 x2 => rest x ⟨by omega, by omega, by omega⟩ fun f k => .inl ?_
          have small : ∀ f ∈ LpFees.feeFields, f.1.toNat < 4000 := by decide
          have l := small f k
          have e : (s.readU64 (arr + 8 * 1) + 88 + f.1).toNat = (s.readU64 (arr + 8 * 1)).toNat + 88 + f.1.toNat :=
            data_word a1 (by omega)
          omega
        have lotOwner : s.readU64 (arr + 8 * 20) ≠ s.readU64 (arr + 8 * 1) →
            Shields s (readPubkey s program) (s.readU64 (arr + 8 * 20)) →
            readPubkey s (s.readU64 (arr + 8 * 20) + 40) = readPubkey s program →
            readPubkey y (s.readU64 (arr + 8 * 20) + 40) = readPubkey s program := fun ne lsh lown => by
          have a20 := in' 20 (by decide)
          have own20 := (z8.name (near' 20 (by decide)).1 (by decide)).trans lown
          have kept := leaves.kept _ a20 (.inr ⟨rfl, ne⟩) (lsh.of handler1) own20
          exact (above_key above_w a20 (by decide)).trans ((kept.owner a20.2).trans own20)
        have read : Reading s w y arr program way vp :=
          { input := input, party := party, above := above, low := ysp, high := by have := pt7.low; omega, room := yroom,
            depositRoom := fun z => Nat.le_trans ry.room (Nat.add_le_add_left (by have := kz z; omega) _),
            runtime := hy, slots := slot_y, values := values, read := rv, kept := above_w, block := slot_w, request := request,
            requestByte := request_byte, owner := (above_key above_w a14 (by decide)).trans ((sw.owner a14.2).trans own1),
            names := name_y, upto := upto, poolOwner := poolOwner, lotOwner := lotOwner, lotChecked := chk }
        obtain ⟨l2, r2⟩ := follows accepted s1 w y way vp (hM.trans tie) (fun k => (congrFun hN k).trans (reach k)) handler1 uq se read
        exact ⟨l2, r2.1, fun a u e => ⟨accepted, r2.2 a u e⟩⟩
      dsimp only at E P ⊢
      split
      case isTrue zero =>
        simp only [ite_eq_left zero] at E P
        refine chooses fun _ u0 d => ?_
        have E := via E d
        have P := fun k => via (P k) d
        have p2 : u0 = s1 := by
          obtain ⟨b1, b2⟩ := acc_ok.mp d; exact b2
        rw [p2] at E P ⊢; clear p2 d
        refine chooses fun _ u0 d => ?_
        have E := via E d
        have P := fun k => via (P k) d
        have p2 : u0 = s1 := (load64_ok.mp d).2
        rw [p2] at E P ⊢; clear p2 d
        refine chooses fun _ u0 d => ?_
        have E := via E d
        have P := fun k => via (P k) d
        have p2 : u0 = s1 := Reads.same _ _ _ d
        rw [p2] at E P ⊢; clear p2 d
        refine chooses fun _ u0 d => ?_
        have E := via E d
        have P := fun k => via (P k) d
        have p2 : u0 = s1 := (require_ok.mp d).2
        rw [p2] at E P ⊢; clear p2 d
        exact settled _ (ite_eq_left zero) P E
      case isFalse other =>
        simp only [ite_eq_right other] at E P
        exact settled _ (ite_eq_right other) P E
  have above : way.toNat + 40 ≤ arr.toNat := by omega
  have h5 : t5.cpiHandler = s.cpiHandler := by
    rw [ht5]
    exact (handler_ok al).trans ((handler_ok k2).trans (handler_ok k1))
  split
  · rename_i yes
    simp only [ite_eq_left yes] at E P
    refine chooses fun x u0 d => ?_
    have E := via E d
    have P := fun k => via (P k) d
    obtain ⟨p1, p2⟩ := acc_ok.mp d
    rw [p2] at E P ⊢; clear p2 d
    refine chooses fun _ t6 d => ?_
    have E := via E d
    have P := fun k => via (P k) d
    have checkedLot : LotChecked s arr program := fun _ _ => by
      have is := reserved_is d
      have x20 := p1.trans (i.same u5.ran 20 (by decide))
      rw [x20, u5.word (near' 20 (by decide)).1 (by decide), u5.name (near' 20 (by decide)).1 (by decide),
        u5.word (near' 20 (by decide)).2 (by decide)] at is
      have g := u5.name (o := 0) own (by decide)
      rw [UInt64.add_zero] at g
      rw [g] at is
      exact is
    have res := reserved_ok d (by have := u5.room; omega)
    have ub := u5.trans res
    exact finish t6 _ ub (by omega) (fun z => by rw [noLot z] at yes; exact absurd yes (by decide)) (party.keep res.ran) above ((handler_ok d).trans h5) checkedLot E P
  · rename_i no
    simp only [ite_eq_right no] at E P
    have unchecked : LotChecked s arr program := fun one flags => absurd (mustLot one flags) no
    exact finish t5 _ u5 (by omega) (fun _ => by omega) party above h5 unchecked E P

/-- **Fee settlement inside an execution leaves the words of the locked shares.** `q` is the state in which the fees are
    settled and `w` the one after: the pool's locked shares, lock epoch and settled unpaid amount are those of `s`, and so
    are the epoch of a reserved lot of this program. -/
theorem fees_keep {arr program : UInt64} {s q w : SvmState} (i : Input s arr 21)
    (room : 4096 ≤ s.stackSp.toNat) (poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program)) (checked : Executable s program (fun j => s.readU64 (arr + 8 * j)))
    (handler : q.cpiHandler = s.cpiHandler) (uq : Uses 1400 s q)
    (se : settleFees (arr + 8) (s.readU64 (arr + 8 * 1) + 88) q = .ok () w) :
    (∀ o : UInt64, o.toNat = 504 ∨ o.toNat = 512 ∨ o.toNat = 608 →
      w.readU64 (s.readU64 (arr + 8 * 1) + 88 + o) = s.readU64 (s.readU64 (arr + 8 * 1) + 88 + o)) ∧
    (s.readU64 (arr + 8 * 20) ≠ s.readU64 (arr + 8 * 1) → Shields s (readPubkey s program) (s.readU64 (arr + 8 * 20)) →
      readPubkey s (s.readU64 (arr + 8 * 20) + 40) = readPubkey s program →
      w.readU64 (s.readU64 (arr + 8 * 20) + 88 + Lot.epoch) = s.readU64 (s.readU64 (arr + 8 * 20) + 88 + Lot.epoch)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have near' (k : UInt64) (l : k.toNat < 21) : Near s (s.readU64 (arr + 8 * k)) ∧ Near s (s.readU64 (arr + 8 * k) + 88) :=
    near (i.acc k l) top
  have e8 : (arr + 8).toNat = arr.toNat + 8 := plus (by simp; omega)
  have b : Block s (arr + 8) := ⟨by omega, by omega, fun j l => by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact i.acc (j + 1) (by omega)⟩
  have slot (j : UInt64) (l : j.toNat < 13) : q.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j) := b.same uq.ran l
  have poolP : q.readU64 (arr + 8 + 8 * Blk.pool) = s.readU64 (arr + 8 * 1) := by
    rw [slot _ (by decide), shift]; rfl
  have coreP : q.readU64 (arr + 8 + 8 * Blk.core) = s.readU64 (arr + 8 * 12) := by
    rw [slot _ (by decide), shift]; rfl
  have pool88 := checked.pool
  have mine : readPubkey q (s.readU64 (arr + 8 * 1) + 40) = readPubkey s program :=
    (uq.name (near' 1 (by decide)).1 (by decide)).trans pool88.1
  have size : q.readU64 (s.readU64 (arr + 8 * 1) + 80) = poolSize :=
    (uq.word (near' 1 (by decide)).1 (by decide)).trans pool88.2.1
  have magic : q.readU64 (s.readU64 (arr + 8 * 1) + 88) = poolMagic := by
    have y := uq.word (o := 0) (near' 1 (by decide)).2 (by decide)
    rw [UInt64.add_zero] at y
    exact y.trans pool88.2.2
  have step := settle_step (block := arr + 8) (v := q) (key := readPubkey s program)
    (A := fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)) (W := fun _ => False) (b.keep uq.ran)
    (by have := uq.room; omega) (by rw [poolP]; exact mine) (by rw [poolP]; exact size) (by rw [poolP]; exact magic)
    (by rw [poolP]; exact poolShield.of handler) (keys.of handler)
    (by rw [coreP]; exact ⟨12, by simp [RunningKey], rfl⟩)
    (by rw [coreP, uq.name (near' 12 (by decide)).1 (by decide), checked.core]; exact Ne.symm ids.1)
    (by rw [poolP]; exact block_in (i.clear 1 (by decide)) slot)
    (fun x ⟨j, m, e⟩ => by rw [poolP, e]; exact i.apart j 1 (RunningKey.low m) (by decide))
    (fun _ h => h.elim) (fun _ h => h.elim)
    (fun x ⟨j, m, e⟩ _ => by rw [e]; exact block_in (i.clear j (RunningKey.low m)) slot)
  rw [poolP] at step
  have z := step.2 () w se
  have x : extent = 10328 := rfl
  have pa := (i.acc 1 (by decide)).2
  have pa1 := (i.acc 1 (by decide)).1
  have c88 : (s.readU64 (arr + 8 * 1) + 88).toNat = (s.readU64 (arr + 8 * 1)).toNat + 88 :=
    plus (by change _ + 88 < 2 ^ 64; omega)
  refine ⟨fun o m => ?_, fun other lsh lown => ?_⟩
  · have eo : (s.readU64 (arr + 8 * 1) + 88 + o).toNat = (s.readU64 (arr + 8 * 1)).toNat + 88 + o.toNat := by
      rw [plus (by omega), c88]
    refine (read64_same (by omega) fun y y1 y2 => z.2.2 y ⟨by omega, by omega⟩ fun f mf => ?_).trans
      (uq.word (near' 1 (by decide)).2 (by omega))
    have ef (o' : UInt64) (l : o'.toNat ≤ 700) : (s.readU64 (arr + 8 * 1) + 88 + o').toNat =
        (s.readU64 (arr + 8 * 1)).toNat + 88 + o'.toNat := by rw [plus (by omega), c88]
    have bound : f.1.toNat + f.2 ≤ 504 ∨ (520 ≤ f.1.toNat ∧ f.1.toNat + f.2 ≤ 608) ∨ (616 ≤ f.1.toNat ∧ f.1.toNat ≤ 700) := by
      simp only [feeFields, List.mem_cons, List.not_mem_nil, or_false] at mf
      rcases mf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [ef f.1 (by omega)]
    omega
  · have al := i.acc 20 (by decide)
    have ap : LpFees.Apart (s.readU64 (arr + 8 * 20)) (s.readU64 (arr + 8 * 1)) :=
      (i.apart 20 1 (by decide) (by decide)).resolve_left other
    have kept := LpFees.settle_kept (block := arr + 8) (program := s.readU64 (arr + 8 * 1) + 40)
      (x := s.readU64 (arr + 8 * 20)) (s := q) (t := w) (u := ()) (b.keep uq.ran) (by have := uq.room; omega)
      (by rw [poolP]; exact ⟨rfl, size, magic⟩) (by rw [poolP, mine]; exact poolShield.of handler)
      (by rw [coreP]; exact keys_part (keys.of handler) (fun _ h => h ▸ ⟨12, by simp [RunningKey], rfl⟩))
      (by rw [coreP, mine, uq.name (near' 12 (by decide)).1 (by decide), checked.core]; exact Ne.symm ids.1)
      (by rw [coreP]; exact block_in (i.clear 12 (by decide)) slot) (by rw [poolP]; exact block_in (i.clear 1 (by decide)) slot)
      al (by rw [poolP]; exact ap) (block_in (i.clear 20 (by decide)) slot)
      (by rw [mine]; exact lsh.of handler)
      (by rw [mine, uq.name (near' 20 (by decide)).1 (by decide)]; exact lown)
      (by rw [poolP]; exact se)
    exact (kept.word al.2 (by decide)).trans (uq.word (near' 20 (by decide)).2 (by decide))

/-- **The redemption of a running pool.** The shares of the request go back to the account fixed in it, or they are burned
    and at most their part of the pool is paid, to the account fixed in the request or recorded as owed. -/
theorem execute_redemption {arr program count : UInt64} {s : SvmState} (i : Input s arr 21) (own : Near s program)
    (room : 4096 ≤ s.stackSp.toNat)
    (poolShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (requestShield : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 14)))
    (keys : AddressesKept s (fun x => ∃ j : UInt64, RunningKey j ∧ x = s.readU64 (arr + 8 * j)))
    (ids : DistinctIds (readPubkey s program))
    (burns : BurnSupply s (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
      (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount))) (s.readU64 (arr + 8 * 2)))
    (redemption : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) ≠ 0) :
    ∃ l, Runs l (fun t => Accepted s arr program ∧ Outcome s arr program count l t) (executeLpRequest arr program count) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low
  have in' (k : UInt64) (l : k.toNat < 21) : Account (s.readU64 (arr + 8 * k)) := i.acc k l
  have a14 := in' 14 (by decide)
  have nz : ¬ (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) == 0) = true := by simpa using redemption
  refine execute_running i own room poolShield requestShield keys ids (fun _ back t one kept stays _ => ?_)
    (fun accepted q w y way vp tie reached handler1 uq se read => ?_)
  · dsimp only
    rw [ite_eq_right nz]
    exact .inl ⟨[], back, rfl, one, .inl rfl, kept, stays⟩
  obtain ⟨input, party, above, ysp, vhigh, yroom, -, hy, slot_y, values, -, above_w, slot_w, request, request_byte, own14, name_y, upto, poolOwner, lotOwner, lotChecked⟩ := read
  rw [ite_eq_right nz] at tie ⊢
  have checked := accepted.accounts
  have different : s.readU64 (arr + 8 * 14) ≠ s.readU64 (arr + 8 * 1) := fun e => by
    have a := accepted.request.2.1
    have b := checked.pool.2.1
    rw [e, b] at a
    exact absurd a (by decide)
  have away : LpFees.Apart (s.readU64 (arr + 8 * 14)) (s.readU64 (arr + 8 * 1)) :=
    (i.apart 14 1 (by decide) (by decide)).resolve_left different
  have slotP (j : UInt64) (l : j.toNat < 13) : y.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 + 8 * j) := by
    have j1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [shift]; exact slot_y (j + 1) (by omega)
  have at_w (j k : UInt64) (l : j.toNat < 13) (e : j + 1 = k) : w.readU64 (arr + 8 + 8 * j) = s.readU64 (arr + 8 * k) :=
    (slot_w j l).trans (by rw [shift, e])
  have amount := request Req.amount (by decide)
  have shareMint_w := at_w Blk.shareMint 2 (by decide) (by decide)
  have pool_w := at_w Blk.pool 1 (by decide) (by decide)
  have portfolio_w := at_w Blk.portfolio 4 (by decide) (by decide)
  have supply_y : y.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) = w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) :=
    above_data above_w (in' 2 (by decide)) (by decide)
  have vT : y.readU64 (vp + Val.total) = w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) +
      w.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares) := by
    rw [values.total, shareMint_w, pool_w]
  have vE : y.readU64 (vp + Val.equity) = w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) +
      w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.lockedMm) := by
    rw [values.equity, portfolio_w]
  have vC : y.readU64 (vp + Val.capital) = w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) := by
    rw [values.capital, portfolio_w]
  have order : shares (fun j => y.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
        (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount)) =
      shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8
        (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount)) := by
    simp only [LpPool.shares]
    rw [slotP _ (by decide), slotP _ (by decide), slotP _ (by decide)]
  have run := redemption_runs (arr := arr) (way := way) (vp := vp) (s := y) (key := readPubkey s program) input
    (by rw [slot_y 11 (by decide), slot_y 1 (by decide), slot_y 15 (by decide), slot_y 14 (by decide), slot_y 20 (by decide)]
        exact party)
    above ysp vhigh (by omega)
    (by rw [values.ordinary, shareMint_w, slot_y 2 (by decide), supply_y])
    (by rw [slot_y 2 (by decide), supply_y]; have q := values.fits; rw [shareMint_w] at q; exact q)
    (by rw [slot_y 14 (by decide)]; exact requestShield.of hy)
    (by rw [slot_y 14 (by decide)]; exact own14)
    (by rw [slot_y 14 (by decide), request_byte _ (by decide)]; exact redemption)
    (by rw [slot_y 11 (by decide), slot_y 12 (by decide)]
        refine keys_part (keys.of hy) fun x h => ?_
        rcases h with rfl | rfl
        · exact ⟨11, by decide, rfl⟩
        · exact ⟨12, by decide, rfl⟩)
    (by rw [slot_y 11 (by decide), name_y 11 (by decide)]; exact checked.token)
    (by rw [slot_y 12 (by decide), name_y 12 (by decide)]; exact checked.core)
    ids
    (by rw [slot_y 19 (by decide), slot_y 14 (by decide), slot_y 2 (by decide), amount, order]
        intro u v ix infos m seeds q h
        exact burns u v ix infos m seeds q (h.trans hy))
    (by rw [slot_y 14 (by decide), slot_y 1 (by decide)]; exact away)
    (by rw [slot_y 1 (by decide)]; exact poolOwner)
    s hy (shares (fun j => s.readU64 (arr + 8 + 8 * j)) (s.readU64 (arr + 8 * 19)) 8 (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount)))
    (fun j which => by
      have l : RunningKey j := by rcases which with rfl | rfl <;> decide
      rw [slot_y j l.low]
      exact name_y j l)
    (by rw [slot_y 19 (by decide), slot_y 14 (by decide), amount, order])
    (readPubkey s (s.readU64 (arr + 8 * 14) + 88 + Req.user))
    (by rw [slot_y 15 (by decide), name_y 15 (by decide)]; exact accepted.user)
    (fun x => s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x ≠ 0 → Shields s (readPubkey s program) (s.readU64 (arr + 8 * 20)))
    (fun x shield locked flags => by
      rw [slot_y 14 (by decide)] at locked flags
      rw [amount] at locked
      rw [request_byte _ (by decide)] at flags
      have one : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 1 := by
        have l := UInt8.le_iff_toNat_le.mp accepted.kind
        refine UInt8.toNat.inj ?_
        have : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind)).toNat ≠ 0 := fun z => redemption (UInt8.toNat.inj z)
        simp only [UInt8.toNat_one] at l ⊢; omega
      obtain ⟨size, owner, -⟩ := lotChecked one flags
      have other : s.readU64 (arr + 8 * 20) ≠ s.readU64 (arr + 8 * 1) := fun e => by
        have b := accepted.accounts.pool.2.1
        rw [e, b] at size
        exact absurd size (by decide)
      rw [slot_y 20 (by decide)]
      exact lotOwner other (shield locked) owner)
  dsimp only at run
  rw [slot_y 14 (by decide)] at run
  obtain ⟨l2, r2⟩ := run
  refine ⟨l2, r2.1, fun a u e => ?_⟩
  have out := r2.2 a u e
  have settles : Settles executeRedemption s arr program count q w way vp := ⟨reached, tie, handler1, uq, se⟩
  have stays_of (k : SameNames y u (s.readU64 (arr + 8 * 14))) : SameNames s u (s.readU64 (arr + 8 * 14)) := by
    have z := upto.keys a14
    exact ⟨k.1.trans z.1, k.2.trans z.2⟩
  rcases out with ⟨back, el, one, kept, stays⟩ | ⟨x, pay, dest, el, pr⟩
  · rw [slot_y 11 (by decide), slot_y 19 (by decide), slot_y 2 (by decide), slot_y 17 (by decide), slot_y 1 (by decide)] at el
    rw [amount] at one stays
    rw [amount, request_byte _ (by decide)] at kept
    exact .inl ⟨_, back, by rw [el], one, .inr ⟨q, w, way, vp, settles, rfl⟩, kept, fun nz' => stays_of (stays nz')⟩
  · rw [slot_y 19 (by decide), amount, order,
      payoutTo_congr (P := fun j => y.readU64 (arr + 8 + 8 * j)) (R := fun j => s.readU64 (arr + 8 + 8 * j)) slotP] at el
    rw [slot_y 18 (by decide)] at el
    have vQ : y.readU64 (vp + Val.available) = availableQuote (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital))
        (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) + w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.lockedMm))
        (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.margin)) := by
      rw [values.available, portfolio_w]
    have vR : y.readU64 (vp + Val.profit) = profitOf w (s.readU64 (arr + 8 * 4)) := by rw [values.profit, portfolio_w]
    rw [slot_y 2 (by decide), slot_y 16 (by decide), slot_y 18 (by decide), slot_y 10 (by decide),
      slot_y 15 (by decide), slot_y 20 (by decide), slot_y 1 (by decide), amount, supply_y, vT, vE, vC, vQ,
      vR] at pr
    have priced : Priced s u (s.readU64 (arr + 8 * 14)) (w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply))
        (w.readU64 (s.readU64 (arr + 8 * 2) + 88 + mintSupply) + w.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares))
        (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) + w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.lockedMm))
        (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital))
        (availableQuote (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital))
          (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.capital) + w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.lockedMm))
          (w.readU64 (s.readU64 (arr + 8 * 4) + 88 + Pfl.margin)))
        (profitOf w (s.readU64 (arr + 8 * 4))) dest (s.readU64 (arr + 8 * 16)) (s.readU64 (arr + 8 * 18))
        (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount)) x pay
        (Holds w (s.readU64 (arr + 8 * 16)) quoteMint (readPubkey s (s.readU64 (arr + 8 * 15) + 8)))
        (Creates s u (readPubkey s program) (s.readU64 (arr + 8 * 20)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 14))
          (w.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares))
          (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x)) := by
      have written : Creates s u (readPubkey s program) (s.readU64 (arr + 8 * 20)) (s.readU64 (arr + 8 * 1)) (s.readU64 (arr + 8 * 14))
          (w.readU64 (s.readU64 (arr + 8 * 1) + 88 + Pool.lockedShares))
          (s.readU64 (s.readU64 (arr + 8 * 14) + 88 + Req.amount) - x) := fun nz ne1 ne14 lsh lown psh _ => by
        have q := pr.written
        rw [above_data above_w (in' 1 (by decide)) (by decide)] at q
        obtain ⟨locked, stays⟩ := q nz ne1 ne14 (lsh.of hy) (lotOwner ne1 lsh lown) (psh.of hy) poolOwner
        have fees := fees_keep i room poolShield keys ids checked handler1 uq se
        have same (o : UInt64) (m : o.toNat = 512 ∨ o.toNat = 608) :
            y.readU64 (s.readU64 (arr + 8 * 1) + 88 + o) = s.readU64 (s.readU64 (arr + 8 * 1) + 88 + o) :=
          (above_data above_w (in' 1 (by decide)) (by omega)).trans (fees.1 o (by omega))
        exact ⟨locked, stays.epoch.trans (same _ (.inl rfl)), stays.unpaid.trans (same _ (.inr rfl)),
          stays.lotEpoch.trans (same _ (.inl rfl))⟩
      refine ⟨pr.burned, pr.calculated, pr.part, ?_, ?_, pr.funded, written, ?_, ?_⟩
      · have q := pr.forfeit
        rw [request _ (by decide)] at q
        exact q
      · intro nz'
        have q := pr.locked nz'
        rw [request_byte _ (by decide)] at q
        exact q
      · have q := pr.asked
        rw [request _ (by decide), request_byte _ (by decide)] at q
        exact q
      · rcases pr.dest with ⟨d, held⟩ | ⟨d, owes, k⟩ | z
        · rw [name_y 10 (by decide), name_y 15 (by decide), checked.quote] at held
          exact .inl ⟨d, above_holds above_w (in' 16 (by decide)) held⟩
        · exact .inr (.inl ⟨d, owes, stays_of k⟩)
        · exact .inr (.inr z)
    refine .inr ⟨q, w, way, vp, x, pay, dest, settles, by rw [el], priced, fun nz' => ?_⟩
    have one : s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind) = 1 := by
      have l := UInt8.le_iff_toNat_le.mp accepted.kind
      have z : (s.readU8 (s.readU64 (arr + 8 * 14) + 88 + Req.kind)).toNat ≠ 0 := fun h => redemption (UInt8.toNat.inj h)
      have c : (1 : UInt8).toNat = 1 := rfl
      exact UInt8.toNat.inj (by omega)
    obtain ⟨size, owner, empty⟩ := lotChecked one (priced.locked nz')
    refine ⟨fun h => ?_, fun h => ?_, owner, empty⟩
    · have z := checked.pool.2.1
      change s.readU64 (arr + 8 * 20) = s.readU64 (arr + 8 * 1) at h
      rw [h] at size
      rw [size] at z
      exact absurd z (by decide)
    · have z := accepted.request.2.1
      change s.readU64 (arr + 8 * 20) = s.readU64 (arr + 8 * 14) at h
      rw [h] at size
      rw [size] at z
      exact absurd z (by decide)

end PerpUpG0003.LpRunning