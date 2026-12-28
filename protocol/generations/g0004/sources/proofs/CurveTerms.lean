/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The terms of a curve are those that its opener signed: an accepted `openCurve` leaves in the record of the curve the
  target and the fee that the data of the instruction name, whatever the called programs do.
-/
import PerpUpG0004.LoaderCurveJoined
import PerpUpG0004.CurvePlace
import PerpUpG0004.EntryProofs
import LeanSVM.Verify.TransactionDsl

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveTerms

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.CallFrame PerpUpG0004.Curve
open PerpUpG0004.CurveHandlers (curve_part signer_wrote time_ok wrote16)

/-! ### What the steps of an opening keep -/

/-- What does not change while the four accounts are created. `new` is the block that names the payer `a` and the System
    program `y7`, `K` are the accounts of the instruction, `data` its data, and `s` is the state at the start. -/
structure Held (room : UInt64 → Nat) (K : UInt64 → Prop) (new a y7 data : UInt64) (s t : SvmState) : Prop where
  upper : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → t.mem x = s.mem x
  payer : t.readU64 (new + New.payer) = a
  system : t.readU64 (new + New.system) = y7
  setting : settingOf t = settingOf s
  low : t.stackSp.toNat ≤ new.toNat
  housed : Housed room K t
  names : Names K s t
  signed : ∀ x : UInt64, data.toNat + 8 ≤ x.toNat → x.toNat < data.toNat + 80 → t.mem x = s.mem x

/-- Where the block and the data lie. -/
structure Placed (room : UInt64 → Nat) (K : UInt64 → Prop) (new data : UInt64) (s : SvmState) : Prop where
  block : new.toNat + 64 ≤ s.stackSp.toNat
  top : s.stackSp.toNat < ACC_MEM_LO.toNat
  near : data.toNat < 2 ^ 63
  account : Account (data + 8)
  beside : ∀ y, K y → y ≠ data + 8 ∧ Beside room y (data + 8)

section
variable {room : UInt64 → Nat} {K : UInt64 → Prop} {new a y7 data : UInt64} {s t u : SvmState}

theorem Held.frame {k : Nat} (p : Placed room K new data s) (h : Held room K new a y7 data s t) (f : Frame K k t u) :
    Held room K new a y7 data s u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have b := p.block; have top := p.top; have l := h.low
  have big := p.account.2
  have e0 : (new + New.payer).toNat = new.toNat := by rw [show New.payer = 0 from rfl, UInt64.add_zero]
  have below := p.near
  have es : (new + New.system).toNat = new.toNat + 8 := plus (n := 8) (by simp; omega)
  have e8 : (data + 8).toNat = data.toNat + 8 := plus (by simp; omega)
  exact ⟨fun x l1 l2 => (f.stack x (by omega) l2).trans (h.upper x l1 l2), (f.word (by omega) (by omega)).trans h.payer,
    (f.word (by omega) (by omega)).trans h.system, f.setting.trans h.setting,
    Nat.le_trans f.low l, f.housed (fun _ m => m) h.housed, h.names.trans (f.names (fun _ m => m) h.housed),
    fun x l1 l2 => (f.keeps _ p.account p.beside h.housed x ⟨by omega, by omega, by omega⟩).trans (h.signed x l1 l2)⟩

theorem Held.accounts (h : Held room K new a y7 data s t) : ∀ y, K y → Account y := h.housed.accounts

theorem Held.uses {k : Nat} (p : Placed room K new data s) (h : Held room K new a y7 data s t) (f : Uses k t u)
    (e : settingOf u = settingOf t) : Held room K new a y7 data s u :=
  h.frame p (.of_uses f e (by have := p.block; have := p.top; have := h.low; omega))

/-- Writes into the block behind the payer and the System program. -/
theorem Held.wrote {b k : Nat} (p : Placed room K new data s) (h : Held room K new a y7 data s t) (w : Wrote b k t u)
    (l : new.toNat + 16 ≤ b ∧ b + k ≤ new.toNat + 64) (e : settingOf u = settingOf t) : Held room K new a y7 data s u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have b := p.block; have top := p.top; have big := p.account.1
  have e0 : (new + New.payer).toNat = new.toNat := by rw [show New.payer = 0 from rfl, UInt64.add_zero]
  have es : (new + New.system).toNat = new.toNat + 8 := plus (n := 8) (by simp; omega)
  have far (x : UInt64) (h : s.stackSp.toNat ≤ x.toNat) : u.mem x = t.mem x := w.mem x (by omega)
  have ed : (data + 8).toNat ≤ data.toNat + 8 := by rw [UInt64.toNat_add]; exact Nat.mod_le _ _
  exact ⟨fun x l1 l2 => (far x l1).trans (h.upper x l1 l2), (w.r64 (by omega) (by omega)).trans h.payer,
    (w.r64 (by omega) (by omega)).trans h.system, e.trans h.setting, by rw [w.sp]; exact h.low,
    h.housed.low e fun x l => far x (by omega),
    h.names.trans (names_of_bytes h.housed.accounts fun y m x l _ => far x (by have := (h.housed.accounts y m).1; omega)),
    fun x l1 l2 => (far x (by omega)).trans (h.signed x l1 l2)⟩

/-- A word of the block other than the payer and the System program. -/
theorem Held.put {o v : UInt64} {x : Unit} (p : Placed room K new data s) (h : Held room K new a y7 data s t)
    (e : storeU64 new o v t = .ok x u) (l : 16 ≤ o.toNat ∧ o.toNat + 8 ≤ 64) : Held room K new a y7 data s u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have b := p.block; have top := p.top
  have eo : (new + o).toNat = new.toNat + o.toNat := plus (by omega)
  exact h.wrote p (stored64 e (by omega)) (by omega) (setting_ok e)

/-- A byte of the block behind the two. -/
theorem Held.put8 {o : UInt64} {v : UInt8} {x : Unit} (p : Placed room K new data s) (h : Held room K new a y7 data s t)
    (e : storeU8 new o v t = .ok x u) (l : 16 ≤ o.toNat ∧ o.toNat + 1 ≤ 64) : Held room K new a y7 data s u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have b := p.block; have top := p.top
  have eo : (new + o).toNat = new.toNat + o.toNat := plus (by omega)
  exact h.wrote p (stored8 e) (by omega) (setting_ok e)
end

/-- A write into the block at `p` leaves the accounts as they are. -/
theorem put_far {p o v : UInt64} {x : Unit} {t u : SvmState} (e : storeU64 p o v t = .ok x u) (l : o.toNat + 8 ≤ 64)
    (low : p.toNat + 64 ≤ ACC_MEM_LO.toNat) : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = t.mem a := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have eo : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact fun a h => (stored64 e (by omega)).mem a (by omega)

theorem put_far8 {p o : UInt64} {v : UInt8} {x : Unit} {t u : SvmState} (e : storeU8 p o v t = .ok x u) (l : o.toNat + 1 ≤ 64)
    (low : p.toNat + 64 ≤ ACC_MEM_LO.toNat) : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = t.mem a := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have eo : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact fun a h => (stored8 e).mem a (by omega)

/-- The word at a position of the list. -/
theorem Held.slot {room : UInt64 → Nat} {K : UInt64 → Prop} {new a y7 data arr : UInt64} {n : Nat} {s t : SvmState}
    (h : Held room K new a y7 data s t) (inp : Input s arr n) (i : UInt64) (l : i.toNat < n) :
    t.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have b := inp.low; have c := inp.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  exact read64_same (by omega) fun x l1 l2 => h.upper x (by omega) (by omega)

theorem store_sp {p o v : UInt64} {u : Unit} {s t : SvmState} (h : storeU64 p o v s = .ok u t) :
    t.stackSp.toNat = s.stackSp.toNat := by rw [store64_ok.mp h]; rfl

/-! ### Creating an account -/

/-- Funding, allocation and assignment. -/
theorem create_signed {new target size seeds : UInt64} {u : Unit} {s t : SvmState} (room : 480 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a0 : Account (s.readU64 (new + New.payer))) (a1 : Account target)
    (h : Curve.createSigned new target size seeds s = .ok u t) :
    Frame (fun y => y ∈ [s.readU64 (new + New.payer), target]) 480 s t := by
  unfold Curve.createSigned at h
  past h
  past h
  past h
  take_step payer v0 q at h
  obtain ⟨ep, same⟩ := load64_ok.mp q
  obtain rfl := same.symm
  rw [← ep] at a0 ⊢
  take_step _x v1 fa at h
  have f1 := ReservationProofs.fund_frame (by omega) top a0 a1 fa
  have r1 := f1.room; have l1 := f1.low
  take_step _x v2 al at h
  have f2 := (ReservationProofs.allocate_frame (by omega) (by omega) a1 al).mono (L := fun y => y ∈ [payer, target])
    fun y m => List.mem_cons_of_mem _ m
  have r2 := f2.room; have l2 := f2.low
  past h
  have f3 := (ReservationProofs.assign_frame (by omega) (by omega) a1 h).mono (L := fun y => y ∈ [payer, target])
    fun y m => List.mem_cons_of_mem _ m
  exact (f1.trans f2).trans f3

theorem seed_key_wrote {p key : UInt64} {tag : UInt32} {u : Unit} {s t : SvmState} (h : Curve.seedKey p tag key s = .ok u t)
    (w : p.toNat + 184 < 2 ^ 64) : Wrote p.toNat 184 s t := by
  steps [Curve.seedKey] at h
  obtain ⟨_, x1, h1, h2⟩ := h
  have first := in32 (p := p) (o := 0) (v := tag) (n := 184) (s := s) (by decide) w
  rw [UInt64.add_zero] at first
  exact first.also ((curve_part h1 (by decide) w).also (curve_part h2 (by decide) w))

theorem seed_index_wrote {p : UInt64} {index : UInt16} {u : Unit} {s t : SvmState} (h : Curve.seedIndex p index s = .ok u t)
    (w : p.toNat + 184 < 2 ^ 64) : Wrote p.toNat 184 s t := by
  simp only [Curve.seedIndex, bind_ok, GraduationMoney.store16_ok] at h
  obtain ⟨_, _, rfl, h1⟩ := h
  have e : (p + 168).toNat = p.toNat + 168 := plus (by simp; omega)
  exact ((wrote16 s (p := p + 168) (by omega)).wide (by omega) (by omega)).also (curve_part h1 (by decide) w)

theorem signer_for_wrote {p n v : UInt64} {bump : UInt8} {s t : SvmState} (h : Curve.signerFor p n bump s = .ok v t)
    (l : n.toNat ≤ 3) (w : p.toNat + 184 < 2 ^ 64) : Wrote p.toNat 184 s t := by
  steps [Curve.signerFor] at h
  obtain ⟨_, x, h1, -, rfl⟩ := h
  have e : (16 : UInt64).toNat = 16 := rfl
  exact ((in8 (o := 4) (by decide) w).also (curve_part h1 (by omega) w)).also
    ((in64 (o := 112) (by decide) w).also (in64 (o := 120) (by decide) w))

instance (p k : UInt64) (tag : UInt32) : Silent (Curve.seedKey p tag k) := by silent [Curve.seedKey, Curve.part]
instance (p : UInt64) (i : UInt16) : Silent (Curve.seedIndex p i) := by silent [Curve.seedIndex, Curve.part]
instance (p n : UInt64) (b : UInt8) : Silent (Curve.signerFor p n b) := by silent [Curve.signerFor, Curve.part]

/-- The same after the block for the seeds was taken and filled. -/
theorem seeded {new target size seeds block : UInt64} {u : Unit} {s v0 v t : SvmState} (room : 664 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (nw : s.stackSp.toNat ≤ new.toNat ∧ new.toNat < 2 ^ 63)
    (a0 : Account (s.readU64 (new + New.payer))) (a1 : Account target)
    (al : stackAlloc Curve.seedBlock s = .ok block v0) (w : block.toNat + 184 < 2 ^ 64 → Wrote block.toNat 184 v0 v)
    (hh : settingOf v = settingOf s) (h : Curve.createSigned new target size seeds v = .ok u t) :
    Frame (fun y => y ∈ [s.readU64 (new + New.payer), target]) 664 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have n : Curve.seedBlock.toNat = 184 := rfl
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (by omega)
  rw [n] at e us
  have us := us.wrote (w (by omega)) (by omega)
  have r := us.room; have l := us.low
  have e0 : (new + New.payer).toNat = new.toNat := by rw [show New.payer = 0 from rfl, UInt64.add_zero]
  have same : v.readU64 (new + New.payer) = s.readU64 (new + New.payer) := us.r64 (by omega) (by omega)
  have f := create_signed (by omega) (by omega) (by rw [same]; exact a0) a1 h
  rw [same] at f
  exact (Frame.of_uses us hh top).trans f

theorem create_indexed {new target packed size : UInt64} {bump : UInt8} {u : Unit} {s t : SvmState} (room : 664 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (nw : s.stackSp.toNat ≤ new.toNat ∧ new.toNat < 2 ^ 63)
    (a0 : Account (s.readU64 (new + New.payer))) (a1 : Account target)
    (h : Curve.createIndexed new target packed bump size s = .ok u t) :
    Frame (fun y => y ∈ [s.readU64 (new + New.payer), target]) 664 s t := by
  unfold Curve.createIndexed at h
  take_step block v0 al at h
  have hh := setting_ok al
  past h
  nx _x v1 k1 at h hh
  nx _x v2 k2 at h hh
  nx seeds v3 k3 at h hh
  exact seeded room top nw a0 a1 al (fun w => ((seed_key_wrote k1 w).also (seed_index_wrote k2 w)).also
    (signer_for_wrote k3 (by decide) w)) hh h

theorem create_escrow {new target : UInt64} {tag : UInt32} {bump : UInt8} {u : Unit} {s t : SvmState} (room : 664 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (nw : s.stackSp.toNat ≤ new.toNat ∧ new.toNat < 2 ^ 63)
    (a0 : Account (s.readU64 (new + New.payer))) (a1 : Account target)
    (h : Curve.createEscrow new target tag bump s = .ok u t) :
    Frame (fun y => y ∈ [s.readU64 (new + New.payer), target]) 664 s t := by
  unfold Curve.createEscrow at h
  take_step block v0 al at h
  have hh := setting_ok al
  past h
  nx _x v1 k1 at h hh
  nx seeds v2 k2 at h hh
  exact seeded room top nw a0 a1 al (fun w => (seed_key_wrote k1 w).also (signer_for_wrote k2 (by decide) w)) hh h

/-! ### The length of the new record -/

/-- A state `u` in which the opening that began in `s` may create the curve account: the accounts are those of `s`, byte for byte,
    the called programs are those of `s`, the stack has the room that `createCurve` needs, and the block at `new` lies above it and
    names the payer and the System program. -/
structure Creating (s : SvmState) (payer system new : UInt64) (u : SvmState) : Prop where
  stack : 664 ≤ u.stackSp.toNat
  top : u.stackSp.toNat < ACC_MEM_LO.toNat
  above : u.stackSp.toNat ≤ new.toNat ∧ new.toNat + 64 ≤ ACC_MEM_LO.toNat
  setting : settingOf u = settingOf s
  accounts : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = s.mem a
  payer : u.readU64 (new + New.payer) = payer
  system : u.readU64 (new + New.system) = system

/-- **What an opening takes from the System program.** Every accepted `createCurve`, which orders at most a Transfer to the address,
    an Allocate of the 576 bytes and an Assign, leaves the account at `target` with that length, if it begins in a state as
    `Creating` describes it. That the run reaches such a state is proved, not asked. The reason is that Allocate gives the address
    the ordered length and the other two leave it. It is a hypothesis of the theorem that uses it, never an axiom. -/
def Sizes (s : SvmState) (payer system target : UInt64) : Prop :=
  readPubkey s (system + 8) = Pubkey.zero →
    ∀ (new packed : UInt64) (bump : UInt8) (u v : SvmState), Creating s payer system new u →
      createCurve new target packed bump u = .ok () v → v.readU64 (target + 80) = curveSize

/-- The length of an account that no call may write is as it was. -/
theorem Held.length {room : UInt64 → Nat} {K L W : UInt64 → Prop} {new a y7 data c : UInt64} {k : Nat} {s t u : SvmState}
    (h : Held room K new a y7 data s t) (g : Guard L W k t u) (sub : ∀ y, L y → K y) (mine : K c)
    (apart : ∀ y, W y → readPubkey s (c + 8) ≠ readPubkey s (y + 8)) : u.readU64 (c + 80) = t.readU64 (c + 80) := by
  have ac := h.accounts c mine
  have c1 := ac.1; have c2 := ac.2
  have e80 : (c + 80).toNat = c.toNat + 80 := plus (by simp; omega)
  have same := g.spares room c ac (fun y m => h.housed.beside y c (sub y m) mine) (h.housed.sub sub) fun y m => by
    rw [h.names _ mine, h.names _ (sub y (g.sub y m))]; exact apart y m
  exact read64_same (by omega) fun x l1 l2 => same x ⟨by omega, by omega, by omega⟩

/-- `InitializeMint2` of the Token program: it is given the mint only. -/
theorem init_mint {token mint authority : UInt64} {u : Unit} {s t : SvmState} (room : 152 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account mint) (h : initMint token mint authority s = .ok u t) :
    Frame (fun y => y ∈ [mint]) 152 s t := by
  unfold initMint at h
  take_step buf s0 al at h
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (152 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (152 : UInt64).toNat = 152 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 152 < 2 ^ 64 := by omega
  nx _x v1 d1 at h hh
  have us := us.wrote (store8_ok.mp d1 ▸ in8 (p := buf) (o := 112) (n := 152) (by decide) w) (by omega)
  nx _x v2 d2 at h hh
  have us := us.wrote (store8_ok.mp d2 ▸ in8 (p := buf) (o := 113) (n := 152) (by decide) w) (by omega)
  nx _x v3 d3 at h hh
  have us := us.wrote (copy_wrote d3 (n := 152) (by decide) w) (by omega)
  nx _x v4 d4 at h hh
  have us := us.wrote (store8_ok.mp d4 ▸ in8 (p := buf) (o := 146) (n := 152) (by decide) w) (by omega)
  have f0 : Filled v4 v4 buf 56 112 [] := .start
  nx _x v5 m1 at h hh
  nx _x v6 i1 at h hh
  have f1 := f0.add m1 i1 (a' := mint) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 112 152 v6 v6 := .refl
  nx _x v7 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  refine send_frame (b := buf) (i := 56) (cnt := 1) (n := 112) us e top f1 r hh rfl (by simp) h fun p m => ?_
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  subst m
  exact ⟨by simp, a1⟩

/-! ### Before the first creation -/

instance (n a e : UInt64) (tag : UInt32) : Silent (Curve.checkEscrow n a tag e) := by
  silent [Curve.checkEscrow, Curve.findSeeds, Curve.absent, Curve.systemKey, Curve.keyIs, AccountView.dataLen]
instance (n a p e : UInt64) : Silent (Curve.checkIndexed n a p e) := by
  silent [Curve.checkIndexed, Curve.findSeeds, Curve.absent, Curve.systemKey, Curve.keyIs, AccountView.dataLen]
instance (a d : UInt64) : Silent (openingTerms a d) := by silent [openingTerms]
instance (n a z : UInt64) : Reads (Curve.checkFunding n a z) := by
  only_reads [Curve.checkFunding, Curve.fundTarget, Curve.add, AccountView.lamports]

theorem find_seeds_wrote {p n g a e : UInt64} {b : UInt8} {s t : SvmState} (h : Curve.findSeeds p n g a e s = .ok b t)
    (w : p.toNat + 184 < 2 ^ 64) : Wrote p.toNat 184 s t := by
  unfold Curve.findSeeds at h
  take_step rc v q at h
  past h
  past h
  past h
  rw [reads h]
  exact find_wrote q (by decide) w

theorem check_escrow_uses {n a e : UInt64} {tag : UInt32} {b : UInt8} {s t : SvmState} (h : Curve.checkEscrow n a tag e s = .ok b t)
    (room : 184 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Uses 184 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Curve.checkEscrow at h
  take_step p v0 al at h
  have z : Curve.seedBlock.toNat = 184 := rfl
  obtain ⟨eq, -, us⟩ := alloc_ok al (by decide) (by omega)
  rw [z] at eq us
  past h
  take_step _x v1 k1 at h
  past h
  take_step bump v2 k2 at h
  rw [reads h]
  exact (us.wrote (seed_key_wrote k1 (by omega)) (by omega)).wrote (find_seeds_wrote k2 (by omega)) (by omega)

theorem check_indexed_uses {n a p e : UInt64} {b : UInt8} {s t : SvmState} (h : Curve.checkIndexed n a p e s = .ok b t)
    (room : 184 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Uses 184 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Curve.checkIndexed at h
  take_step q v0 al at h
  have z : Curve.seedBlock.toNat = 184 := rfl
  obtain ⟨eq, -, us⟩ := alloc_ok al (by decide) (by omega)
  rw [z] at eq us
  past h
  take_step _x v1 k1 at h
  take_step _x v2 k2 at h
  past h
  take_step bump v3 k3 at h
  rw [reads h]
  exact ((us.wrote (seed_key_wrote k1 (by omega)) (by omega)).wrote (seed_index_wrote k2 (by omega)) (by omega)).wrote
    (find_seeds_wrote k3 (by omega)) (by omega)

/-- **What `openPrepare` leaves:** the block names the payer of the list, and nothing outside new stack has changed. -/
theorem prepared {room : UInt64 → Nat} {K : UInt64 → Prop} {arr data program new : UInt64} {n : Nat} {u : Unit} {s v t : SvmState}
    (p : Placed room K new data s) (inp : Input s arr n) (big : 8 ≤ n) (housed : Housed room K s) (us : Uses 200 s v)
    (sp : v.stackSp = new) (space : 1000 ≤ v.stackSp.toNat) (hs : settingOf v = settingOf s)
    (h : openPrepare arr data program new v = .ok u t) :
    Held room K new (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) data s t ∧ v.stackSp.toNat ≤ t.stackSp.toNat + 736 ∧
      ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have b := p.block; have top := p.top; have q1 := p.account.1
  have l0 := inp.low
  have ed : (data + 8).toNat ≤ data.toNat + 8 := by rw [UInt64.toNat_add]; exact Nat.mod_le _ _
  have spn := congrArg UInt64.toNat sp
  unfold openPrepare at h
  past h
  take_step payer v1 k0 at h
  obtain ⟨ep, same⟩ := LpSteps.acc_ok.mp k0
  obtain rfl := same.symm
  rw [inp.same us.ran 0 (by change 0 < n; omega)] at ep
  subst ep
  take_step _x v2 k1 at h
  have e0 : (new + New.payer).toNat = new.toNat := by rw [show New.payer = 0 from rfl, UInt64.add_zero]
  have es : (new + New.system).toNat = new.toNat + 8 := plus (n := 8) (by simp; omega)
  have w := stored64 k1 (by omega)
  have use := us.wrote w (by omega)
  take_step y7 _v k at h
  obtain ⟨ey, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [inp.same use.ran 7 (by change 7 < n; omega)] at ey
  subst ey
  clear k
  take_step _x v3 k2 at h
  have w' := stored64 k2 (by omega)
  have use := use.wrote w' (by have := congrArg UInt64.toNat w.sp; omega)
  have start : Held room K new (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) data s v3 := by
    have hh := (setting_ok k2).trans ((setting_ok k1).trans hs)
    exact ⟨fun x l1 _ => use.mem x l1, by
        rw [w'.r64 (by omega) (by omega), store64_ok.mp k1]; exact SvmState.readU64_writeU64_same _ _ _,
      by rw [store64_ok.mp k2]; exact SvmState.readU64_writeU64_same _ _ _, hh,
      by rw [w'.sp, w.sp, sp]; exact Nat.le_refl _, housed.uses use hh p.top,
      names_of_bytes housed.accounts fun y m x l _ => use.mem x (by have := (housed.accounts y m).1; omega),
      fun x l1 _ => use.mem x (by omega)⟩
  have sp2 : v2.stackSp.toNat = v.stackSp.toNat := congrArg UInt64.toNat w.sp
  have sp3 : v3.stackSp.toNat = v2.stackSp.toNat := congrArg UInt64.toNat w'.sp
  have still : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → v3.mem a = s.mem a := fun a l => use.mem a (by omega)
  clear w w' use us k1 k2
  take_step _x v4 k at h
  have still := fun a l => (put_far k (by decide) (by omega) a l).trans (still a l)
  have start := start.put p k (by decide); have sp4 := store_sp k
  clear k
  take_step _x v5 k at h
  have still := fun a l => (put_far k (by decide) (by omega) a l).trans (still a l)
  have start := start.put p k (by decide); have sp5 := store_sp k
  clear k
  past h
  take_step _x v6 k at h
  have still := fun a l => (put_far k (by decide) (by omega) a l).trans (still a l)
  have start := start.put p k (by decide); have sp6 := store_sp k
  clear k
  past h
  take_step _x v7 k at h
  have still := fun a l => (put_far k (by decide) (by omega) a l).trans (still a l)
  have start := start.put p k (by decide); have sp7 := store_sp k
  clear k
  past h
  take_step _b w1 c at h
  have c1 := check_indexed_uses c (by omega) (by omega)
  have still := fun a l => (c1.mem a (by omega)).trans (still a l)
  have start := start.uses p c1 (setting_ok c)
  have r1 := c1.room; have l1 := c1.low
  take_step _x w2 k at h
  have still := fun a l => (put_far8 k (by decide) (by omega) a l).trans (still a l)
  have start := start.put8 p k (by decide); have z1 := congrArg UInt64.toNat (stored8 k).sp
  clear k c c1
  take_step _x w3 k at h
  have still := fun a l => (put_far k (by decide) (by omega) a l).trans (still a l)
  have start := start.put p k (by decide); have z2 := store_sp k
  clear k
  past h
  take_step _b w4 c at h
  have c1 := check_indexed_uses c (by omega) (by omega)
  have still := fun a l => (c1.mem a (by omega)).trans (still a l)
  have start := start.uses p c1 (setting_ok c)
  have r2 := c1.room; have l2 := c1.low
  take_step _x w5 k at h
  have still := fun a l => (put_far8 k (by decide) (by omega) a l).trans (still a l)
  have start := start.put8 p k (by decide); have z3 := congrArg UInt64.toNat (stored8 k).sp
  clear k c c1
  past h
  take_step _b w6 c at h
  have c1 := check_escrow_uses c (by omega) (by omega)
  have still := fun a l => (c1.mem a (by omega)).trans (still a l)
  have start := start.uses p c1 (setting_ok c)
  have r3 := c1.room; have l3 := c1.low
  take_step _x w7 k at h
  have still := fun a l => (put_far8 k (by decide) (by omega) a l).trans (still a l)
  have start := start.put8 p k (by decide); have z4 := congrArg UInt64.toNat (stored8 k).sp
  clear k c c1
  past h
  take_step _b w8 c at h
  have c1 := check_escrow_uses c (by omega) (by omega)
  have still := fun a l => (c1.mem a (by omega)).trans (still a l)
  have start := start.uses p c1 (setting_ok c)
  have r4 := c1.room; have l4 := c1.low
  take_step _x w9 k at h
  have still := fun a l => (put_far8 k (by decide) (by omega) a l).trans (still a l)
  have start := start.put8 p k (by decide); have z5 := congrArg UInt64.toNat (stored8 k).sp
  clear k c c1
  past h
  past h
  past h
  past h
  past h
  past h
  rw [reads h]
  exact ⟨start, by omega, still⟩

/-! ### The four creations -/

theorem created {room : UInt64 → Nat} {arr data program new : UInt64} {n : Nat} {u : Unit} {s v t : SvmState}
    (inp : Input s arr n) (big : 8 ≤ n) (p : Placed room (Slots s arr n) new data s) (space : 4000 ≤ v.stackSp.toNat)
    (H : Held room (Slots s arr n) new (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) data s v)
    (still : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → v.mem a = s.mem a)
    (apart : CallRules.KeyApart s arr 1 [0, 2, 3, 4])
    (zero : readPubkey s (s.readU64 (arr + 8 * 7) + 8) = Pubkey.zero) (h : openCreate arr data program new v = .ok u t) :
    Held room (Slots s arr n) new (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) data s t ∧ v.stackSp.toNat ≤ t.stackSp.toNat + 3256 ∧
      (Sizes s (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) (s.readU64 (arr + 8 * 1)) →
        t.readU64 (s.readU64 (arr + 8 * 1) + 80) = curveSize) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have b := p.block; have top := p.top
  have mem (i : UInt64) (l : i.toNat < n) : Slots s arr n (s.readU64 (arr + 8 * i)) := ⟨i, l, rfl⟩
  have m0 := mem 0 (by change 0 < n; omega); have m1 := mem 1 (by change 1 < n; omega)
  have m2 := mem 2 (by change 2 < n; omega); have m3 := mem 3 (by change 3 < n; omega)
  have m4 := mem 4 (by change 4 < n; omega); have m5 := mem 5 (by change 5 < n; omega)
  have m7 := mem 7 (by change 7 < n; omega)
  have k0 := apart 0 (by simp); have k2 := apart 2 (by simp); have k3 := apart 3 (by simp); have k4 := apart 4 (by simp)
  have acc (y : UInt64) (m : Slots s arr n y) : Account y := H.accounts y m
  have two {y z : UInt64} (my : Slots s arr n y) (mz : Slots s arr n z) : ∀ x, x ∈ [y, z] → Slots s arr n x := by
    intro x m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact my
    · exact mz
  have one {y : UInt64} (my : Slots s arr n y) : ∀ x, x ∈ [y] → Slots s arr n x := by
    intro x m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    subst m; exact my
  have slot {y : SvmState} (h : Held room (Slots s arr n) new (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) data s y) (i : UInt64)
      (l : i.toNat < n) :=
    h.slot inp i l
  have a1 := acc _ m1
  have b1 := a1.1; have b2 := a1.2
  have e80 : (s.readU64 (arr + 8 * 1) + 80).toNat = (s.readU64 (arr + 8 * 1)).toNat + 80 := plus (n := 80) (by change _ + 80 < _; omega)
  have pair {y : UInt64} (ne : readPubkey s (s.readU64 (arr + 8 * 1) + 8) ≠ readPubkey s (y + 8)) :
      ∀ x, x ∈ [s.readU64 (arr + 8 * 0), y] → readPubkey s (s.readU64 (arr + 8 * 1) + 8) ≠ readPubkey s (x + 8) := by
    intro x m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact k0
    · exact ne
  have single {y : UInt64} (ne : readPubkey s (s.readU64 (arr + 8 * 1) + 8) ≠ readPubkey s (y + 8)) :
      ∀ x, x ∈ [y] → readPubkey s (s.readU64 (arr + 8 * 1) + 8) ≠ readPubkey s (x + 8) := by
    intro x m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    subst m; exact ne
  unfold openCreate at h
  take_step curve _v k at h
  obtain ⟨ec, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot H 1 (by change 1 < n; omega)] at ec
  past h
  take_step quote _v k at h
  obtain ⟨eq, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot H 5 (by change 5 < n; omega)] at eq
  take_step _x v1 k at h
  have still := fun a l => (put_far k (by decide) (by omega) a l).trans (still a l)
  have z1 := store_sp k; have H := H.put p k (by decide)
  take_step _x v2 k at h
  have still := fun a l => (put_far k (by decide) (by omega) a l).trans (still a l)
  have z2 := store_sp k; have H := H.put p k (by decide)
  past h
  past h
  take_step _x v3 c at h
  have l := H.low
  have Z : Sizes s (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) (s.readU64 (arr + 8 * 1)) →
      v3.readU64 (s.readU64 (arr + 8 * 1) + 80) = curveSize := fun z =>
    z zero _ _ _ _ _ ⟨by omega, by omega, ⟨l, by omega⟩, H.setting, still, H.payer, H.system⟩ (ec ▸ c)
  have f := create_indexed (by omega) (by omega) ⟨l, by omega⟩ (by rw [H.payer]; exact acc _ m0) (ec ▸ acc _ m1) c
  rw [H.payer] at f
  have H := H.frame p (f.mono (two m0 (ec ▸ m1)))
  have r3 := f.room
  clear f c l
  take_step _x v4 k at h
  have Z := fun z => (read64_same (by omega) fun a l _ => put_far k (by decide) (by omega) a (by omega)).trans (Z z)
  have z4 := store_sp k; have H := H.put p k (by decide)
  take_step _x v5 k at h
  have Z := fun z => (read64_same (by omega) fun a l _ => put_far k (by decide) (by omega) a (by omega)).trans (Z z)
  have z5 := store_sp k; have H := H.put p k (by decide)
  take_step shares _v k at h
  obtain ⟨es, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot H 2 (by change 2 < n; omega)] at es
  past h
  take_step _x v6 c at h
  have l := H.low
  have f := create_indexed (by omega) (by omega) ⟨l, by omega⟩ (by rw [H.payer]; exact acc _ m0) (es ▸ acc _ m2) c
  rw [H.payer] at f
  have Z := fun z => (H.length (.all f) (two m0 (es ▸ m2)) m1 (pair (es ▸ k2))).trans (Z z)
  have H := H.frame p (f.mono (two m0 (es ▸ m2)))
  have r6 := f.room
  clear f c l
  take_step _x v7 c at h
  have l := H.low
  have f := init_mint (by omega) (by omega) (es ▸ acc _ m2) c
  have Z := fun z => (H.length (.all f) (one (es ▸ m2)) m1 (single (es ▸ k2))).trans (Z z)
  have H := H.frame p (f.mono (one (es ▸ m2)))
  have r7 := f.room
  clear f c l
  take_step escrow _v k at h
  obtain ⟨ee, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot H 3 (by change 3 < n; omega)] at ee
  past h
  take_step _x v8 c at h
  have l := H.low
  have f := create_escrow (by omega) (by omega) ⟨l, by omega⟩ (by rw [H.payer]; exact acc _ m0) (ee ▸ acc _ m3) c
  rw [H.payer] at f
  have Z := fun z => (H.length (.all f) (two m0 (ee ▸ m3)) m1 (pair (ee ▸ k3))).trans (Z z)
  have H := H.frame p (f.mono (two m0 (ee ▸ m3)))
  have r8 := f.room
  clear f c l
  take_step _x v9 c at h
  have l := H.low
  have g := EntryProofs.init_account_guard (by omega) (by omega) (ee ▸ acc _ m3) (eq ▸ acc _ m5) c
  have Z := fun z => (H.length g (two (ee ▸ m3) (eq ▸ m5)) m1 (single (ee ▸ k3))).trans (Z z)
  have f := g.frame
  have H := H.frame p (f.mono (two (ee ▸ m3) (eq ▸ m5)))
  have r9 := f.room
  clear f c l
  take_step fees _v k at h
  obtain ⟨ef, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot H 4 (by change 4 < n; omega)] at ef
  past h
  take_step _x v10 c at h
  have l := H.low
  have f := create_escrow (by omega) (by omega) ⟨l, by omega⟩ (by rw [H.payer]; exact acc _ m0) (ef ▸ acc _ m4) c
  rw [H.payer] at f
  have Z := fun z => (H.length (.all f) (two m0 (ef ▸ m4)) m1 (pair (ef ▸ k4))).trans (Z z)
  have H := H.frame p (f.mono (two m0 (ef ▸ m4)))
  have r10 := f.room
  clear f c l
  have l := H.low
  have g := EntryProofs.init_account_guard (by omega) (by omega) (ef ▸ acc _ m4) (eq ▸ acc _ m5) h
  have Z := fun z => (H.length g (two (ef ▸ m4) (eq ▸ m5)) m1 (single (ef ▸ k4))).trans (Z z)
  have f := g.frame
  have H := H.frame p (f.mono (two (ef ▸ m4) (eq ▸ m5)))
  have r11 := f.room
  exact ⟨H, by omega, Z⟩

/-! ### Writing the record -/

theorem key_cleared {p : UInt64} {u : Unit} {s t : SvmState} (h : clearKey p s = .ok u t) (w : p.toNat + 32 < 2 ^ 64) :
    Wrote p.toNat 32 s t := by
  steps [clearKey] at h
  obtain rfl := h
  have first := in64 (p := p) (o := 0) (v := 0) (n := 32) (s := s) (by decide) w
  rw [UInt64.add_zero] at first
  exact ((first.also (in64 (o := 8) (by decide) w)).also (in64 (o := 16) (by decide) w)).also (in64 (o := 24) (by decide) w)

/-- From `s` to `t`, by writes to new stack and into the 576 bytes of the record at `c`, without a call. -/
structure Filling (c : UInt64) (k : Nat) (s t : SvmState) : Prop where
  far : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < c.toNat ∨ c.toNat + 576 ≤ x.toNat) → t.mem x = s.mem x
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  setting : settingOf t = settingOf s

theorem Filling.wrote {c : UInt64} {k a n : Nat} {s t u : SvmState} (f : Filling c k s t) (w : Wrote a n t u)
    (l : c.toNat ≤ a ∧ a + n ≤ c.toNat + 576) (e : settingOf u = settingOf t) : Filling c k s u :=
  ⟨fun x l1 l2 => (w.mem x (by omega)).trans (f.far x l1 l2), by rw [w.sp]; exact f.low, by rw [w.sp]; exact f.room, e.trans f.setting⟩

/-- The two terms in the record at `c`. -/
def Terms (c target fee : UInt64) (s : SvmState) : Prop := s.readU64 (c + Crv.target) = target ∧ s.readU64 (c + Crv.feeBps) = fee

/-- Writes that miss both words. -/
theorem Terms.kept {c target fee : UInt64} {a n : Nat} {s t : SvmState} (h : Terms c target fee s) (w : Wrote a n s t)
    (z : c.toNat + 576 < 2 ^ 64) (l1 : c.toNat + 184 ≤ a ∨ a + n ≤ c.toNat + 176) (l2 : c.toNat + 216 ≤ a ∨ a + n ≤ c.toNat + 208) :
    Terms c target fee t := by
  have e1 : (c + Crv.target).toNat = c.toNat + 176 := plus (n := 176) (by simp; omega)
  have e2 : (c + Crv.feeBps).toNat = c.toNat + 208 := plus (n := 208) (by simp; omega)
  exact ⟨(w.r64 (by omega) (by omega)).trans h.1, (w.r64 (by omega) (by omega)).trans h.2⟩

/-- `startCurve` reads the target and writes neither of the two. -/
theorem started {c target fee : UInt64} {u : Unit} {k : Nat} {s v t : SvmState} (h : startCurve c v = .ok u t) (z : c.toNat + 576 < 2 ^ 64)
    (f : Filling c k s v) (g : Terms c target fee v) : Filling c k s t ∧ Terms c target fee t := by
  have at_ (o : UInt64) (l : o.toNat ≤ 576) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have a8 : (c + Crv.phase).toNat = c.toNat + 8 := at_ _ (by decide)
  have a10 : (c + Crv.reopened).toNat = c.toNat + 10 := at_ _ (by decide)
  have a184 : (c + Crv.virtualQuote).toNat = c.toNat + 184 := at_ _ (by decide)
  have a192 : (c + Crv.virtualShares).toNat = c.toNat + 192 := at_ _ (by decide)
  have a200 : (c + Crv.reserve).toNat = c.toNat + 200 := at_ _ (by decide)
  have a232 : (c + Crv.frozenAt).toNat = c.toNat + 232 := at_ _ (by decide)
  have a376 : (c + Crv.release).toNat = c.toNat + 376 := at_ _ (by decide)
  have a496 : (c + Crv.headVersion).toNat = c.toNat + 496 := at_ _ (by decide)
  unfold startCurve at h
  past h
  take_step _x v1 e at h
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  take_step _x v2 e at h
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  take_step _x v3 e at h
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  take_step _x v4 e at h
  have w := stored8 e; have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  take_step _x v5 e at h
  have w := stored8 e; have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  take_step _x v6 e at h
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  take_step _x v7 e at h
  have w := key_cleared e (by omega); have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  have w := stored64 h (by omega)
  exact ⟨f.wrote w (by omega) (setting_ok h), g.kept w z (by omega) (by omega)⟩

/-- The second half of `writeCurve`: the words of the data go into the record as they stand. -/
theorem termed {c data g : UInt64} {u : Unit} {s v t : SvmState} (h : (do
      storeU64 c Crv.target (← loadU64 data 59)
      storeU64 c Crv.feeBps (← loadU64 data 67)
      storeU64 c Crv.termsVersion (← loadU64 g Cfg.paramsVersion)
      storeU64 c Crv.openedAt (← currentTime)
      startCurve c : SolanaM Unit) v = .ok u t) (f : Filling c 0 s v) (z : c.toNat + 576 < 2 ^ 64) (room : 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (high : ACC_MEM_LO.toNat ≤ c.toNat)
    (nd : s.stackSp.toNat ≤ data.toNat ∧ data.toNat < 2 ^ 63) (out : data.toNat + 80 ≤ c.toNat ∨ c.toNat + 576 ≤ data.toNat) :
    Filling c 40 s t ∧ Terms c (s.readU64 (data + 59)) (s.readU64 (data + 67)) t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at_ (o : UInt64) (l : o.toNat ≤ 576) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have a176 : (c + Crv.target).toNat = c.toNat + 176 := at_ _ (by decide)
  have a208 : (c + Crv.feeBps).toNat = c.toNat + 208 := at_ _ (by decide)
  have a216 : (c + Crv.termsVersion).toNat = c.toNat + 216 := at_ _ (by decide)
  have a224 : (c + Crv.openedAt).toNat = c.toNat + 224 := at_ _ (by decide)
  have d59 : (data + 59).toNat = data.toNat + 59 := plus (by simp; omega)
  have d67 : (data + 67).toNat = data.toNat + 67 := plus (by simp; omega)
  -- the target
  take_step target _v k at h
  obtain ⟨et, same⟩ := load64_ok.mp k
  obtain rfl := same.symm
  rw [read64_same (s := s) (by omega) fun x l1 l2 => f.far x (by omega) (by omega)] at et
  clear k
  take_step _x v9 e at h
  have g1 : v9.readU64 (c + Crv.target) = target := by rw [store64_ok.mp e]; exact SvmState.readU64_writeU64_same _ _ _
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); clear w e
  -- the fee
  take_step fee _v k at h
  obtain ⟨eg, same⟩ := load64_ok.mp k
  obtain rfl := same.symm
  rw [read64_same (s := s) (by omega) fun x l1 l2 => f.far x (by omega) (by omega)] at eg
  clear k
  take_step _x v10 e at h
  have w := stored64 e (by omega)
  have g : Terms c target fee v10 :=
    ⟨(w.r64 (by omega) (by omega)).trans g1, by rw [store64_ok.mp e]; exact SvmState.readU64_writeU64_same _ _ _⟩
  have f := f.wrote w (by omega) (setting_ok e)
  clear w e g1
  subst et eg
  past h
  take_step _x v11 e at h
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  take_step now v12 e at h
  have r := f.room; have l := f.low
  have us := (time_ok e (by omega) (by omega)).2
  have r' := us.room; have l' := us.low
  have f : Filling c 40 s v12 := ⟨fun x l1 l2 => (us.mem x (by omega)).trans (f.far x l1 l2), by omega, by omega, (setting_ok e).trans f.setting⟩
  have g : Terms c _ _ v12 := ⟨(us.r64 (by omega) (by omega)).trans g.1, (us.r64 (by omega) (by omega)).trans g.2⟩
  clear us e
  take_step _x v13 e at h
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); have g := g.kept w z (by omega) (by omega)
  clear w e
  exact started h z f g

/-- **What `writeCurve` stores:** the two words that the data hold, if the data lie outside the record. -/
theorem written {arr data g : UInt64} {bump : UInt8} {u : Unit} {s t : SvmState} (h : writeCurve arr data g bump s = .ok u t)
    (ax : Account (s.readU64 (arr + 8 * 1))) (room : 40 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (nd : s.stackSp.toNat ≤ data.toNat ∧ data.toNat < 2 ^ 63)
    (out : data.toNat + 80 ≤ (s.readU64 (arr + 8 * 1)).toNat + 88 ∨ (s.readU64 (arr + 8 * 1)).toNat + 88 + 576 ≤ data.toNat) :
    Filling (s.readU64 (arr + 8 * 1) + 88) 40 s t ∧
      Terms (s.readU64 (arr + 8 * 1) + 88) (s.readU64 (data + 59)) (s.readU64 (data + 67)) t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold writeCurve at h
  take_step x _v k at h
  obtain ⟨ex, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [← ex] at ax out ⊢
  clear ex k
  have a1 := ax.1; have a2 := ax.2
  have ec : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  rw [show AccountView.dataPtr x = x + 88 from rfl] at h
  generalize x + 88 = c at h ec ⊢
  have z : c.toNat + 576 < 2 ^ 64 := by omega
  have at_ (o : UInt64) (l : o.toNat ≤ 576) : (c + o).toNat = c.toNat + o.toNat := plus (by omega)
  have a0 : (c + (0 : UInt64)).toNat = c.toNat + 0 := at_ _ (by decide)
  have a9 : (c + Crv.bump).toNat = c.toNat + 9 := at_ _ (by decide)
  have a12 : (c + Crv.epoch).toNat = c.toNat + 12 := at_ _ (by decide)
  have a16 : (c + Crv.mint).toNat = c.toNat + 16 := at_ _ (by decide)
  have a48 : (c + Crv.shareMint).toNat = c.toNat + 48 := at_ _ (by decide)
  have a80 : (c + Crv.escrow).toNat = c.toNat + 80 := at_ _ (by decide)
  have a112 : (c + Crv.feeEscrow).toNat = c.toNat + 112 := at_ _ (by decide)
  have a144 : (c + Crv.payer).toNat = c.toNat + 144 := at_ _ (by decide)
  have copied {o a : UInt64} {y : Unit} {v w : SvmState} (e : pubkeyCopy (c + o) a v = .ok y w) (l : o.toNat ≤ 500) :
      Wrote (c + o).toNat 32 v w := by
    have eo := at_ o (by omega)
    rw [← UInt64.add_zero (c + o)] at e
    exact copy_wrote e (n := 32) (by decide) (by omega)
  have f : Filling c 0 s s := ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩
  take_step _x v1 e at h
  have w := stored64 e (by omega); have f := f.wrote w (by omega) (setting_ok e); clear w e
  take_step _x v2 e at h
  have w := stored8 e; have f := f.wrote w (by omega) (setting_ok e); clear w e
  past h
  take_step _x v3 e at h
  have w : Wrote (c + Crv.epoch).toNat 2 v2 v3 := by rw [GraduationMoney.store16_ok.mp e]; exact wrote16 _ (by change (c + Crv.epoch).toNat + 2 < _; omega)
  have f := f.wrote w (by omega) (setting_ok e); clear w e
  take_step _x v4 e at h
  have w := copied e (by decide); have f := f.wrote w (by omega) (setting_ok e); clear w e
  past h
  take_step _x v5 e at h
  have w := copied e (by decide); have f := f.wrote w (by omega) (setting_ok e); clear w e
  past h
  take_step _x v6 e at h
  have w := copied e (by decide); have f := f.wrote w (by omega) (setting_ok e); clear w e
  past h
  take_step _x v7 e at h
  have w := copied e (by decide); have f := f.wrote w (by omega) (setting_ok e); clear w e
  past h
  take_step _x v8 e at h
  have w := copied e (by decide); have f := f.wrote w (by omega) (setting_ok e); clear w e
  exact termed h f z room top (by omega) nd (by omega)

/-! ### After the record is written -/

/-- `ReserveCurve` of the Register is given six accounts and may write the payer and the slot, not the curve that signs. -/
theorem reserved {K W : UInt64 → Prop} {arr data : UInt64} {u : Unit} {s t : SvmState} (room : 712 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (list : s.stackSp.toNat ≤ arr.toNat ∧ arr.toNat + 104 ≤ ACC_MEM_LO.toNat)
    (acc : ∀ y, K y → Account y) (all : ∀ i : UInt64, i.toNat < 13 → K (s.readU64 (arr + 8 * i)))
    (sub : ∀ y, W y → K y) (w0 : W (s.readU64 (arr + 8 * 0))) (w9 : W (s.readU64 (arr + 8 * 9)))
    (h : reserveSlot arr data s = .ok u t) : Guard K W 712 s t := by
  unfold reserveSlot at h
  take_step buf s0 al at h
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (712 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (712 : UInt64).toNat = 712 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 712 < 2 ^ 64 := by omega
  have slot (i : UInt64) (l : i.toNat < 13) : s0.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    exact us.r64 (by omega) (by omega)
  take_step curve _v k at h
  obtain ⟨e1, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot 1 (by decide)] at e1
  take_step payer _v k at h
  obtain ⟨e0, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot 0 (by decide)] at e0
  take_step config _v k at h
  obtain ⟨e8, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot 8 (by decide)] at e8
  take_step mint _v k at h
  obtain ⟨e9, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot 9 (by decide)] at e9
  take_step system _v k at h
  obtain ⟨e7, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot 7 (by decide)] at e7
  take_step last v0 k at h
  obtain ⟨e12, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  rw [slot 12 (by decide)] at e12
  clear k slot
  have k1 := e1 ▸ all 1 (by decide); have k0 := e0 ▸ all 0 (by decide); have k8 := e8 ▸ all 8 (by decide)
  have k9 := e9 ▸ all 9 (by decide); have k7 := e7 ▸ all 7 (by decide); have k12 := e12 ▸ all 12 (by decide)
  rw [← e0] at w0
  rw [← e9] at w9
  clear e0 e1 e7 e8 e9 e12 all
  have f0 : Filled s0 s0 buf 136 472 [] := .start
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := curve) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v4 m2 at h hh
  nx _x v5 i2 at h hh
  have f2 := f1.add m2 i2 (a' := payer) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v6 m3 at h hh
  nx _x v7 i3 at h hh
  have f3 := f2.add m3 i3 (a' := config) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v8 m4 at h hh
  nx _x v9 i4 at h hh
  have f4 := f3.add m4 i4 (a' := mint) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v10 m5 at h hh
  nx _x v11 i5 at h hh
  have f5 := f4.add m5 i5 (a' := system) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v12 m6 at h hh
  nx _x v13 i6 at h hh
  have f6 := f5.add m6 i6 (a' := last) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear f0 f1 f2 f3 f4 f5 m1 m2 m3 m4 m5 m6 i1 i2 i3 i4 i5 i6
  have r : Rest buf 472 712 v13 v13 := .refl
  have q472 : (buf + 472).toNat = buf.toNat + 472 := plus (by simp; omega)
  have q473 : (buf + 473).toNat = buf.toNat + 473 := plus (by simp; omega)
  have q505 : (buf + 505).toNat = buf.toNat + 505 := plus (by simp; omega)
  have q507 : (buf + 507).toNat = buf.toNat + 507 := plus (by simp; omega)
  have q508 : (buf + 508).toNat = buf.toNat + 508 := plus (by simp; omega)
  have q520 : (buf + 520).toNat = buf.toNat + 520 := plus (by simp; omega)
  nx _x x1 d at h hh
  have r := r.wrote (stored8 d) (by omega)
  nx _x x2 d at h hh
  rw [← UInt64.add_zero (buf + 473)] at d
  have r := r.wrote (copy_wrote d (n := 32) (by decide) (by omega)) (by omega)
  past h
  nx _x x3 d at h hh
  have r := r.wrote (GraduationMoney.store16_ok.mp d ▸ wrote16 _ (p := buf + 505) (by omega)) (by omega)
  past h
  nx _x x4 d at h hh
  have r := r.wrote (stored8 d) (by omega)
  past h
  nx _x x5 d at h hh
  have r := r.wrote (stored64 d (by omega)) (by omega)
  past h
  nx _x x6 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  nx seeds x7 sg at h hh
  have r := r.wrote (signer_wrote sg (by omega)) (by omega)
  have head := (head_ok hd (by omega)).1.keep (signer_wrote sg (by omega)).touched (by omega) (fun x h => by omega)
  refine send_guard (b := buf) (i := 136) (cnt := 6) (n := 472) us e top f6 r hh rfl (by simp) h head sub fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨k1, fun z => absurd rfl z⟩, acc _ k1⟩
  · exact ⟨⟨k0, fun _ => w0⟩, acc _ k0⟩
  · exact ⟨⟨k8, fun z => absurd rfl z⟩, acc _ k8⟩
  · exact ⟨⟨k9, fun _ => w9⟩, acc _ k9⟩
  · exact ⟨⟨k7, fun z => absurd rfl z⟩, acc _ k7⟩
  · exact ⟨⟨k12, fun z => absurd rfl z⟩, acc _ k12⟩

/-- The mark on an overtaken curve is one byte of its record, none of the two words of any record. -/
theorem marked {x y program target fee : UInt64} {u : Unit} {s t : SvmState} (h : markOvertaken y program s = .ok u t) (ax : Account x)
    (ay : Account y) (aside : Aside y x) (g : Terms (x + 88) target fee s) : Terms (x + 88) target fee t := by
  unfold markOvertaken at h
  past h
  split at h
  · past h
    have a1 := ax.1; have a2 := ax.2; have b1 := ay.1; have b2 := ay.2
    have ex : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
    have ey : (y + 88 + 11).toNat = y.toNat + 99 := by rw [UInt64.add_assoc]; exact plus (n := 99) (by simp; omega)
    have w : Wrote (y + 88 + 11).toNat 1 s t := stored8 h
    rcases aside with rfl | c | c
    · exact g.kept w (by omega) (by omega) (by omega)
    · exact g.kept w (by omega) (by omega) (by omega)
    · exact g.kept w (by omega) (by omega) (by omega)
  · rw [reads h]; exact g

/-- Nor is it the length of any account. -/
theorem marked_length {x y program : UInt64} {u : Unit} {s t : SvmState} (h : markOvertaken y program s = .ok u t) (ax : Account x)
    (ay : Account y) (aside : Aside y x) : t.readU64 (x + 80) = s.readU64 (x + 80) := by
  unfold markOvertaken at h
  past h
  split at h
  · past h
    have a1 := ax.1; have a2 := ax.2; have b1 := ay.1; have b2 := ay.2
    have ex : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
    have ey : (y + 88 + 11).toNat = y.toNat + 99 := by rw [UInt64.add_assoc]; exact plus (n := 99) (by simp; omega)
    have w : Wrote (y + 88 + 11).toNat 1 s t := stored8 h
    rcases aside with rfl | c | c
    · exact w.r64 (by omega) (by omega)
    · exact w.r64 (by omega) (by omega)
    · exact w.r64 (by omega) (by omega)
  · rw [reads h]

/-- What `openAccounts` has checked of the curve account and of the System program. -/
theorem accounts_checked {arr data : UInt64} {u : Unit} {s t : SvmState} (h : openAccounts arr data s = .ok u t) :
    readPubkey s (s.readU64 (arr + 8 * 7) + 8) = Pubkey.zero ∧ s.readU8 (s.readU64 (arr + 8 * 1) + 2) ≠ 0 := by
  unfold openAccounts at h
  past h
  past h
  take_step y7 _v k at h
  obtain ⟨e7, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  take_step _x v c at h
  obtain rfl := (reads c).symm
  iterate 7 past h
  take_step y1 _v k at h
  obtain ⟨e1, same⟩ := LpSteps.acc_ok.mp k
  obtain rfl := same.symm
  take_step _x v w at h
  subst e7 e1
  steps [Curve.requireSystem, systemKey, LpSteps.is_ok] at c
  steps [Curve.requireWritable] at w
  obtain ⟨_, _, words, rfl, -⟩ := c
  obtain ⟨_, _, flag, rfl, -⟩ := w
  refine ⟨?_, ?_⟩
  · obtain ⟨z0, z1, z2, z3⟩ := (CurveHandlers.key_words words).2 rfl
    simp only [UInt64.add_zero] at z0
    change s.readU64 (s.readU64 (arr + 8 * 7) + 8) = 0 at z0
    change s.readU64 (s.readU64 (arr + 8 * 7) + 8 + 8) = 0 at z1
    change s.readU64 (s.readU64 (arr + 8 * 7) + 8 + 16) = 0 at z2
    change s.readU64 (s.readU64 (arr + 8 * 7) + 8 + 24) = 0 at z3
    unfold readPubkey
    rw [z0, z1, z2, z3]
    rfl
  · have := (writable_ok.mp flag).1
    simpa using this.symm

/-! ### The whole opening -/

/-- **An opening that succeeds stored exactly the target and the fee in its data.** At the end the record of the curve, account 1,
    holds the words that stood at bytes 59 and 67 of the data at the start. The premises are those of the loader's state
    (`opened_with_signed` derives them): the accounts lie beside each other with their recorded lengths, the data beside all of
    them, and the curve's key is neither the payer's nor that of the coin's slot, which the Register may write. -/
theorem open_stores {arr data program : UInt64} {n : Nat} {room : UInt64 → Nat} {u : Unit} {s t : SvmState}
    (h : openCurve arr data program s = .ok u t) (inp : Input s arr n) (big : 13 ≤ n) (space : 20000 ≤ s.stackSp.toNat)
    (nd : Near s data) (spaced : Spaced room s arr n) (lens : Lengths room s arr n) (ad : Account (data + 8))
    (beside : ∀ i : UInt64, i.toNat < n → s.readU64 (arr + 8 * i) ≠ data + 8 ∧ Beside room (s.readU64 (arr + 8 * i)) (data + 8))
    (keys : CallRules.KeyApart s arr 1 [0, 2, 3, 4, 9]) :
    Terms (s.readU64 (arr + 8 * 1) + 88) (s.readU64 (data + 59)) (s.readU64 (data + 67)) t ∧ s.readU8 (s.readU64 (arr + 8 * 1) + 2) ≠ 0 ∧
      (Sizes s (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 7)) (s.readU64 (arr + 8 * 1)) →
        t.readU64 (s.readU64 (arr + 8 * 1) + 80) = curveSize) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have l0 := inp.low; have h0 := inp.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n1 := nd.1; have n2 := nd.2
  have small (i : UInt64) (l : i.toNat < 13) : i.toNat < n := by omega
  have housed := housed_slots inp spaced lens
  have mem (i : UInt64) (l : i.toNat < 13) : Slots s arr n (s.readU64 (arr + 8 * i)) := ⟨i, small i l, rfl⟩
  have e8 : (data + 8).toNat = data.toNat + 8 := plus (by simp; omega)
  have d59 : (data + 59).toNat = data.toNat + 59 := plus (by simp; omega)
  have d67 : (data + 67).toNat = data.toNat + 67 := plus (by simp; omega)
  unfold openCurve at h
  take_step _x _v k at h
  obtain rfl := (reads k).symm
  obtain ⟨zero, writable⟩ := accounts_checked k
  clear k
  past h
  past h
  past h
  take_step g s1 q at h
  have u1 := CurvePlace.opening_uses q (by omega)
  have hh := setting_ok q
  take_step new s2 al at h
  have n64 : New.block.toNat = 64 := rfl
  have r1 := u1.room; have b1 := u1.low
  obtain ⟨e2, sp2, u2⟩ := alloc_ok (n := New.block) al (by decide) (by omega)
  rw [n64] at e2 u2
  have hh := (setting_ok al).trans hh
  have us := u1.trans u2
  have placed : Placed room (Slots s arr n) new data s :=
    ⟨by omega, top, n2, ad, by rintro _ ⟨i, li, rfl⟩; exact beside i li⟩
  have r2 := us.room; have b2 := us.low
  take_step _x s3 pr at h
  obtain ⟨H, r3, still⟩ := prepared placed inp (by omega) housed us sp2 (by omega) hh pr
  take_step _x s4 cr at h
  obtain ⟨H, r4, Z⟩ := created inp (by omega) placed (by omega) H still (fun j m => keys j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; rcases m with h | h | h | h <;> simp [h])) zero cr
  clear pr cr al q u1 u2 us
  past h
  take_step _x s5 wr at h
  have l4 := H.low
  have b0 := placed.block
  have one := H.slot inp 1 (small 1 (by decide))
  have a1 := inp.acc 1 (small 1 (by decide))
  have out : data.toNat + 80 ≤ (s.readU64 (arr + 8 * 1)).toNat + 88 ∨ (s.readU64 (arr + 8 * 1)).toNat + 88 + 576 ≤ data.toNat := by
    obtain ⟨ne, aside, -⟩ := beside 1 (small 1 (by decide))
    rcases aside with e | c | c
    · exact absurd e ne
    · omega
    · omega
  obtain ⟨f, g5⟩ := written wr (one ▸ a1) (by omega) (by omega) ⟨by omega, n2⟩ (one ▸ out)
  rw [one, read64_same (s := s) (t := s4) (p := data + 59) (by omega) fun x l1 l2 => H.signed x (by omega) (by omega),
    read64_same (s := s) (t := s4) (p := data + 67) (by omega) fun x l1 l2 => H.signed x (by omega) (by omega)] at g5
  rw [one] at f
  clear wr
  have x1 := a1.1; have x2 := a1.2
  have ec : (s.readU64 (arr + 8 * 1) + 88).toNat = (s.readU64 (arr + 8 * 1)).toNat + 88 :=
    plus (n := 88) (by change _ + 88 < _; omega)
  have far (a : UInt64) (l : s4.stackSp.toNat ≤ a.toNat)
      (c : a.toNat < (s.readU64 (arr + 8 * 1)).toNat + 88 ∨ (s.readU64 (arr + 8 * 1)).toNat + 10328 ≤ a.toNat) : s5.mem a = s4.mem a :=
    f.far a l (by omega)
  have r5 := f.room; have b5 := f.low
  have slot5 (i : UInt64) (l : i.toNat < 13) : s5.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    exact (read64_same (by omega) fun x l1 l2 => far x (by omega) (by omega)).trans (H.slot inp i (small i l))
  have housed5 : Housed room (Slots s arr n) s5 :=
    ⟨H.housed.accounts, H.housed.beside, fun y m => (H.housed.sized y m).moved f.setting (by
      have ay := H.housed.accounts y m
      have y1 := ay.1; have y2 := ay.2
      have e80 : (y + 80).toNat = y.toNat + 80 := plus (by simp; omega)
      refine read64_same (by omega) fun a l1 l2 => far a (by omega) ?_
      rcases (H.housed.beside _ y (mem 1 (by decide)) m).1 with e | c | c
      · rw [e]; omega
      · omega
      · omega)⟩
  have names5 : Names (Slots s arr n) s s5 := H.names.trans (names_of_bytes H.housed.accounts fun y m a l1 l2 => by
    have y1 := (H.housed.accounts y m).1
    refine far a (by omega) ?_
    rcases (H.housed.beside _ y (mem 1 (by decide)) m).1 with e | c | c
    · rw [e]; omega
    · omega
    · omega)
  take_step _x s6 rs at h
  have guard := reserved (K := Slots s arr n) (W := fun y => y = s.readU64 (arr + 8 * 0) ∨ y = s.readU64 (arr + 8 * 9)) (by omega) (by omega)
    ⟨by omega, by omega⟩ housed.accounts (fun i l => by rw [slot5 i l]; exact mem i l)
    (fun y m => m.elim (fun e => e ▸ mem 0 (by decide)) fun e => e ▸ mem 9 (by decide)) (.inl (slot5 0 (by decide))) (.inr (slot5 9 (by decide))) rs
  have same := guard.spares room _ a1 (fun y m => housed.beside y _ m (mem 1 (by decide))) housed5 (by
    rintro y (rfl | rfl)
    · rw [names5 _ (mem 1 (by decide)), names5 _ (mem 0 (by decide))]; exact keys 0 (by simp)
    · rw [names5 _ (mem 1 (by decide)), names5 _ (mem 9 (by decide))]; exact keys 9 (by simp))
  have g6 : Terms (s.readU64 (arr + 8 * 1) + 88) (s.readU64 (data + 59)) (s.readU64 (data + 67)) s6 :=
    ⟨(same.word a1 (by decide)).trans g5.1, (same.word a1 (by decide)).trans g5.2⟩
  take_step last _v k at h
  obtain ⟨el, eq⟩ := LpSteps.acc_ok.mp k
  obtain rfl := eq.symm
  have a12 : (arr + 8 * 12).toNat = arr.toNat + 96 := plus (n := 96) (by simp; omega)
  rw [guard.frame.word (by omega) (by omega), slot5 12 (by decide)] at el
  subst el
  have a12 := inp.acc 12 (small 12 (by decide))
  have aside := (housed.beside _ _ (mem 12 (by decide)) (mem 1 (by decide))).1
  have e80 : (s.readU64 (arr + 8 * 1) + 80).toNat = (s.readU64 (arr + 8 * 1)).toNat + 80 := plus (n := 80) (by change _ + 80 < _; omega)
  refine ⟨marked h a1 a12 aside g6, writable, fun z => ?_⟩
  rw [marked_length h a1 a12 aside, read64_same (s := s5) (by omega) fun x l1 l2 => same x ⟨by omega, by omega, by omega⟩,
    read64_same (s := s4) (by omega) fun x l1 l2 => far x (by omega) (by omega)]
  exact Z z

open PerpUpG0004.Loader in
/-- `Sizes` for the instruction `x`: of the curve account, position 1, from the state in which the entry point starts. -/
def SystemSizes (x : Instr) : Prop := Sizes x.state (x.slot 0) (x.slot 7) (x.slot 1)

open PerpUpG0004.Loader in
/-- **A curve opens with the target and the fee that the opener signed, or not at all**, from the loader's state to the accounts as
    they are written back. After every accepted `Open` (opcode 0) the account at position 1 holds 576 bytes of data, and in them as
    target the word at byte 59 of the instruction's data and as fee the word at byte 67. That the config holds other values at
    that time is no exception: the instruction is then refused.

    One thing is a premise: the System program gives the account the length that the program orders (`SystemSizes`). `commitIx` is
    the write-back at the end of the instruction; an account without lamports is removed at the end of the transaction. -/
theorem opened_with_signed {x : Instr} {t : SvmState} (b : x.Small) (sizes : SystemSizes x)
    (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 0) :
    let curve := ((commitIx x.chain x.metas x.signers t).acctOrEmpty (x.key 1)).data
    curve.size = curveSize.toNat ∧ byteArrayReadU64 curve Crv.target.toNat = byteArrayReadU64 x.data 59 ∧
      byteArrayReadU64 curve Crv.feeBps.toNat = byteArrayReadU64 x.data 67 := by
  cases Loader.Curve.accepted_ready b h with
  | @opening s arr o run p perm =>
    have room := p.room
    have n1 := p.data.1; have n2 := p.data.2
    have first (i : Nat) (l : i < 12) : x.First i := by
      rcases perm i (by omega) with f | ⟨j, lj, e, -⟩
      · exact f
      · have : Curve.aliasNoLastMarket.toNat = 12 * 256 + 7 := rfl
        omega
    have place (i : UInt64) (l : i.toNat < 12) : s.readU64 (arr + 8 * i) = x.slot i.toNat := by
      obtain ⟨j, -, e, fj, k⟩ := p.place i (by rw [o.accounts]; exact Nat.lt_succ_of_lt l)
      rw [e, first_same fj (first _ l) k]
    have shows (i : UInt64) (l : i.toNat < 13) := p.shows i (by rw [o.accounts]; exact l)
    have keys : CallRules.KeyApart s arr 1 [0, 2, 3, 4, 9] := by
      intro j m e
      have lj : j.toNat < 12 ∧ j.toNat ≠ 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [(shows 1 (by decide)).key, (shows j (by omega)).key] at e
      exact lj.2 (first_same (first _ lj.1) (first 1 (by decide)) e.symm)
    have small := (Loader.data_place b)
    have e8 : (x.dataAt + 8).toNat = x.dataAt.toNat + 8 := plus (by simp; omega)
    obtain ⟨ad, beside⟩ := p.outside (x.dataAt + 8) (by omega) (by omega)
    obtain ⟨r, writable, long⟩ := open_stores run p.input (by decide) (by omega) p.data p.spaced p.lengths ad
      (fun i l => ⟨(beside i l).2.symm, (beside i l).1⟩) keys
    have target : s.readU64 (x.dataAt + 59) = byteArrayReadU64 x.data 59 := p.keeps.data_word b (by rw [o.bytes]; decide)
    have fee : s.readU64 (x.dataAt + 67) = byteArrayReadU64 x.data 67 := p.keeps.data_word b (by rw [o.bytes]; decide)
    rw [target, fee] at r
    have setting : settingOf s = settingOf x.state := by rw [p.keeps.rest]; rfl
    have above (a : UInt64) (l : ACC_MEM_LO.toNat ≤ a.toNat) : s.mem a = x.state.mem a := p.keeps.above a l
    have a7 := p.input.acc 7 (by decide)
    have long := long fun zero new packed bump u v c run => by
      rw [place 0 (by decide), place 7 (by decide)] at c
      rw [place 1 (by decide)] at run ⊢
      rw [place 7 (by decide)] at zero a7
      refine sizes ?_ new packed bump u v ⟨c.stack, c.top, c.above, c.setting.trans setting,
        fun a l => (c.accounts a l).trans (above a l), c.payer, c.system⟩ run
      have q1 := a7.1; have q2 := a7.2
      have e : (x.slot (UInt64.toNat 7) + 8).toNat = (x.slot (UInt64.toNat 7)).toNat + 8 := plus (n := 8) (by change _ + 8 < _; omega)
      change (x.slot 7 + 8).toNat = (x.slot 7).toNat + 8 at e
      change ACC_MEM_LO.toNat ≤ (x.slot 7).toNat at q1
      change (x.slot 7).toNat < 2 ^ 62 at q2
      exact (key_same (by omega) fun y l1 l2 => (above y (by omega)).symm).trans zero
    have sh := shows 1 (by decide)
    have stored : (commitIx x.chain x.metas x.signers t).accts (x.key 1) = some (readChainAcctFromSlot t (x.key 1) (x.slot 1)
        (x.chain.acctOrEmpty (x.key 1)).executable) := by
      refine commitIx_slot t _ (sh.writable.mp writable) _ fun j hj key nodup => ?_
      have hs : j < x.specs.length := by rw [specs_length]; exact hj
      have q : j = 1 := first_same ((first_iff hj hs).mp nodup) (first 1 (by decide)) ((key_eq hj).trans key)
      subst q; rfl
    have a1 := p.input.acc 1 (by decide)
    rw [place 1 (by decide)] at r long a1
    have q1 := a1.1; have q2 := a1.2
    have e88 : (x.slot (UInt64.toNat 1) + 88).toNat = (x.slot (UInt64.toNat 1)).toNat + 88 := plus (n := 88) (by change _ + 88 < _; omega)
    have data : ((commitIx x.chain x.metas x.signers t).acctOrEmpty (x.key 1)).data =
        readByteArray t (x.slot 1 + 88) curveSize.toNat := by
      unfold Chain.acctOrEmpty
      rw [stored]
      exact congrArg (fun n => readByteArray t (x.slot 1 + 88) (UInt64.toNat n)) long
    have within (n : Nat) (l : n < 1000) : (x.slot 1 + 88).toNat + n + 8 ≤ 2 ^ 64 := by
      change (x.slot 1 + 88).toNat = (x.slot 1).toNat + 88 at e88
      change (x.slot 1).toNat < 2 ^ 62 at q2
      omega
    dsimp only
    rw [data]
    exact ⟨readByteArray_size _ _ _,
      (byteArrayReadU64_readByteArray t _ _ _ (by decide) (within 176 (by decide))).trans r.1,
      (byteArrayReadU64_readByteArray t _ _ _ (by decide) (within 208 (by decide))).trans r.2⟩
  | buying o | selling o | reopening o | sweeping o | resetting o | handing o | finalizing o => exact (o.other op (by decide)).elim

end PerpUpG0004.CurveTerms
