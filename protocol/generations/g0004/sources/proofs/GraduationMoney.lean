/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Which accounts the calls of `Graduate` are given, and what that leaves untouched: the stack of the Wrapper, the curve
  record, the curve's escrows and the share mint. With it the premise `Untouched` of `GraduationProofs.conserved` is
  proved, not assumed.

  Called programs are not modelled. What their calls leave alone follows from the runtime (`CallFrame.call_outside`), if
  the accounts lie beside each other (`Spaced`) and the state records their lengths (`Lengths`).
-/
import PerpUpG0004.GraduationProofs
import PerpUpG0004.CallFrame
import PerpUpG0003.Payment

set_option autoImplicit false

namespace PerpUpG0004.GraduationMoney

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
  PerpUpG0004.GraduationProofs PerpUpG0004.CallFrame

set_option maxRecDepth 4000

instance (a i : UInt64) : Silent (Wrapper.acc a i) := by silent [Wrapper.acc]
instance (a i : UInt64) : Silent (Wrapper.keyAt a i) := by silent [Wrapper.keyAt]
instance (a i : UInt64) : Silent (Wrapper.dataAt a i) := by silent [Wrapper.dataAt]
instance (p v : UInt64) : Silent (rawStoreU64 p v) := inferInstance
instance (d s : UInt64) : Silent (pubkeyCopy d s) := by silent [pubkeyCopy]
instance (a b c : UInt64) : Silent (Wrapper.part a b c 0) := by silent [Wrapper.part]
instance (a b c d : UInt64) : Silent (Wrapper.part a b c d) := by silent [Wrapper.part]
instance (s : UInt64) (t : UInt32) (b : UInt8) (k : UInt64) : Silent (seedStart s t b k) := by silent [seedStart]
instance (s n : UInt64) : Silent (signerFor s n) := by silent [signerFor]
instance (s c : UInt64) : Silent (poolSeeds s c) := by silent [poolSeeds]
instance (s c : UInt64) : Silent (poolSigner s c) := by silent [poolSigner]
instance (s c : UInt64) : Silent (matcherSeeds s c) := by silent [matcherSeeds]
instance (s c : UInt64) (t : UInt32) (b : UInt64) : Silent (ownedSigner s c t b) := by silent [ownedSigner]
instance (s c : UInt64) (t : UInt32) (b : UInt64) : Silent (numberedSeeds s c t b) := by silent [numberedSeeds]
instance (p o : UInt64) (v : UInt16) : Silent (storeU16 p o v) := {
    blind := fun _ _ => rfl
    record := fun _ _ _ h => by cases h; rfl }
instance (a p : UInt64) : Silent (poolKeys a p) := by silent [poolKeys]
instance (c a v k : UInt64) : Silent (writePool c a v k) := by silent [writePool, poolKeys]

theorem part_wrote {p o i q len : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : Wrapper.part (p + o) i q len s = .ok u t)
    (l : o.toNat + 16 * i.toNat + 16 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e2 : (16 * i).toNat = 16 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e3 : (p + o + 16 * i).toNat = p.toNat + o.toNat + 16 * i.toNat := by rw [plus (by omega), e1, e2]
  have e : p + o + (16 * i + 8) = p + o + 16 * i + 8 := (UInt64.add_assoc _ _ _).symm
  simp only [Wrapper.part, bind_ok, store64_ok, e] at h
  generalize p + o + 16 * i = q at h e3
  have e8 : (q + 8).toNat = q.toNat + 8 := plus (by simp; omega)
  obtain ⟨_, _, rfl, rfl⟩ := h
  exact ((wrote64 s (by omega)).join (wrote64 _ (by omega)) (by omega) (by omega)).wide (by omega) (by omega)

/-- The seeds of a signer: `[tag, pool, …]` in a block of 144 bytes. -/
theorem seed_start_wrote {p key : UInt64} {tag : UInt32} {bump : UInt8} {u : Unit} {s t : SvmState} (h : seedStart p tag bump key s = .ok u t)
    (w : p.toNat + 144 < 2 ^ 64) : Wrote p.toNat 144 s t := by
  unfold seedStart at h
  obtain ⟨_, a, h1, k1⟩ := bind_ok.mp h
  obtain ⟨_, b, h2, k2⟩ := bind_ok.mp k1
  obtain ⟨_, c, h3, h4⟩ := bind_ok.mp k2
  have s1 := store32_ok.mp h1
  have s2 := store8_ok.mp h2
  rw [UInt64.add_zero] at s1
  subst s1 s2
  have first := in32 (p := p) (o := 0) (v := tag) (n := 144) (s := s) (by decide) w
  rw [UInt64.add_zero] at first
  exact (first.also (in8 (o := 4) (by decide) w)).also ((part_wrote h3 (by decide) w).also (part_wrote h4 (by decide) w))

theorem signer_for_wrote {p k v : UInt64} {s t : SvmState} (h : signerFor p k s = .ok v t) (hk : k.toNat ≤ 4)
    (w : p.toNat + 144 < 2 ^ 64) : Wrote p.toNat 144 s t ∧ v = p + 128 := by
  unfold signerFor at h
  obtain ⟨_, a, h1, k1⟩ := bind_ok.mp h
  obtain ⟨_, b, h2, k2⟩ := bind_ok.mp k1
  obtain ⟨_, c, h3, h4⟩ := bind_ok.mp k2
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h4
  have s2 := store64_ok.mp h2
  have s3 := store64_ok.mp h3
  subst s2 s3
  exact ⟨(part_wrote h1 (by simp; omega) w).also ((in64 (o := 128) (by decide) w).also (in64 (o := 136) (by decide) w)), rfl⟩

theorem pool_signer_wrote {p ctx v : UInt64} {s t : SvmState} (h : poolSigner p ctx s = .ok v t) (w : p.toNat + 144 < 2 ^ 64) :
    Wrote p.toNat 144 s t := by
  unfold poolSigner poolSeeds keyAt Wrapper.acc at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok.mp h
  obtain rfl := load64_same h1
  obtain ⟨_, _, h2, k2⟩ := bind_ok.mp k1
  obtain rfl := load64_same h2
  obtain ⟨_, _, h3, k3⟩ := bind_ok.mp k2
  obtain rfl := load8_same h3
  obtain ⟨_, _, a4, l4⟩ := bind_ok.mp k3
  obtain rfl := load64_same a4
  obtain ⟨_, _, a5, l5⟩ := bind_ok.mp l4
  obtain rfl := load64_same a5
  obtain ⟨_, _, h4, k4⟩ := bind_ok.mp l5
  obtain ⟨_, _, h5, h6⟩ := bind_ok.mp k4
  exact (seed_start_wrote h4 w).also ((part_wrote h5 (by decide) w).also (signer_for_wrote h6 (by decide) w).1)

theorem owned_signer_wrote {p ctx v bump : UInt64} {tag : UInt32} {s t : SvmState} (h : ownedSigner p ctx tag bump s = .ok v t)
    (w : p.toNat + 144 < 2 ^ 64) : Wrote p.toNat 144 s t := by
  unfold ownedSigner keyAt Wrapper.acc at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨_, a, h1, k1⟩ := bind_ok.mp h
  obtain rfl := load64_same h1
  obtain ⟨_, b, h2, k2⟩ := bind_ok.mp k1
  obtain rfl := load8_same h2
  obtain ⟨_, c, h3, k3⟩ := bind_ok.mp k2
  obtain rfl := load64_same h3
  obtain ⟨_, d, h4, k4⟩ := bind_ok.mp k3
  obtain rfl := load64_same h4
  obtain ⟨_, e, h5, h6⟩ := bind_ok.mp k4
  exact (seed_start_wrote h5 w).also (signer_for_wrote h6 (by decide) w).1

theorem numbered_seeds_wrote {p ctx bump : UInt64} {tag : UInt32} {u : Unit} {s t : SvmState} (h : numberedSeeds p ctx tag bump s = .ok u t)
    (w : p.toNat + 144 < 2 ^ 64) : Wrote p.toNat 144 s t := by
  unfold numberedSeeds keyAt Wrapper.acc at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨_, a, h1, k1⟩ := bind_ok.mp h
  obtain rfl := load64_same h1
  obtain ⟨_, b, h2, k2⟩ := bind_ok.mp k1
  obtain rfl := load8_same h2
  obtain ⟨_, c, h3, k3⟩ := bind_ok.mp k2
  obtain rfl := load64_same h3
  obtain ⟨_, d, h4, k4⟩ := bind_ok.mp k3
  obtain rfl := load64_same h4
  obtain ⟨_, e, h5, h6⟩ := bind_ok.mp k4
  exact (seed_start_wrote h5 w).also (part_wrote h6 (by decide) w)

theorem matcher_seeds_wrote {p ctx : UInt64} {u : Unit} {s t : SvmState} (h : matcherSeeds p ctx s = .ok u t) (w : p.toNat + 184 < 2 ^ 64) :
    Wrote p.toNat 184 s t := by
  unfold matcherSeeds keyAt Wrapper.acc at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨_, a, h0, k1⟩ := bind_ok.mp h
  have s0 := store32_ok.mp h0
  subst s0
  obtain ⟨_, a, h1, k2⟩ := bind_ok.mp k1
  obtain rfl := load64_same h1
  obtain ⟨_, b, h2, k3⟩ := bind_ok.mp k2
  obtain rfl := load8_same h2
  obtain ⟨_, c, h3, k4⟩ := bind_ok.mp k3
  obtain rfl := load64_same h3
  obtain ⟨_, d, h4, k5⟩ := bind_ok.mp k4
  obtain rfl := load64_same h4
  obtain ⟨_, e, h5, h6⟩ := bind_ok.mp k5
  exact (in32 (o := 176) (by decide) w).also
    (((seed_start_wrote h5 (by omega)).wide (Nat.le_refl _) (by omega)).also (part_wrote h6 (by decide) w))

/-! ### The accounts of the instruction and the blocks of the program -/

/-- The accounts at the positions `l` of the list at `arr`, as the state `s` names them. -/
def At (s : SvmState) (arr : UInt64) (l : List UInt64) (y : UInt64) : Prop := ∃ i ∈ l, y = s.readU64 (arr + 8 * i)

/-- The thirty accounts of `Graduate`, each named once. -/
structure Accounts (s : SvmState) (arr : UInt64) : Prop where
  input : Input s arr 30
  distinct : ∀ i j : UInt64, i.toNat < 30 → j.toNat < 30 → s.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * j) → i = j

/-- The words of the program's block `ctx` name the list `arr`; block and list are part of the stack in use. -/
structure Blocks (s : SvmState) (ctx arr : UInt64) : Prop where
  top : s.stackSp.toNat < ACC_MEM_LO.toNat
  low : s.stackSp.toNat ≤ ctx.toNat
  high : ctx.toNat + 64 ≤ ACC_MEM_LO.toNat
  list : s.readU64 (ctx + Ctx.list) = arr

theorem slot {s : SvmState} {arr : UInt64} (h : Input s arr 30) (i : UInt64) (l : i.toNat < 30) :
    s.stackSp.toNat ≤ (arr + 8 * i).toNat ∧ (arr + 8 * i).toNat + 8 ≤ ACC_MEM_LO.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a := h.low; have b := h.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  omega

theorem Accounts.same {K : UInt64 → Prop} {k : Nat} {s t : SvmState} {arr : UInt64} (h : Accounts s arr) (f : Frame K k s t)
    (i : UInt64) (l : i.toNat < 30) : t.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) :=
  f.word (slot h.input i l).1 (slot h.input i l).2

theorem Accounts.keep {K : UInt64 → Prop} {k : Nat} {s t : SvmState} {arr : UInt64} (h : Accounts s arr) (f : Frame K k s t) :
    Accounts t arr where
  input :=
    { low := Nat.le_trans f.low h.input.low
      high := h.input.high
      acc := fun i l => by rw [h.same f i l]; exact h.input.acc i l
      apart := fun i j l m => by rw [h.same f i l, h.same f j m]; exact h.input.apart i j l m }
  distinct := fun i j l m e => h.distinct i j l m (by rwa [h.same f i l, h.same f j m] at e)

theorem Blocks.keep {K : UInt64 → Prop} {k : Nat} {s t : SvmState} {ctx arr : UInt64} (h : Blocks s ctx arr) (f : Frame K k s t) :
    Blocks t ctx arr where
  top := Nat.lt_of_le_of_lt f.low h.top
  low := Nat.le_trans f.low h.low
  high := h.high
  list := by
    have e : ctx + Ctx.list = ctx := UInt64.add_zero ctx
    have a := h.high
    have l := h.list
    rw [e] at l ⊢
    rw [f.word h.low (by omega)]
    exact l

/-- An account that none of the positions `l` names is none of those accounts, and lies beside each. -/
theorem Accounts.outside {room : UInt64 → Nat} {s : SvmState} {arr : UInt64} (h : Accounts s arr) (space : Spaced room s arr 30) (l : List UInt64) (i : UInt64) (li : i.toNat < 30)
    (no : i ∉ l) (small : ∀ j ∈ l, j.toNat < 30) :
    ∀ y, At s arr l y → y ≠ s.readU64 (arr + 8 * i) ∧ Beside room y (s.readU64 (arr + 8 * i)) := by
  rintro y ⟨j, m, rfl⟩
  have lj := small j m
  refine ⟨fun e => no ?_, space j i lj li⟩
  rw [← h.distinct j i lj li e]
  exact m

theorem at_mem {s : SvmState} {arr i : UInt64} {l : List UInt64} (m : i ∈ l) : At s arr l (s.readU64 (arr + 8 * i)) := ⟨i, m, rfl⟩

theorem At.mono {s : SvmState} {arr y : UInt64} {l k : List UInt64} (h : At s arr l y) (sub : ∀ i ∈ l, i ∈ k) : At s arr k y := by
  obtain ⟨i, m, e⟩ := h
  exact ⟨i, sub i m, e⟩

/-- The positions of `l` are among those of `k`. -/
theorem among {l k : List UInt64} (h : l.all (fun i => k.contains i) = true) : ∀ i ∈ l, i ∈ k := fun i m =>
  List.contains_iff_mem.mp (List.all_eq_true.mp h i m)

/-- One framed stretch after another; the second is given accounts at positions that the first names already. -/
theorem frame_next {arr : UInt64} {K l : List UInt64} {j k : Nat} {s t u : SvmState} (acc : Accounts s arr)
    (a : Frame (At s arr K) j s t) (b : Frame (At t arr l) k t u) (sub : ∀ i ∈ l, i ∈ K) (small : ∀ i ∈ K, i.toNat < 30) :
    Frame (At s arr K) (j + k) s u :=
  a.trans (b.mono fun _ ⟨i, m, e⟩ => ⟨i, sub i m, e.trans (acc.same a i (small i (sub i m)))⟩)

/-- The same with the accounts that the stretches may write. -/
theorem guard_next {arr : UInt64} {K W l w : List UInt64} {j k : Nat} {s t u : SvmState} (acc : Accounts s arr)
    (a : Guard (At s arr K) (At s arr W) j s t) (b : Guard (At t arr l) (At t arr w) k t u) (sub : ∀ i ∈ l, i ∈ K)
    (sub' : ∀ i ∈ w, i ∈ W) (small : ∀ i ∈ K, i.toNat < 30) (all : ∀ i ∈ W, i ∈ K) :
    Guard (At s arr K) (At s arr W) (j + k) s u :=
  a.trans (b.mono (fun _ ⟨i, m, e⟩ => ⟨i, sub i m, e.trans (acc.same a.frame i (small i (sub i m)))⟩)
    (fun _ ⟨i, m, e⟩ => ⟨i, sub' i m, e.trans (acc.same a.frame i (small i (all i (sub' i m))))⟩) a.sub)

/-- A word of the stack in use, or above it, is still there after a block was written. -/
theorem old_word {s s0 u : SvmState} {b i p : UInt64} {n size : Nat} {l : List Seat} (us : Uses size s s0) (f : Filled s0 u b i n l)
    (e : b.toNat + size = s.stackSp.toNat) (le : n ≤ size) (h : s.stackSp.toNat ≤ p.toNat) (k : p.toNat + 8 ≤ 2 ^ 64) :
    u.readU64 p = s.readU64 p := (f.word (by omega) k).trans (us.r64 h k)

theorem listed_word {s s0 u : SvmState} {arr b i j : UInt64} {n size : Nat} {l : List Seat} (inp : Input s arr 30) (us : Uses size s s0)
    (f : Filled s0 u b i n l) (e : b.toNat + size = s.stackSp.toNat) (le : n ≤ size) (lj : j.toNat < 30) :
    u.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) := by
  have := slot inp j lj
  have : ACC_MEM_LO.toNat = 0x400000000 := rfl
  exact old_word us f e le (slot inp j lj).1 (by omega)

theorem list_word {s s0 : SvmState} {ctx arr : UInt64} {size : Nat} (b : Blocks s ctx arr) (us : Uses size s s0) :
    s0.readU64 (ctx + Ctx.list) = arr := by
  have e : ctx + Ctx.list = ctx := UInt64.add_zero ctx
  have h := b.high; have l := b.list
  have : ACC_MEM_LO.toNat = 0x400000000 := rfl
  rw [e] at l ⊢
  rw [us.r64 b.low (by omega)]; exact l

theorem off {p o q : UInt64} : p + o + q = p + (o + q) := UInt64.add_assoc _ _ _

/-- Takes the next account of a block: its address word, its entry and its account info. -/
macro "seat " m:ident i:ident u:ident v:ident " at " h:ident hh:ident : tactic =>
  `(tactic| (nx _x $u:ident $m:ident at $h $hh
             obtain ⟨rfl, rfl⟩ := load64_ok.mp $m:ident
             nx _y $v:ident $m:ident at $h $hh
             nx _z _w $i:ident at $h $hh))

/-! ### The calls after the handover -/

theorem deposit_guard {ctx arr target source amount j k : UInt64} {op : UInt8} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr)
    (a : Accounts s arr) (room : 744 ≤ s.stackSp.toNat) (lj : j.toNat < 30) (lk : k.toNat < 30)
    (tg : target = s.readU64 (arr + 8 * j)) (so : source = s.readU64 (arr + 8 * k))
    (h : callDeposit ctx target source op amount s = .ok u t) :
    Guard (At s arr [j, k, 1, 3, 7, 10, 11]) (At s arr [j, k, 11]) 744 s t := by
  unfold callDeposit at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (744 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (744 : UInt64).toNat = 744 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 744 < 2 ^ 64 := by omega
  nx ar v0 g at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g
  rw [list_word b us] at h
  have f0 : Filled v0 v0 buf 152 544 [] := .start
  nx a1 v1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 10)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v4 m2 at h hh
  nx _x v5 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * j)) tg rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 v6 g3 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g3
  nx _x v7 m3 at h hh
  nx _x v8 i3 at h hh
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 1)) (listed_word a.input us f2 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v9 m4 at h hh
  nx _x v10 i4 at h hh
  have f4 := f3.add m4 i4 (a' := s.readU64 (arr + 8 * k)) so rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a5 v11 g5 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g5
  nx _x v12 m5 at h hh
  nx _x v13 i5 at h hh
  have f5 := f4.add m5 i5 (a' := s.readU64 (arr + 8 * 7)) (listed_word a.input us f4 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a6 v14 g6 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g6
  nx _x v15 m6 at h hh
  nx _x v16 i6 at h hh
  have f6 := f5.add m6 i6 (a' := s.readU64 (arr + 8 * 11)) (listed_word a.input us f5 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a7 v17 g7 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g7
  nx _x v18 m7 at h hh
  nx _x v19 i7 at h hh
  have f7 := f6.add m7 i7 (a' := s.readU64 (arr + 8 * 3)) (listed_word a.input us f6 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 544 744 v19 v19 := .refl
  nx _x v20 d1 at h hh
  have r := r.wrote (stored8 d1) (by have : (buf + 544).toNat = buf.toNat + 544 := plus (by simp; omega); omega)
  nx _x v21 d2 at h hh
  have q : (buf + 545).toNat = buf.toNat + 545 := plus (by simp; omega)
  have r := r.wrote (stored64 d2 (by omega)) (by omega)
  nx k4 v22 g4 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g4
  nx _x v23 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have head := (head_ok hd (by omega)).1
  nx seeds v24 sg at h hh
  have q' : (buf + 560).toNat = buf.toNat + 560 := plus (by simp; omega)
  have r := r.wrote (pool_signer_wrote sg (by omega)) (by omega)
  have head := head_behind head (pool_signer_wrote sg (by omega)) (by omega) (by omega)
  refine send_guard (b := buf) (i := 152) (cnt := 7) (n := 544) us e top f7 r hh rfl (by simp) h head
    (fun y m => m.mono (by simp)) fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 10 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc j lj⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 1 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc k lk⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 7 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 11 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 3 (by decide)⟩

theorem init_portfolio_guard {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 744 ≤ s.stackSp.toNat) (h : callInitPortfolio ctx arr s = .ok u t) :
    Guard (At s arr [10, 15, 1]) (At s arr [15]) 744 s t := by
  unfold callInitPortfolio at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (744 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (744 : UInt64).toNat = 744 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 744 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 88 256 [] := .start
  nx a1 v1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 10)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a2 v4 g2 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g2
  nx _x v5 m2 at h hh
  nx _x v6 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 15)) (listed_word a.input us f1 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 v7 g3 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g3
  nx _x v8 m3 at h hh
  nx _x v9 i3 at h hh
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 1)) (listed_word a.input us f2 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 256 744 v9 v9 := .refl
  nx _x v10 d1 at h hh
  have r := r.wrote (stored8 d1) (by have : (buf + 256).toNat = buf.toNat + 256 := plus (by simp; omega); omega)
  nx k4 v11 g4 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g4
  nx _x v12 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have head := (head_ok hd (by omega)).1
  nx pool v13 sg at h hh
  have q1 : (buf + 264).toNat = buf.toNat + 264 := plus (by simp; omega)
  have r := r.wrote (pool_signer_wrote sg (by omega)) (by omega)
  have head := head_behind head (pool_signer_wrote sg (by omega)) (by omega) (by omega)
  nx port v14 og at h hh
  have q2 : (buf + 448).toNat = buf.toNat + 448 := plus (by simp; omega)
  have r := r.wrote (owned_signer_wrote og (by omega)) (by omega)
  have head := head_behind head (owned_signer_wrote og (by omega)) (by omega) (by omega)
  have q3 : (buf + 640).toNat = buf.toNat + 640 := plus (by simp; omega)
  have o0 : (0 : UInt64).toNat = 0 := rfl
  have o8 : (8 : UInt64).toNat = 8 := rfl
  have o16 : (16 : UInt64).toNat = 16 := rfl
  have o24 : (24 : UInt64).toNat = 24 := rfl
  have i64 (x : SvmState) (o v : UInt64) (lo : o.toNat ≤ 24) : Wrote (buf.toNat + 640) 32 x (x.writeU64 (buf + 640 + o) v) := by
    rw [← q3]; exact in64 (by omega) (by omega)
  nx x0 v15 g5 at h hh
  obtain rfl := load64_same g5
  nx _x v16 d5 at h hh
  obtain rfl := store64_ok.mp d5
  have r := r.wrote (i64 _ 0 x0 (by omega)) (by omega)
  have head := head_behind head (i64 _ 0 x0 (by omega)) (by omega) (by omega)
  nx x1 v17 g6 at h hh
  obtain rfl := load64_same g6
  nx _x v18 d6 at h hh
  obtain rfl := store64_ok.mp d6
  have r := r.wrote (i64 _ 8 x1 (by omega)) (by omega)
  have head := head_behind head (i64 _ 8 x1 (by omega)) (by omega) (by omega)
  nx x2 v19 g7 at h hh
  obtain rfl := load64_same g7
  nx _x v20 d7 at h hh
  obtain rfl := store64_ok.mp d7
  have r := r.wrote (i64 _ 16 x2 (by omega)) (by omega)
  have head := head_behind head (i64 _ 16 x2 (by omega)) (by omega) (by omega)
  nx x3 v21 g8 at h hh
  obtain rfl := load64_same g8
  nx _x v22 d8 at h hh
  obtain rfl := store64_ok.mp d8
  have r := r.wrote (i64 _ 24 x3 (by omega)) (by omega)
  have head := head_behind head (i64 _ 24 x3 (by omega)) (by omega) (by omega)
  refine send_guard (b := buf) (i := 88) (cnt := 3) (n := 256) us e top f3 r hh rfl (by simp) h head (fun y m => m.mono (by simp))
    fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 10 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 15 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 1 (by decide)⟩

theorem bind_guard {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 448 ≤ s.stackSp.toNat) (h : callBindMatcher ctx arr s = .ok u t) :
    Guard (At s arr [15, 1, 16]) (At s arr [15]) 448 s t := by
  unfold callBindMatcher at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (448 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (448 : UInt64).toNat = 448 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 448 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 88 256 [] := .start
  nx a1 v1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 15)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a2 v4 g2 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g2
  nx _x v5 m2 at h hh
  nx _x v6 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 1)) (listed_word a.input us f1 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 v7 g3 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g3
  nx _x v8 m3 at h hh
  nx _x v9 i3 at h hh
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 16)) (listed_word a.input us f2 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 256 448 v9 v9 := .refl
  nx _x v10 d1 at h hh
  have r := r.wrote (stored8 d1) (by have : (buf + 256).toNat = buf.toNat + 256 := plus (by simp; omega); omega)
  nx k4 v11 g4 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g4
  nx _x v12 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have head := (head_ok hd (by omega)).1
  nx pool v13 sg at h hh
  have q1 : (buf + 264).toNat = buf.toNat + 264 := plus (by simp; omega)
  have r := r.wrote (pool_signer_wrote sg (by omega)) (by omega)
  have head := head_behind head (pool_signer_wrote sg (by omega)) (by omega) (by omega)
  refine send_guard (b := buf) (i := 88) (cnt := 3) (n := 256) us e top f3 r hh rfl (by simp) h head (fun y m => m.mono (by simp))
    fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 15 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 1 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 16 (by decide)⟩

theorem close_guard {ctx arr : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 448 ≤ s.stackSp.toNat) (h : closeReceiver ctx arr s = .ok u t) :
    Guard (At s arr [8, 0, 1]) (At s arr [8, 0]) 448 s t := by
  unfold closeReceiver at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (448 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (448 : UInt64).toNat = 448 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 448 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 88 256 [] := .start
  nx a1 v1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 8)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a2 v4 g2 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g2
  nx _x v5 m2 at h hh
  nx _x v6 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 0)) (listed_word a.input us f1 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 v7 g3 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g3
  nx _x v8 m3 at h hh
  nx _x v9 i3 at h hh
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 1)) (listed_word a.input us f2 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 256 448 v9 v9 := .refl
  nx _x v10 d1 at h hh
  have r := r.wrote (stored8 d1) (by have : (buf + 256).toNat = buf.toNat + 256 := plus (by simp; omega); omega)
  nx k4 v11 g4 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g4
  nx _x v12 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have head := (head_ok hd (by omega)).1
  nx pool v13 sg at h hh
  have q1 : (buf + 264).toNat = buf.toNat + 264 := plus (by simp; omega)
  have r := r.wrote (pool_signer_wrote sg (by omega)) (by omega)
  have head := head_behind head (pool_signer_wrote sg (by omega)) (by omega) (by omega)
  refine send_guard (b := buf) (i := 88) (cnt := 3) (n := 256) us e top f3 r hh rfl (by simp) h head (fun y m => m.mono (by simp))
    fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 8 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 0 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 1 (by decide)⟩

theorem init_matcher_guard {ctx arr values : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (room : 640 ≤ s.stackSp.toNat) (h : callInitMatcher ctx arr values s = .ok u t) :
    Guard (At s arr [16]) (At s arr [16]) 640 s t := by
  unfold callInitMatcher at h
  simp only [entry, keyAt, dataAt, Wrapper.acc, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (640 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (640 : UInt64).toNat = 640 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := b.top
  have w : buf.toNat + 640 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 72 128 [] := .start
  nx a1 v1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 16)) (listed_word a.input us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have q : (buf + 200).toNat = buf.toNat + 200 := plus (by simp; omega)
  have r : Rest buf 200 640 v3 v3 := .refl
  have i64 (x : SvmState) (o v : UInt64) (lo : o.toNat ≤ 88) : Wrote (buf.toNat + 200) 96 x (x.writeU64 (buf + 200 + o) v) := by
    rw [← q]; exact in64 (by omega) (by omega)
  have o0 : (0 : UInt64).toNat = 0 := rfl
  have o8 : (8 : UInt64).toNat = 8 := rfl
  have o40 : (40 : UInt64).toNat = 40 := rfl
  have o48 : (48 : UInt64).toNat = 48 := rfl
  have o56 : (56 : UInt64).toNat = 56 := rfl
  have o64 : (64 : UInt64).toNat = 64 := rfl
  have o72 : (72 : UInt64).toNat = 72 := rfl
  have o80 : (80 : UInt64).toNat = 80 := rfl
  have o88 : (88 : UInt64).toNat = 88 := rfl
  nx _x v4 d0 at h hh
  obtain rfl := store64_ok.mp d0
  have r := r.wrote (i64 _ 0 0 (by omega)) (by omega)
  nx k15 v5 g2 at h hh
  obtain rfl := load64_same g2
  nx _x v6 d1 at h hh
  have r := r.wrote (copy_wrote d1 (n := 96) (by omega) (by omega)) (by omega)
  nx _x v7 g3 at h hh
  obtain rfl := load64_same g3
  nx x40 v8 g4 at h hh
  obtain rfl := load64_same g4
  nx _x v9 d2 at h hh
  obtain rfl := store64_ok.mp d2
  have r := r.wrote (i64 _ 40 x40 (by omega)) (by omega)
  nx x48 v10 g5 at h hh
  obtain rfl := load64_same g5
  nx _x v11 d3 at h hh
  obtain rfl := store64_ok.mp d3
  have r := r.wrote (i64 _ 48 x48 (by omega)) (by omega)
  nx _x v12 d4 at h hh
  obtain rfl := store64_ok.mp d4
  have r := r.wrote (i64 _ 56 Matcher.Policy.HALF_SPREAD_BPS (by omega)) (by omega)
  nx _x v13 d5 at h hh
  obtain rfl := store64_ok.mp d5
  have r := r.wrote (i64 _ 64 Matcher.Policy.SKEW_BPS (by omega)) (by omega)
  nx _x v14 d6 at h hh
  obtain rfl := store64_ok.mp d6
  have r := r.wrote (i64 _ 72 Matcher.Policy.ABOVE_CAPACITY_SLOPE_BPS (by omega)) (by omega)
  nx x80 v15 g6 at h hh
  obtain rfl := load64_same g6
  nx _x v16 d7 at h hh
  obtain rfl := store64_ok.mp d7
  have r := r.wrote (i64 _ 80 x80 (by omega)) (by omega)
  nx x88 v17 g7 at h hh
  obtain rfl := load64_same g7
  nx _x v18 d8 at h hh
  obtain rfl := store64_ok.mp d8
  have r := r.wrote (i64 _ 88 x88 (by omega)) (by omega)
  nx k6 v19 g8 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g8
  nx _x v20 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have head := (head_ok hd (by omega)).1
  nx _x v21 ms at h hh
  have q1 : (buf + 320).toNat = buf.toNat + 320 := plus (by simp; omega)
  have r := r.wrote (matcher_seeds_wrote ms (by omega)) (by omega)
  have head := head_behind head (matcher_seeds_wrote ms (by omega)) (by omega) (by omega)
  nx seeds v22 sg at h hh
  have r := r.wrote (signer_for_wrote sg (by decide) (by omega)).1 (by omega)
  have head := head_behind head (signer_for_wrote sg (by decide) (by omega)).1 (by omega) (by omega)
  refine send_guard (b := buf) (i := 72) (cnt := 1) (n := 128) us e top f1 (r.lower (by omega)) hh rfl (by simp) h head
    (fun y m => m.mono (by simp)) fun p m => ?_
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  subst m
  exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 16 (by decide)⟩

/-! ### The pool record -/

theorem store16_ok {p o : UInt64} {v : UInt16} {u : Unit} {s t : SvmState} : storeU16 p o v s = .ok u t ↔ t = s.writeU16 (p + o) v := by
  simp [storeU16, rawStoreU16, eq_comm]

theorem in16 {p o : UInt64} {v : UInt16} {n : Nat} {s : SvmState} (l : o.toNat + 2 ≤ n) (w : p.toNat + n < 2 ^ 64) :
    Wrote p.toNat n s (s.writeU16 (p + o) v) := by
  have e : (o + 1).toNat = o.toNat + 1 := plus (by simp; omega)
  unfold SvmState.writeU16
  rw [show p + o + 1 = p + (o + 1) from UInt64.add_assoc _ _ _]
  exact (in8 (o := o) (by omega) w).also (in8 (o := o + 1) (by omega) w)

/-- A read of the record: the state stays. -/
macro "rd " h:ident : tactic =>
  `(tactic|
    (have next := bind_ok.mp $h
     clear $h
     obtain ⟨_, _, e, $h:ident⟩ := next
     first
       | (rw [load64_same e] at $h:ident)
       | (rw [load8_same e] at $h:ident)
       | (rw [(load16_ok.mp e).2] at $h:ident)
     clear e))

/-- A key written into the record behind its first word. -/
theorem copy_behind {p o src : UInt64} {u : Unit} {s t : SvmState} (h : pubkeyCopy (p + o) src s = .ok u t)
    (l : 8 ≤ o.toNat ∧ o.toNat + 32 ≤ 640) (w : p.toNat + 640 < 2 ^ 64) : Wrote (p.toNat + 8) 632 s t := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  rw [← UInt64.add_zero (p + o)] at h
  exact (copy_wrote h (n := 32) (by decide) (by omega)).wide (by omega) (by omega)

/-- A key copied into the record. -/
macro "cp " h:ident w:ident : tactic =>
  `(tactic|
    (have next := bind_ok.mp $h
     clear $h
     obtain ⟨_, _, e, $h:ident⟩ := next
     refine (copy_behind e (by decide) $w).also ?_
     clear e))

theorem pool_keys_wrote {arr p : UInt64} {u : Unit} {s t : SvmState} (h : poolKeys arr p s = .ok u t) (w : p.toNat + 640 < 2 ^ 64) :
    Wrote (p.toNat + 8) 632 s t := by
  unfold poolKeys keyAt Wrapper.acc at h
  simp only [bind_assoc, pure_bind] at h
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  cp h w
  rd h
  exact copy_behind h (by decide) w

/-- A word written into the record. -/
theorem put_word {p o v : UInt64} {u : Unit} {s t : SvmState} (h : storeU64 p o v s = .ok u t) (l : o.toNat + 8 ≤ 640)
    (w : p.toNat + 640 < 2 ^ 64) : Wrote p.toNat 640 s t := store64_ok.mp h ▸ in64 l w

theorem put_byte {p o : UInt64} {v : UInt8} {u : Unit} {s t : SvmState} (h : storeU8 p o v s = .ok u t) (l : o.toNat + 1 ≤ 640)
    (w : p.toNat + 640 < 2 ^ 64) : Wrote p.toNat 640 s t := store8_ok.mp h ▸ in8 l w

theorem put_half {p o : UInt64} {v : UInt16} {u : Unit} {s t : SvmState} (h : storeU16 p o v s = .ok u t) (l : o.toNat + 2 ≤ 640)
    (w : p.toNat + 640 < 2 ^ 64) : Wrote p.toNat 640 s t := store16_ok.mp h ▸ in16 l w

/-- A word written into the record behind its first one. -/
theorem put_word_behind {p o v : UInt64} {u : Unit} {s t : SvmState} (h : storeU64 p o v s = .ok u t)
    (l : 8 ≤ o.toNat ∧ o.toNat + 8 ≤ 640)
    (w : p.toNat + 640 < 2 ^ 64) : Wrote (p.toNat + 8) 632 s t := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact store64_ok.mp h ▸ (wrote64 s (by omega)).wide (by omega) (by omega)

theorem put_byte_behind {p o : UInt64} {v : UInt8} {u : Unit} {s t : SvmState} (h : storeU8 p o v s = .ok u t)
    (l : 8 ≤ o.toNat ∧ o.toNat + 1 ≤ 640)
    (w : p.toNat + 640 < 2 ^ 64) : Wrote (p.toNat + 8) 632 s t := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact store8_ok.mp h ▸ (wrote8 s).wide (by omega) (by omega)

theorem put_half_behind {p o : UInt64} {v : UInt16} {u : Unit} {s t : SvmState} (h : storeU16 p o v s = .ok u t)
    (l : 8 ≤ o.toNat ∧ o.toNat + 2 ≤ 640)
    (w : p.toNat + 640 < 2 ^ 64) : Wrote (p.toNat + 8) 632 s t := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have q := in16 (p := p + o) (o := 0) (v := v) (n := 2) (s := s) (by decide) (by omega)
  rw [UInt64.add_zero] at q
  exact store16_ok.mp h ▸ q.wide (by omega) (by omega)

macro "wr " f:ident h:ident w:ident : tactic =>
  `(tactic|
    (have next := bind_ok.mp $h
     clear $h
     obtain ⟨_, _, e, $h:ident⟩ := next
     refine ($f e (by decide) $w).also ?_
     clear e))

/-- `writePool` writes to the data of account 1 only, and its first word is the mark of a pool record. -/
theorem write_pool_wrote {ctx arr values clock : UInt64} {u : Unit} {s t : SvmState} (h : writePool ctx arr values clock s = .ok u t)
    (w : (s.readU64 (arr + 8 * 1) + 88).toNat + 640 < 2 ^ 64) : Wrote (s.readU64 (arr + 8 * 1) + 88).toNat 640 s t ∧
      t.readU64 (s.readU64 (arr + 8 * 1) + 88) = poolMagic := by
  unfold writePool dataAt Wrapper.acc at h
  simp only [bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨a1, s1, e1, h⟩ := next
  obtain ⟨rfl, q⟩ := load64_ok.mp e1
  subst s1
  simp only [AccountView.dataPtr] at h
  generalize s.readU64 (arr + 8 * 1) + 88 = p at h w ⊢
  rd h
  rd h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, e, h⟩ := next
  obtain rfl := store64_ok.mp e
  rw [UInt64.add_zero] at h
  suffices late : Wrote (p.toNat + 8) 632 (s.writeU64 p poolMagic) t from
    ⟨((wrote64 s (by omega)).wide (Nat.le_refl _) (by omega)).also (late.wide (by omega) (by omega)),
      (late.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same _ _ _)⟩
  rd h
  wr put_byte_behind h w
  rd h
  wr put_byte_behind h w
  rd h
  rd h
  wr put_byte_behind h w
  rd h
  wr put_half_behind h w
  cp h w
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, t', keys, h⟩ := next
  refine (pool_keys_wrote keys w).also ?_
  clear keys
  rd h
  rd h
  wr put_word_behind h w
  rd h
  wr put_word_behind h w
  rd h
  wr put_word_behind h w
  rd h
  wr put_word_behind h w
  rd h
  wr put_word_behind h w
  rd h
  wr put_word_behind h w
  rd h
  exact put_word_behind h (by decide) w

theorem write_pool_frame {ctx arr values clock : UInt64} {u : Unit} {s t : SvmState} (b : Blocks s ctx arr) (a : Accounts s arr)
    (h : writePool ctx arr values clock s = .ok u t) : Frame (At s arr [1]) 0 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have one := a.input.acc 1 (by decide)
  have a1 := one.1; have a2 := one.2
  have e : (s.readU64 (arr + 8 * 1) + 88).toNat = (s.readU64 (arr + 8 * 1)).toNat + 88 := plus (by have : (88 : UInt64).toNat = 88 := rfl; omega)
  have ⟨w, mark⟩ := write_pool_wrote h (by rw [e]; omega)
  have handled : settingOf t = settingOf s := setting_ok h
  have top := b.top
  refine ⟨fun x _ k => w.mem x (by omega), by rw [w.sp]; exact Nat.le_refl _, by rw [w.sp]; exact Nat.le_refl _, handled,
    fun sub h => h.moved handled fun x m => ?_, fun x _ apart _ y hy => w.mem y ?_, fun x _ aside _ y l h => w.mem y ?_,
    fun sub r m _ p => p.data (r.accounts _ m) (r.beside _ _ (sub _ (at_mem (s := s) (arr := arr) (i := 1) (l := [1]) (by simp))) m).1
      (fun y l => w.mem y (by rw [e]; omega)) (.inr (by rw [mark]; decide))⟩
  · have ax := h.accounts x m
    have x1 := ax.1; have x2 := ax.2
    have e80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
    refine w.r64 ?_ (by omega)
    rcases (h.beside _ x (sub _ (at_mem (s := s) (arr := arr) (i := 1) (l := [1]) (by simp))) m).1 with c | c | c
    · rw [← c]; rw [← c] at e80; omega
    · omega
    · omega
  · obtain ⟨ne, aside, -⟩ := apart _ (at_mem (s := s) (arr := arr) (i := 1) (l := [1]) (by simp))
    have y1 := hy.1; have y2 := hy.2.1
    rcases aside with c | c | c
    · exact absurd c ne
    · omega
    · omega
  · rcases (aside _ (at_mem (s := s) (arr := arr) (i := 1) (l := [1]) (by simp))).1 with c | c | c
    · rw [c] at e ⊢; omega
    · omega
    · omega

/-! ### From the handover to the end -/

/-- What the program has on its stack in the state `a` that the handover leaves: the list of the thirty accounts, the
    block that names the list and the curve record, and below it the block for the two snapshots. -/
structure Entered (a : SvmState) (ctx arr values c : UInt64) : Prop where
  accounts : Accounts a arr
  blocks : Blocks a ctx arr
  curve : a.readU64 (ctx + Ctx.curve) = c
  record : c = a.readU64 (arr + 8 * 24) + 88
  stack : a.stackSp.toNat ≤ values.toNat
  below : values.toNat + 56 ≤ ctx.toNat
  above : ctx.toNat + 64 ≤ arr.toNat
  room : 100000 ≤ a.stackSp.toNat

/-- The positions of the accounts that the calls after the handover are given, and of the pool record. -/
def moved : List UInt64 := [0, 1, 3, 7, 8, 10, 11, 12, 15, 16, 19]

/-- Those of them that a call may write, and the pool record. -/
def altered : List UInt64 := [0, 1, 8, 11, 12, 15, 16, 19]

theorem moved_small : ∀ i ∈ moved, i.toNat < 30 := by
  intro i m
  simp only [moved, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A list from the positions in `moved` is one of them. -/
theorem within (l : List UInt64) (h : l.all (fun i => moved.contains i) = true) : ∀ i ∈ l, i ∈ moved := fun i m =>
  List.contains_iff_mem.mp (List.all_eq_true.mp h i m)

/-- Accounts at positions below `n` are among the first `n`. -/
theorem at_slots {s : SvmState} {arr : UInt64} {n : Nat} {l : List UInt64} (small : ∀ i ∈ l, i.toNat < n) : ∀ y, At s arr l y →
    Slots s arr n y :=
  fun _ ⟨i, m, q⟩ => ⟨i, small i m, q⟩

/-- The positions of a list taken from `moved` are accounts of the instruction. -/
theorem few (l : List UInt64) (h : l.all (fun i => moved.contains i) = true) : ∀ i ∈ l, i.toNat < 30 := fun i m =>
  moved_small i (within l h i m)

theorem deposits_guard {ctx arr values : UInt64} {w z : SvmState} (b : Blocks w ctx arr) (a : Accounts w arr)
    (room : 100000 ≤ w.stackSp.toNat) (h : Deposits ctx arr values w z) :
    Guard (At w arr moved) (At w arr altered) 3320 w z := by
  obtain ⟨d1, d2, d3, d4, buffer, reserve, c1, c2, c3, c4, c5⟩ := h
  have f1 := (deposit_guard (j := 12) (k := 19) b a (by omega) (by decide) (by decide) rfl rfl c1).mono
    (L := At w arr moved) (V := At w arr altered)
    (fun y m => m.mono (within [12, 19, 1, 3, 7, 10, 11] (by decide))) (fun y m => m.mono (among (by decide))) fun y m => m.mono
      (among (by decide))
  have r1 := f1.frame.room
  have f2 := guard_next a f1 (init_portfolio_guard (b.keep f1.frame) (a.keep f1.frame) (by omega) c2)
    (within [10, 15, 1] (by decide)) (among (by decide)) moved_small (among (by decide))
  have r2 := f2.frame.room
  have f3 := guard_next a f2 (deposit_guard (j := 15) (k := 8) (b.keep f2.frame) (a.keep f2.frame) (by omega) (by decide)
    (by decide) rfl rfl c3)
    (within [15, 8, 1, 3, 7, 10, 11] (by decide)) (among (by decide)) moved_small (among (by decide))
  have r3 := f3.frame.room
  have f4 := guard_next a f3 (init_matcher_guard (b.keep f3.frame) (a.keep f3.frame) (by omega) c4) (within [16] (by decide))
    (among (by decide)) moved_small (among (by decide))
  have r4 := f4.frame.room
  have f5 := guard_next a f4 (bind_guard (b.keep f4.frame) (a.keep f4.frame) (by omega) c5) (within [15, 1, 16] (by decide))
    (among (by decide)) moved_small (among (by decide))
  exact f5.more (by omega)

/-- The word at `o` of the data of the account that the state `a` names at position `i`, read in the state `t`. -/
def later (a t : SvmState) (arr i o : UInt64) : UInt64 := t.readU64 (a.readU64 (arr + 8 * i) + 88 + o)

/-! ### The real run of `graduate` -/

/-- `graduate` as far as the return of the Curve's `handover`: its statements up to there, unchanged. -/
def toHandover (arr data program : UInt64) : SolanaM (UInt64 × UInt64 × UInt64 × UInt64) := do
  let ctx ← stackAlloc Ctx.block
  let values ← stackAlloc Val.block
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  storeU64 ctx Ctx.list arr
  storeU64 ctx Ctx.data data
  storeU64 ctx Ctx.program program
  checkFixed arr
  let c ← curveRecord arr
  storeU64 ctx Ctx.curve c
  checkRelease arr c program
  checkAddresses ctx
  checkReservation ctx arr clock
  readEvidence arr c clock values
  checkReservedCeiling arr values
  checkFundings arr data
  createAccounts ctx
  let c ← loadU64 ctx Ctx.curve
  callInitAdapter ctx arr
  callRecord arr
  callCrank arr
  callHandover ctx arr
  pure (ctx, values, clock, c)

/-- What `graduate` does after that. -/
def afterHandover (arr ctx values clock c : UInt64) : SolanaM Unit := do
  checkReceived arr c
  deriveCapacity c values
  storeU64 values Val.buffer (← loadU64 (← dataAt arr 12) Mkt.buffer)
  storeU64 values Val.vault (← balance (← Wrapper.acc arr 11))
  callDeposit ctx (← Wrapper.acc arr 12) (← Wrapper.acc arr 19) 24 (← loadU64 c Crv.bufferPaid)
  callInitPortfolio ctx arr
  callDeposit ctx (← Wrapper.acc arr 15) (← Wrapper.acc arr 8) 6 (← loadU64 c Crv.capitalPaid)
  callInitMatcher ctx arr values
  callBindMatcher ctx arr
  checkDeposited ctx arr values
  closeReceiver ctx arr
  writePool ctx arr values clock

theorem graduate_split (arr data program : UInt64) : graduate arr data program =
    toHandover arr data program >>= fun r => afterHandover arr r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  unfold graduate openMarket toHandover afterHandover
  simp only [bind_assoc, pure_bind]

/-- **A real run of `graduate`,** cut where the Curve's `handover` returns: from the entry state `s` the program reaches
    `a`, holding the block `ctx`, the snapshot block `values`, the clock block `clock` and the curve record `c`, and from
    `a` it ends in `t`. Both parts are runs of the program's own statements, so `a` is not a choice. -/
structure GraduationRun (arr data program ctx values clock c : UInt64) (s a t : SvmState) : Prop where
  before : toHandover arr data program s = .ok (ctx, values, clock, c) a
  after : afterHandover arr ctx values clock c a = .ok () t

theorem graduation_run {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : graduate arr data program s = .ok u t) :
    ∃ (ctx values clock c : UInt64) (a : SvmState), GraduationRun arr data program ctx values clock c s a t := by
  rw [graduate_split] at h
  obtain ⟨⟨ctx, values, clock, c⟩, a, before, after⟩ := bind_ok.mp h
  exact ⟨ctx, values, clock, c, a, before, after⟩

/-- The run determines where it is cut. -/
theorem GraduationRun.unique {arr data program ctx values clock c ctx' values' clock' c' : UInt64} {s a t a' t' : SvmState}
    (r : GraduationRun arr data program ctx values clock c s a t)
    (r' : GraduationRun arr data program ctx' values' clock' c' s a' t') :
    ctx = ctx' ∧ values = values' ∧ clock = clock' ∧ c = c' ∧ a = a' := by
  have q := r.before.symm.trans r'.before
  injection q with q1 q2
  injection q1 with e1 q1
  injection q1 with e2 q1
  injection q1 with e3 e4
  exact ⟨e1, e2, e3, e4, q2⟩

/-- The money of the market start from the state `a` that the handover leaves to the end, word by word: `graduate_money`
    in 64-bit arithmetic, without a condition on the sums. -/
theorem graduate_words {room : UInt64 → Nat} {arr ctx values clock c : UInt64} {a t : SvmState}
    (run : afterHandover arr ctx values clock c a = .ok () t) (e : Entered a ctx arr values c)
    (space : Spaced room a arr 30) (lens : Lengths room a arr 30) :
    held a arr 8 tokenAmount = a.readU64 (c + Crv.capitalPaid) ∧
      held a arr 19 tokenAmount = a.readU64 (c + Crv.bufferPaid) ∧
      later a t arr 19 tokenAmount = 0 ∧
      later a t arr 11 tokenAmount = held a arr 11 tokenAmount + (a.readU64 (c + Crv.capitalPaid) + a.readU64 (c + Crv.bufferPaid)) ∧
      later a t arr 12 Mkt.buffer = held a arr 12 Mkt.buffer + a.readU64 (c + Crv.bufferPaid) ∧
      later a t arr 15 Pfl.capital = a.readU64 (c + Crv.capitalPaid) ∧
      t.readU64 (c + Crv.capitalPaid) = a.readU64 (c + Crv.capitalPaid) ∧
      t.readU64 (c + Crv.bufferPaid) = a.readU64 (c + Crv.bufferPaid) ∧
      (∀ x : UInt64, Account x → (∀ i ∈ moved, a.readU64 (arr + 8 * i) ≠ x ∧ Beside room (a.readU64 (arr + 8 * i)) x) →
        Same x a t) ∧
      Spared (At a arr moved) (At a arr altered) a t ∧ later a t arr 1 0 = poolMagic ∧
      ∀ (U : Pubkey) (x : UInt64), Slots a arr 30 x → Harmless U (Slots a arr 30) a x → Plain U a x → Plain U t x := by
  have h := run
  unfold afterHandover dataAt balance at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨_, a', received, h_6⟩ := bind_ok.mp h
  have same := (received_checked received).2.2
  rw [same] at h_6 received
  obtain ⟨_, a2, capacity, h_6⟩ := bind_ok.mp h_6
  obtain ⟨m, _, h1, h_7⟩ := bind_ok.mp h_6
  obtain ⟨em, es_h1⟩ := acc_ok.mp h1
  rw [es_h1] at h_7
  obtain ⟨buffer, _, h2, h_8⟩ := bind_ok.mp h_7
  obtain ⟨emb, es_h2⟩ := load64_ok.mp h2
  rw [es_h2] at h_8
  obtain ⟨_, b, h3, h_9⟩ := bind_ok.mp h_8
  have eb' := store64_ok.mp h3
  obtain ⟨v, _, h4, h_10⟩ := bind_ok.mp h_9
  obtain ⟨ev', es_h4⟩ := acc_ok.mp h4
  rw [es_h4] at h_10
  obtain ⟨vault, _, h5, h_11⟩ := bind_ok.mp h_10
  obtain ⟨evb, es_h5⟩ := load64_ok.mp h5
  rw [es_h5] at h_11
  obtain ⟨_, w, h6, h_12⟩ := bind_ok.mp h_11
  have ew' := store64_ok.mp h6
  obtain ⟨t1, _, g1, h_13⟩ := bind_ok.mp h_12
  obtain ⟨et1, eg1⟩ := acc_ok.mp g1
  rw [eg1] at h_13
  obtain ⟨s1', _, g2, h_14⟩ := bind_ok.mp h_13
  obtain ⟨es1, eg2⟩ := acc_ok.mp g2
  rw [eg2] at h_14
  obtain ⟨n1, _, g3, h_15⟩ := bind_ok.mp h_14
  obtain ⟨_, eg3⟩ := load64_ok.mp g3
  rw [eg3] at h_15
  obtain ⟨_, d1, first, h_16⟩ := bind_ok.mp h_15
  obtain ⟨_, d2, portfolio, h_17⟩ := bind_ok.mp h_16
  obtain ⟨t2, _, g4, h_18⟩ := bind_ok.mp h_17
  obtain ⟨et2, eg4⟩ := acc_ok.mp g4
  rw [eg4] at h_18
  obtain ⟨s2', _, g5, h_19⟩ := bind_ok.mp h_18
  obtain ⟨es2, eg5⟩ := acc_ok.mp g5
  rw [eg5] at h_19
  obtain ⟨n2, _, g6, h_20⟩ := bind_ok.mp h_19
  obtain ⟨_, eg6⟩ := load64_ok.mp g6
  rw [eg6] at h_20
  obtain ⟨_, d3, second, h_21⟩ := bind_ok.mp h_20
  obtain ⟨_, d4, matcher, h_22⟩ := bind_ok.mp h_21
  obtain ⟨_, z, bound, h_23⟩ := bind_ok.mp h_22
  rw [et1, es1] at first
  rw [et2, es2] at second
  simp only [AccountView.dataPtr] at *
  have calls : Deposits ctx arr values w z := ⟨d1, d2, d3, d4, n1, n2, first, portfolio, second, matcher, bound⟩
  obtain ⟨_, z1, checked, h_24⟩ := bind_ok.mp h_23
  obtain ⟨_, z2, closed, written⟩ := bind_ok.mp h_24
  have after := (deposited checked).1
  have eb2 : buffer = held a2 arr 12 Mkt.buffer := by unfold held; rw [← em]; exact emb
  have ev : vault = held b arr 11 tokenAmount := by unfold held; rw [← ev']; exact evb
  have ebb : b = a2.writeU64 (values + Val.buffer) buffer := eb'
  have ew : w = (a2.writeU64 (values + Val.buffer) buffer).writeU64 (values + Val.vault) vault := by rw [ew', ebb]
  rw [ebb] at ev
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := e.blocks.top
  have s1 := e.stack
  have s2 := e.below
  have s3 := e.above
  have low := e.accounts.input.low
  have high := e.accounts.input.high
  have v40 : (values + Val.buffer).toNat = values.toNat + 40 := plus (by show values.toNat + 40 < _; omega)
  have v48 : (values + Val.vault).toNat = values.toNat + 48 := plus (by show values.toNat + 48 < _; omega)
  have fresh := capacity_writes capacity (by omega)
  have stored : Wrote values.toNat 56 a w := by
    rw [ew]
    exact (fresh.also ((wrote64 a2 (by omega)).wide (by omega) (by omega))).also ((wrote64 _ (by omega)).wide (by omega) (by omega))
  have handled : settingOf w = settingOf a := by
    obtain ⟨_, _, _, e2⟩ := capacity_ok capacity
    rw [ew, e2]; rfl
  have old (q : UInt64) (lq : q.toNat + 8 ≤ values.toNat ∨ values.toNat + 56 ≤ q.toNat) (fit : q.toNat + 8 ≤ 2 ^ 64) :
      w.readU64 q = a.readU64 q := stored.r64 (by omega) fit
  have listed (i : UInt64) (li : i.toNat < 30) : w.readU64 (arr + 8 * i) = a.readU64 (arr + 8 * i) := by
    have at_ := slot e.accounts.input i li
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    exact old _ (Or.inr (by omega)) (by omega)
  have same_w (x : UInt64) (ax : Account x) : Same x a w := fun y hy =>
    stored.mem y (by have := ax.1; have := hy.1; omega)
  have accounts : Accounts w arr :=
    { input :=
        { low := by rw [stored.sp]; exact low
          high := high
          acc := fun i li => by rw [listed i li]; exact e.accounts.input.acc i li
          apart := fun i j li lj => by rw [listed i li, listed j lj]; exact e.accounts.input.apart i j li lj }
      distinct := fun i j li lj q => e.accounts.distinct i j li lj (by rwa [listed i li, listed j lj] at q) }
  have blocks : Blocks w ctx arr :=
    { top := by rw [stored.sp]; exact top
      low := by rw [stored.sp]; exact e.blocks.low
      high := e.blocks.high
      list := by
        have z0 : ctx + Ctx.list = ctx := UInt64.add_zero ctx
        have l := e.blocks.list
        have := e.blocks.high
        rw [z0] at l ⊢
        rw [old ctx (Or.inr s2) (by omega)]; exact l }
  have room_w : 100000 ≤ w.stackSp.toNat := by rw [stored.sp]; exact e.room
  have guarded := deposits_guard blocks accounts room_w calls
  have run := guarded.frame
  have keep (x : UInt64) (ax : Account x) (apart : ∀ i ∈ moved, a.readU64 (arr + 8 * i) ≠ x ∧ Beside room (a.readU64 (arr + 8 * i)) x) :
      ∀ y, At w arr moved y → y ≠ x ∧ Beside room y x := by
    rintro y ⟨i, mi, rfl⟩
    rw [listed i (moved_small i mi)]
    exact apart i mi
  have rule_w : Housed room (At w arr moved) w :=
    ((housed_slots e.accounts.input space lens).low handled fun y l => stored.mem y (by omega)).sub <| by
      rintro _ ⟨i, mi, rfl⟩
      exact ⟨i, moved_small i mi, listed i (moved_small i mi)⟩
  have space_w : Spaced room w arr 30 := space.of listed
  have curve_account := e.accounts.input.acc 24 (by decide)
  have record : Same (a.readU64 (arr + 8 * 24)) w z := by
    refine run.keeps _ curve_account (fun y m => ?_) rule_w
    have := e.accounts.outside space moved 24 (by decide) (by decide) moved_small
    obtain ⟨i, mi, rfl⟩ := m
    rw [listed i (moved_small i mi)]
    exact this _ (at_mem mi)
  have crv := curve_account.1; have crv' := curve_account.2
  have in_record (o : UInt64) (lo_ : o.toNat ≤ 4096) (t' : SvmState) (keeps : Same (a.readU64 (arr + 8 * 24)) w t') :
      t'.readU64 (c + o) = a.readU64 (c + o) := by
    rw [e.record]
    exact ((same_w _ curve_account).trans keeps).word curve_account lo_
  have untouched : Untouched a w z ctx arr values c :=
    { curve := by
        have z0 : (ctx + Ctx.curve).toNat = ctx.toNat + 24 := by
          have := e.blocks.high
          exact plus (show ctx.toNat + 24 < _ by omega)
        have := e.blocks.high
        rw [run.word (by rw [stored.sp]; omega) (by omega), old _ (Or.inr (by omega)) (by omega)]
        exact e.curve
      list := fun i hi => by
        have li : i.toNat < 30 := by rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [accounts.same run i li, listed i li]
      buffer := run.word (by rw [stored.sp]; omega) (by omega)
      vault := run.word (by rw [stored.sp]; omega) (by omega)
      capital := in_record Crv.capitalPaid (by decide) z record
      paid := in_record Crv.bufferPaid (by decide) z record }
  have held2 (i o : UInt64) (li : i.toNat < 30) (lo_ : o.toNat ≤ 4096) : held a2 arr i o = held a arr i o := by
    have at_ := slot e.accounts.input i li
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    have ai := e.accounts.input.acc i li
    have same2 : Same (a.readU64 (arr + 8 * i)) a a2 := fun y hy => fresh.mem y (by have := ai.1; have := hy.1; omega)
    unfold held
    rw [fresh.r64 (p := arr + 8 * i) (Or.inr (by omega)) (by omega)]
    exact same2.word ai lo_
  have before : buffer = held a arr 12 Mkt.buffer := eb2.trans (held2 12 _ (by decide) (by decide))
  have vault_before : vault = held a arr 11 tokenAmount := by
    have v11 := e.accounts.input.acc 11 (by decide)
    have one : Wrote (values.toNat + 40) 8 a2 (a2.writeU64 (values + Val.buffer) buffer) := by
      rw [← v40]; exact wrote64 a2 (by omega)
    have at_ := slot e.accounts.input 11 (by decide)
    have e2 : (arr + 8 * 11).toNat = arr.toNat + 88 := plus (show arr.toNat + 88 < _ by
      have : (8 * 11 : UInt64).toNat = 88 := rfl
      omega)
    have big := v11.2; have small := v11.1
    have d1 : (a.readU64 (arr + 8 * 11) + 88).toNat = (a.readU64 (arr + 8 * 11)).toNat + 88 := plus (by have : (88 : UInt64).toNat = 88 := rfl; have : (a.readU64 (arr + 8 * 11)).toNat < 2 ^ 62 := (e.accounts.input.acc 11 (by decide)).2; omega)
    have d2 : (a.readU64 (arr + 8 * 11) + 88 + tokenAmount).toNat = (a.readU64 (arr + 8 * 11)).toNat + 152 := by
      have : tokenAmount.toNat = 64 := rfl
      rw [plus (by omega), d1, this]
    rw [ev]
    unfold held
    have name : a2.readU64 (arr + 8 * 11) = a.readU64 (arr + 8 * 11) := fresh.r64 (by omega) (by omega)
    have same2 := held2 11 tokenAmount (by decide) (by decide)
    unfold held at same2
    rw [name] at same2
    rw [one.r64 (p := arr + 8 * 11) (by omega) (by omega), name, one.r64 (by omega) (by omega)]
    exact same2
  have checked_state : z1 = z := (deposited checked).2
  subst checked_state
  have at40 : (values + Val.buffer).toNat = values.toNat + 40 := v40
  have both : w.readU64 (values + Val.buffer) = buffer ∧ w.readU64 (values + Val.vault) = vault := by
    rw [ew]
    refine ⟨?_, SvmState.readU64_writeU64_same _ _ _⟩
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  obtain ⟨r8, r19, _, empty, all, pots, capital⟩ := conserved_words received both untouched after
  have accounts_z := accounts.keep run
  have blocks_z := blocks.keep run
  have room_z : 90000 ≤ z1.stackSp.toNat := by have := run.room; omega
  have closes := close_guard blocks_z accounts_z (by omega) closed
  have close := closes.frame
  have write := write_pool_frame (blocks_z.keep close) (accounts_z.keep close) written
  have tail : Frame (At z1 arr [8, 0, 1]) 448 z1 t :=
    frame_next accounts_z close write (fun i m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
      exact Or.inr (Or.inr m)) (few [8, 0, 1] (by decide))
  have whole : Frame (At w arr moved) 3768 w t :=
    (frame_next accounts run tail (within [8, 0, 1] (by decide)) moved_small).more (by omega)
  have at_end (i o : UInt64) (li : i.toNat < 30) (no : i ∉ [8, 0, 1]) (lo_ : o.toNat ≤ 4096) :
      later a t arr i o = held z1 arr i o := by
    have ai := accounts_z.input.acc i li
    have kept : Same (z1.readU64 (arr + 8 * i)) z1 t :=
      tail.keeps _ ai (accounts_z.outside (space_w.of fun k lk => accounts.same run k lk)
          [8, 0, 1] i li no (few [8, 0, 1] (by decide)))
        ((run.housed (fun _ m => m) rule_w).sub fun _ ⟨k, mk, e⟩ => ⟨k, within [8, 0, 1] (by decide) k mk,
            e.trans (accounts.same run k (few [8, 0, 1] (by decide) k mk))⟩)
    have name : z1.readU64 (arr + 8 * i) = a.readU64 (arr + 8 * i) := (accounts.same run i li).trans (listed i li)
    unfold later held
    rw [← name]
    exact kept.word ai lo_
  have writing : Guard (At z2 arr [1]) (At z2 arr [1]) 0 z2 t := .all write
  have ending := guard_next accounts (guard_next accounts guarded closes (within [8, 0, 1] (by decide)) (among (by decide))
    moved_small (among (by decide))) writing (within [1] (by decide)) (among (by decide)) moved_small (among (by decide))
  refine ⟨r8, r19, ?_, ?_, ?_, ?_, ?_, ?_, fun x ax apart => ?_, fun space x ax beside rule others => ?_, ?_,
    fun U x m fair p => ?_⟩
  · rw [at_end 19 tokenAmount (by decide) (by decide) (by decide)]; exact empty
  · rw [at_end 11 tokenAmount (by decide) (by decide) (by decide), all, vault_before]
  · rw [at_end 12 Mkt.buffer (by decide) (by decide) (by decide), pots, before]
  · rw [at_end 15 Pfl.capital (by decide) (by decide) (by decide)]; exact capital
  · refine in_record Crv.capitalPaid (by decide) t (whole.keeps _ curve_account (fun y m => ?_) rule_w)
    obtain ⟨i, mi, rfl⟩ := m
    rw [listed i (moved_small i mi)]
    exact e.accounts.outside space moved 24 (by decide) (by decide) moved_small _ (at_mem mi)
  · refine in_record Crv.bufferPaid (by decide) t (whole.keeps _ curve_account (fun y m => ?_) rule_w)
    obtain ⟨i, mi, rfl⟩ := m
    rw [listed i (moved_small i mi)]
    exact e.accounts.outside space moved 24 (by decide) (by decide) moved_small _ (at_mem mi)
  · exact (same_w x ax).trans (whole.keeps x ax (keep x ax apart) rule_w)
  · have key (y : UInt64) (ay : Account y) : readPubkey w (y + 8) = readPubkey a (y + 8) := (same_w y ay).key ay (by decide)
    have rule' : Housed space (At w arr moved) w := (rule.low handled fun y l => stored.mem y (by omega)).sub <| by
      rintro _ ⟨i, mi, rfl⟩
      exact ⟨i, mi, listed i (moved_small i mi)⟩
    refine (same_w x ax).trans (ending.spares space x ax (fun y ⟨i, mi, q⟩ => ?_) rule' fun y ⟨i, mi, q⟩ => ?_)
    · rw [q, listed i (moved_small i mi)]; exact beside _ (at_mem mi)
    · have li : i.toNat < 30 := few altered (by decide) i mi
      rw [q, listed i li, key x ax, key _ (e.accounts.input.acc i li)]
      exact others _ (at_mem mi)
  · have name : z2.readU64 (arr + 8 * 1) = a.readU64 (arr + 8 * 1) :=
      (accounts_z.same close 1 (by decide)).trans ((accounts.same run 1 (by decide)).trans (listed 1 (by decide)))
    have one := e.accounts.input.acc 1 (by decide)
    have o1 := one.1; have o2 := one.2
    have at88 : (a.readU64 (arr + 8 * 1) + 88).toNat = (a.readU64 (arr + 8 * 1)).toNat + 88 :=
      plus (by have : (88 : UInt64).toNat = 88 := rfl; omega)
    have mark := (write_pool_wrote written (by rw [name]; omega)).2
    unfold later
    rw [UInt64.add_zero, ← name]
    exact mark
  · have all := housed_slots e.accounts.input space lens
    exact ending.frame.plain (fun y ⟨i, mi, q⟩ => ⟨i, moved_small i mi, q.trans (listed i (moved_small i mi))⟩)
      (all.low handled fun y l => stored.mem y (by omega)) m
      (fair.of handled (names_of_bytes all.accounts fun y my b l _ => stored.mem b (by have := (all.accounts y my).1; omega))) (p.same (all.accounts x m) (same_w x (all.accounts x m)))

/-- **The money of the market start, from the handover to the end of an accepted `Graduate`.** Let `a` be the state of the real run (`GraduationRun`) that
    the handover leaves, `buffer` the market's buffer and `vault` the balance of Core's vault in it. If the program still
    has on its stack what it wrote there (`Entered`, a premise), the thirty accounts lie beside each other (`Spaced`), `a`
    records their lengths (`Lengths`) and the sums fit in a word, then at the
    end:

    the receivers held exactly the capital and the buffer that the curve's record names in `a`; the buffer receiver is empty; Core's vault has
    exactly both more; the market's buffer has the buffer more; the pool's portfolio has that capital; the
    curve's two words say what they said; and every account other than the payer, the pool, the token program, the
    quote mint, the reserve receiver, the vault, the market, the portfolio, the matcher's context, the buffer receiver
    and Core's account 10 that lies beside these keeps its header except lamports and its first 4,104 data bytes. -/
theorem graduate_money {room : UInt64 → Nat} {arr data program ctx values clock c : UInt64} {s a t : SvmState}
    (run : GraduationRun arr data program ctx values clock c s a t) (e : Entered a ctx arr values c)
    (space : Spaced room a arr 30) (lens : Lengths room a arr 30)
    (fits : (held a arr 11 tokenAmount).toNat + (a.readU64 (c + Crv.capitalPaid)).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat < 2 ^ 64)
    (pot : (held a arr 12 Mkt.buffer).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat < 2 ^ 64) :
    (held a arr 8 tokenAmount).toNat = (a.readU64 (c + Crv.capitalPaid)).toNat ∧
      (held a arr 19 tokenAmount).toNat = (a.readU64 (c + Crv.bufferPaid)).toNat ∧
      later a t arr 19 tokenAmount = 0 ∧
      (later a t arr 11 tokenAmount).toNat = (held a arr 11 tokenAmount).toNat + (a.readU64 (c + Crv.capitalPaid)).toNat +
        (a.readU64 (c + Crv.bufferPaid)).toNat ∧
      (later a t arr 12 Mkt.buffer).toNat = (held a arr 12 Mkt.buffer).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat ∧
      (later a t arr 15 Pfl.capital).toNat = (a.readU64 (c + Crv.capitalPaid)).toNat ∧
      t.readU64 (c + Crv.capitalPaid) = a.readU64 (c + Crv.capitalPaid) ∧
      t.readU64 (c + Crv.bufferPaid) = a.readU64 (c + Crv.bufferPaid) ∧
      ∀ x : UInt64, Account x → (∀ i ∈ moved, a.readU64 (arr + 8 * i) ≠ x ∧ Beside room (a.readU64 (arr + 8 * i)) x) → Same x a t := by
  obtain ⟨r8, r19, empty, all, pots, capital, reserve, paid, rest, -, -⟩ := graduate_words run.after e space lens
  have sum : (a.readU64 (c + Crv.capitalPaid) + a.readU64 (c + Crv.bufferPaid)).toNat =
      (a.readU64 (c + Crv.capitalPaid)).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat := plus (by omega)
  refine ⟨congrArg UInt64.toNat r8, congrArg UInt64.toNat r19, empty, ?_, ?_, congrArg UInt64.toNat capital, reserve, paid, rest⟩
  · rw [all, plus (by omega)]; omega
  · rw [pots, plus (by omega)]

/-! ### The layout premises can be met -/

/-- `n` accounts `0x10000` apart, listed at `0x300000000`. -/
def rows (n : Nat) : List (UInt64 × UInt64) :=
  (List.range n).map (fun k => (0x300000000 + 8 * UInt64.ofNat k, 0x400000000 + 0x10000 * UInt64.ofNat k))

/-- The lengths of `n` accounts of `rows`: none has data. -/
def empty (n : Nat) : List (UInt64 × UInt64) := (List.range n).map (fun k => (0x400000000 + 0x10000 * UInt64.ofNat k + 80, 0))

/-- A called program that accepts every call and changes nothing. -/
def gentle (m : UInt64 → UInt8) (_ : CpiInvocation) : UInt64 × (UInt64 → UInt8) := (0, m)

/-- A state whose stack is in use from `0x100000000`, whose called programs are `gentle` and that records an account without
    data at every place, with `l` written. -/
def still (base : SvmState) (l : List (UInt64 × UInt64)) : SvmState :=
  put { base with stackSp := 0x100000000, cpiHandler := gentle, callerSlotOrigDataLens := fun _ => some 0 } l

theorem still_keeps (base : SvmState) (l : List (UInt64 × UInt64)) :
    (still base l).stackSp = 0x100000000 ∧ settingOf (still base l) = (gentle, fun _ => some 0) := by
  have kept : ∀ (l : List (UInt64 × UInt64)) (x : SvmState),
      (put x l).stackSp = x.stackSp ∧ settingOf (put x l) = settingOf x := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons w rest ih =>
      obtain ⟨p, v⟩ := w
      exact fun x => ih (x.writeU64 p v)
  exact kept l _

theorem still_record (base : SvmState) (l : List (UInt64 × UInt64)) (y : UInt64) : (still base l).callerSlotOrigDataLens y = some
    0 :=
  congrFun (congrArg Prod.snd (still_keeps base l).2) y

/-- The premise about the called programs (`Harmless`) can be met: these make no account a lot or an epoch record. -/
theorem gentle_fair {W : Pubkey} {K : UInt64 → Prop} {s : SvmState} {x : UInt64} (h : s.cpiHandler = gentle) : Harmless W K s x :=
  fun u t ix infos n seeds q rc e _ _ _ run p => by
  have g : u.cpiHandler = gentle := (congrArg Prod.fst e).trans h
  have m : t.mem = u.mem := by
    have z := (call_checked run).2
    rw [g] at z
    exact z.trans (funext fun a => ite_self _)
  have word (y : UInt64) : t.readU64 y = u.readU64 y := by unfold SvmState.readU64 SvmState.readU32; rw [m]
  exact p.words (by unfold readPubkey; rw [word, word, word, word]) (word _) (word _)

/-- An account without data is `Sized` there, if 10240 bytes fit its room. -/
theorem still_sized {room : UInt64 → Nat} {base : SvmState} {l : List (UInt64 × UInt64)} {y : UInt64} (large : 10240 ≤ room y)
    (none_ : (still base l).readU64 (y + 80) = 0) : Sized room (still base l) y :=
  ⟨0, still_record base l y, by rw [none_]; decide, by simpa using large⟩

theorem row_apart {i j : UInt64} (li : i.toNat < 30) (lj : j.toNat < 30) :
    (0x400000000 + 0x10000 * i : UInt64) = 0x400000000 + 0x10000 * j ∧ i = j ∨
      i ≠ j ∧ ((0x400000000 + 0x10000 * i : UInt64).toNat + 10328 ≤ (0x400000000 + 0x10000 * j : UInt64).toNat ∨
        (0x400000000 + 0x10000 * j : UInt64).toNat + 10328 ≤ (0x400000000 + 0x10000 * i : UInt64).toNat) := by
  have place (i : UInt64) (l : i.toNat < 30) : (0x400000000 + 0x10000 * i : UInt64).toNat = 0x400000000 + 0x10000 * i.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    simp
    omega
  by_cases e : i = j
  · exact Or.inl ⟨by rw [e], e⟩
  · have ne : i.toNat ≠ j.toNat := fun q => e (UInt64.toNat.inj q)
    refine Or.inr ⟨e, ?_⟩
    rw [place i li, place j lj]
    omega

/-- The accounts of `rows` lie beside each other, if the room of each ends before the next. -/
theorem row_beside {room : UInt64 → Nat} {i j : UInt64} (li : i.toNat < 30) (lj : j.toNat < 30)
    (ends : room (0x400000000 + 0x10000 * i) ≤ 65448) : Beside room (0x400000000 + 0x10000 * i) (0x400000000 + 0x10000 * j) := by
  have place (i : UInt64) (l : i.toNat < 30) : (0x400000000 + 0x10000 * i : UInt64).toNat = 0x400000000 + 0x10000 * i.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    simp
    omega
  refine ⟨?_, fun below => ?_⟩
  · rcases row_apart li lj with q | q
    · exact Or.inl q.1
    · exact Or.inr q.2
  · rw [place i li, place j lj] at below
    rw [place i li, place j lj]
    omega

theorem row_account {i : UInt64} (li : i.toNat < 30) : Account (0x400000000 + 0x10000 * i) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Account
  rw [UInt64.toNat_add, UInt64.toNat_mul, lo]
  simp
  omega

/-- **The premises of `graduate_money` about the state after the handover hold together** in one memory with a called
    program that changes nothing, so they do not contradict each other. That the program accepts a run is what the harness
    shows. -/
theorem entered_premises_met (base : SvmState) : ∃ (room : UInt64 → Nat) (a : SvmState) (ctx arr values c : UInt64),
    Entered a ctx arr values c ∧ Spaced room a arr 30 ∧ Lengths room a arr 30 ∧
    (held a arr 11 tokenAmount).toNat + (a.readU64 (c + Crv.capitalPaid)).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat < 2 ^ 64 ∧
    (held a arr 12 Mkt.buffer).toNat + (a.readU64 (c + Crv.bufferPaid)).toNat < 2 ^ 64 := by
  let l : List (UInt64 × UInt64) := rows 30 ++ empty 30 ++
    [(0x200000000, 0x300000000), (0x200000000 + 24, 0x400180058), (0x4000B0000 + 88 + tokenAmount, 3),
     (0x400180058 + Crv.capitalPaid, 500), (0x400180058 + Crv.bufferPaid, 4), (0x4000C0000 + 88 + Mkt.buffer, 7)]
  have listed : ∀ k : Fin 30, (still base l).readU64 (0x300000000 + 8 * UInt64.ofNat k.val) =
      0x400000000 + 0x10000 * UInt64.ofNat k.val :=
    fun k => word (by revert k; decide) (by revert k; decide) (by decide)
  have at_ (i : UInt64) (li : i.toNat < 30) : (still base l).readU64 (0x300000000 + 8 * i) = 0x400000000 + 0x10000 * i := by
    have := listed ⟨i.toNat, li⟩
    simpa using this
  have bare : ∀ k : Fin 30, (still base l).readU64 (0x400000000 + 0x10000 * UInt64.ofNat k.val + 80) = 0 :=
    fun k => word (by revert k; decide) (by revert k; decide) (by decide)
  have sp := (still_keeps base l).1
  have reserve : (still base l).readU64 (0x400180058 + Crv.capitalPaid) = 500 := word (by decide)
  have paid : (still base l).readU64 (0x400180058 + Crv.bufferPaid) = 4 := word (by decide)
  have vault : held (still base l) 0x300000000 11 tokenAmount = 3 := by
    unfold held
    rw [at_ 11 (by decide)]
    exact word (by decide)
  have pot : held (still base l) 0x300000000 12 Mkt.buffer = 7 := by
    unfold held
    rw [at_ 12 (by decide)]
    exact word (by decide)
  refine ⟨fun _ => 10240, still base l, 0x200000000, 0x300000000, 0x180000000, 0x400180058, ?_,
    fun i j li lj => by rw [at_ i li, at_ j lj]; exact row_beside li lj (by decide),
    fun i li => by rw [at_ i li]; exact still_sized (Nat.le_refl _) (by simpa using bare ⟨i.toNat, li⟩),
    by rw [vault, reserve, paid]; decide, by rw [pot, paid]; decide⟩
  exact
    { accounts :=
        { input :=
            { low := by rw [sp]; decide
              high := by decide
              acc := fun i li => by rw [at_ i li]; exact row_account li
              apart := fun i j li lj => by
                rw [at_ i li, at_ j lj]
                rcases row_apart li lj with q | q
                · exact Or.inl q.1
                · exact Or.inr q.2 }
          distinct := fun i j li lj q => by
            rw [at_ i li, at_ j lj] at q
            rcases row_apart li lj with r | r
            · exact r.2
            · have := congrArg UInt64.toNat q
              have := r.2
              omega }
      blocks :=
        { top := by rw [sp]; decide
          low := by rw [sp]; decide
          high := by decide
          list := word (by decide) }
      curve := word (by decide)
      record := by
        rw [at_ 24 (by decide)]
        decide
      stack := by rw [sp]; decide
      below := by decide
      above := by decide
      room := by rw [sp]; decide }

end PerpUpG0004.GraduationMoney
