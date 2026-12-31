/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a release may be made of: every program in it is one that nobody can change any more, and its vault is a token account of
  the quote mint. All of it is read in the state in which `ProposeRelease` begins.
-/
import PerpUpG0004.RegisterOperator

set_option autoImplicit false

namespace PerpUpG0004.RegisterProposed

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
  PerpUpG0004.RegisterHandlers PerpUpG0004.RegisterOperator

theorem executable_ok {a : UInt64} {b : Bool} {s t : SvmState} :
    AccountView.isExecutable a s = .ok b t ↔ b = (s.readU8 (a + 3) != 0) ∧ t = s := by
  simp only [AccountView.isExecutable, bind_ok, rawLoadU8, pure_ok]
  constructor
  · rintro ⟨_, _, h, rfl, rfl⟩; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl, rfl⟩

def loader : Pubkey := ⟨LOADER_V3_0, LOADER_V3_1, LOADER_V3_2, LOADER_V3_3⟩

/-- `prog` is a program of the upgradeable loader, `pd` holds its code, and it has no upgrade authority: byte 12 of that
    account is the mark that says whether there is one. -/
structure Frozen (s : SvmState) (prog pd : UInt64) : Prop where
  executable : s.readU8 (prog + 3) ≠ 0
  loaded : readPubkey s (prog + 40) = loader
  short : s.readU64 (prog + 80) = programAccountSize
  program : s.readU32 (prog + 88) = 2
  names : readPubkey s (prog + 88 + 4) = readPubkey s (pd + 8)
  dataLoaded : readPubkey s (pd + 40) = loader
  long : programDataHeader < s.readU64 (pd + 80)
  data : s.readU32 (pd + 88) = 3
  noAuthority : s.readU8 (pd + 88 + 12) = 0

/-- The 32 bytes at `out`. -/
abbrev At (out : UInt64) (x : Nat) : Prop := out.toNat ≤ x ∧ x < out.toNat + 32

theorem data_address_moved {prog pd : UInt64} {u : Unit} {s t : SvmState} (h : requireProgramDataAddress prog pd s = .ok u t)
    (room : 88 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat < 2 ^ 63) : Moved s.stackSp.toNat 88 Nowhere s t := by
  unfold requireProgramDataAddress at h
  obtain ⟨p, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨at_, -, m1⟩ := alloc_moved (top := s.stackSp.toNat) h1 (by decide) room
  have n88 : (88 : UInt64).toNat = 88 := rfl
  rw [n88] at at_ m1
  have place (o : UInt64) (l : o.toNat ≤ 80) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have write (o v : UInt64) (l : o.toNat ≤ 80) (x : SvmState) : Moved s.stackSp.toNat 0 Nowhere x (x.writeU64 (p + o) v) := by
    have := place o l
    exact write64_moved (by omega) (fun y _ _ _ => by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  have m2 : Moved s.stackSp.toNat 0 Nowhere s1 s2 := by
    unfold storeKeyWords at h2
    obtain ⟨_, _, k1, h2⟩ := bind_ok.mp h2
    obtain ⟨_, _, k2, h2⟩ := bind_ok.mp h2
    obtain ⟨_, _, k3, h2⟩ := bind_ok.mp h2
    rw [store64_ok.mp h2, store64_ok.mp k3, store64_ok.mp k2, store64_ok.mp k1]
    exact (((write 0 _ (by decide) _).trans (write 8 _ (by decide) _)).trans (write 16 _ (by decide) _)).trans (write 24 _ (by decide) _)
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m3 : Moved s.stackSp.toNat 0 Nowhere s2 s3 := by rw [store64_ok.mp h3]; exact write 32 _ (by decide) _
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  have m4 : Moved s.stackSp.toNat 0 Nowhere s3 s4 := by rw [store64_ok.mp h4]; exact write 40 _ (by decide) _
  obtain ⟨rc, s5, h5, h⟩ := bind_ok.mp h
  have wr : Wrote p.toNat 88 s4 s5 := find_wrote h5 (by decide) (by omega)
  have m5 : Moved s.stackSp.toNat 0 Nowhere s4 s5 := moved_of_wrote wr (handler_ok h5) (find_clock h5) (fun x _ _ _ => by omega)
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  rw [(require_ok.mp h6).2] at h
  obtain ⟨_, s7, h7, h⟩ := bind_ok.mp h
  rw [((pubkeyEq_ok_iff ..).mp h7).2] at h
  rw [(require_ok.mp h).2]
  exact ((((m1.trans m2).trans m3).trans m4).trans m5).weaken (Nat.le_refl _) (by omega) fun _ _ z => z

/-- What an accepted `frozenProgram` has read, in the state in which it began. It writes 32 bytes at `out` and to new stack. -/
theorem frozen_ok {prog pd out : UInt64} {u : Unit} {s t : SvmState} (h : frozenProgram prog pd out s = .ok u t)
    (room : 104 ≤ s.stackSp.toNat) (a : Account prog) (b : Account pd) (low : s.stackSp.toNat ≤ out.toNat)
    (high : out.toNat + 32 ≤ ACC_MEM_LO.toNat) : Frozen s prog pd ∧ Moved s.stackSp.toNat 104 (At out) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2; have b1 := b.1; have b2 := b.2
  unfold frozenProgram at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, z1⟩ := executable_ok.mp h1
  rw [z1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, z2⟩ := require_ok.mp h2
  rw [z2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨z3, e3⟩ := keyIs_ok h3
  rw [z3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, z4⟩ := require_ok.mp h4
  rw [z4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨e5, z5⟩ := len_ok.mp h5
  rw [z5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨c6, z6⟩ := require_ok.mp h6
  rw [z6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨e7, z7⟩ := load32_ok.mp h7
  rw [z7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h
  obtain ⟨c8, z8⟩ := require_ok.mp h8
  rw [z8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨e9, z9⟩ := (pubkeyEq_ok_iff ..).mp h9
  rw [z9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  obtain ⟨c10, z10⟩ := require_ok.mp h10
  rw [z10] at h
  obtain ⟨_, x, h11, h⟩ := bind_ok.mp h
  have m := data_address_moved h11 (by omega) (by omega)
  have far (o : UInt64) (l : o.toNat ≤ 1000) : (pd + o).toNat = pd.toNat + o.toNat := plus (by omega)
  obtain ⟨_, _, h12, h⟩ := bind_ok.mp h
  obtain ⟨z12, e12⟩ := keyIs_ok h12
  rw [z12] at h
  obtain ⟨_, _, h13, h⟩ := bind_ok.mp h
  obtain ⟨c13, z13⟩ := require_ok.mp h13
  rw [z13] at h
  obtain ⟨_, _, h14, h⟩ := bind_ok.mp h
  obtain ⟨e14, z14⟩ := len_ok.mp h14
  rw [z14] at h
  obtain ⟨_, _, h15, h⟩ := bind_ok.mp h
  rw [(require_ok.mp h15).2] at h
  obtain ⟨_, _, h16, h⟩ := bind_ok.mp h
  obtain ⟨e16, z16⟩ := load32_ok.mp h16
  rw [z16] at h
  obtain ⟨_, _, h17, h⟩ := bind_ok.mp h
  obtain ⟨c17, z17⟩ := require_ok.mp h17
  rw [z17] at h
  obtain ⟨_, _, h18, h⟩ := bind_ok.mp h
  obtain ⟨e18, z18⟩ := load8_ok.mp h18
  rw [z18] at h
  obtain ⟨_, _, h19, h⟩ := bind_ok.mp h
  obtain ⟨c19, z19⟩ := require_ok.mp h19
  rw [z19] at h
  obtain ⟨_, _, h20, h⟩ := bind_ok.mp h
  obtain ⟨c20, z20⟩ := require_ok.mp h20
  rw [z20] at h
  have r := m.room; have l := m.low
  obtain ⟨vec, y1, h21, h⟩ := bind_ok.mp h
  obtain ⟨p21, -, m21⟩ := alloc_moved (top := s.stackSp.toNat) h21 (by decide) (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have n16 : (16 : UInt64).toNat = 16 := rfl
  rw [n16] at p21 m21
  obtain ⟨_, y2, h22, h⟩ := bind_ok.mp h
  have m22 : Moved s.stackSp.toNat 0 Nowhere y1 y2 :=
    part_moved (p := vec) (o := 0) (n := 16) (by rw [UInt64.add_zero]; exact h22) (by decide) (by omega) (by omega)
  obtain ⟨rc, y3, h23, h⟩ := bind_ok.mp h
  have w23 := sha_wrote h23 (by omega)
  have m23 : Moved s.stackSp.toNat 0 (At out) y2 y3 := by
    have k := sha_moved (top := out.toNat + 32) h23 (by omega) (Nat.le_refl _)
    exact moved_of_wrote w23 k.handler k.clock (fun _ p q _ => ⟨p, q⟩)
  rw [(require_ok.mp h).2]
  rw [e1] at c2; rw [e5] at c6; rw [e7, UInt64.add_zero] at c8; rw [e9, decide_eq_true_eq] at c10
  rw [e14] at c20; rw [e16, UInt64.add_zero] at c17; rw [e18] at c19
  have f8 := far 8 (by decide); have f40 := far 40 (by decide); have f80 := far 80 (by decide)
  have f88 := far 88 (by decide); have f100 := far (88 + 12) (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have n100 : (88 + 12 : UInt64).toNat = 100 := rfl
  have no : ∀ (q : UInt64) (n : Nat) (x : Nat), q.toNat ≤ x → x < q.toNat + n → ¬ Nowhere x := fun _ _ _ _ _ z => z
  refine ⟨{
    executable := by simpa using c2
    loaded := e3.mp c4
    short := eq_of_beq c6
    program := eq_of_beq c8
    names := c10
    dataLoaded := (m.key (by omega) (by omega) (no _ _)).symm.trans (e12.mp c13)
    long := by
      have := of_decide_eq_true c20
      rwa [m.r64 (by omega) (by omega) (no _ _)] at this
    data := (m.r32 (by omega) (by omega) (no _ _)).symm.trans (eq_of_beq c17)
    noAuthority := by
      have := eq_of_beq c19
      change x.readU8 (pd + 88 + 12) = 0 at this
      rw [UInt64.add_assoc] at this ⊢
      exact (m.r8 (by omega) (fun z => z)).symm.trans this }, ?_⟩
  exact (((m.quiet.trans m21.quiet).trans m22.quiet).trans m23).weaken (Nat.le_refl _) (by omega) fun _ _ z => z

theorem Frozen.back {s x : SvmState} {top k : Nat} {A : Nat → Prop} {prog pd : UInt64} (f : Frozen x prog pd) (m : Moved top k A s x)
    (le : top ≤ ACC_MEM_LO.toNat) (off : ∀ y, ACC_MEM_LO.toNat ≤ y → ¬ A y) (a : Account prog) (b : Account pd) : Frozen s prog pd := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2; have b1 := b.1; have b2 := b.2
  have key {p o : UInt64} (c : Account p) (l : o.toNat ≤ 1000) : readPubkey x (p + o) = readPubkey s (p + o) := by
    have := c.1; have := c.2
    have : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    exact m.key (by omega) (by omega) fun y h _ => off y (by omega)
  have word {p o : UInt64} (c : Account p) (l : o.toNat ≤ 1000) : x.readU64 (p + o) = s.readU64 (p + o) := by
    have := c.1; have := c.2
    have : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    exact m.r64 (by omega) (by omega) fun y h _ => off y (by omega)
  have half {p o : UInt64} (c : Account p) (l : o.toNat ≤ 1000) : x.readU32 (p + o) = s.readU32 (p + o) := by
    have := c.1; have := c.2
    have : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    exact m.r32 (by omega) (by omega) fun y h _ => off y (by omega)
  have byte {p o : UInt64} (c : Account p) (l : o.toNat ≤ 1000) : x.readU8 (p + o) = s.readU8 (p + o) := by
    have := c.1; have := c.2
    have : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    exact m.r8 (by omega) (off _ (by omega))
  exact {
    executable := by rw [← byte a (by decide)]; exact f.executable
    loaded := (key a (by decide)).symm.trans f.loaded
    short := (word a (by decide)).symm.trans f.short
    program := (half a (by decide)).symm.trans f.program
    names := by
      have := f.names
      rwa [UInt64.add_assoc, key a (by decide), key b (by decide), ← UInt64.add_assoc] at this
    dataLoaded := (key b (by decide)).symm.trans f.dataLoaded
    long := by rw [← word b (by decide)]; exact f.long
    data := (half b (by decide)).symm.trans f.data
    noAuthority := by
      have := f.noAuthority
      rwa [UInt64.add_assoc, byte b (by decide), ← UInt64.add_assoc] at this }

/-- The vault of a release: an account of the Token program for the quote mint, set up and not frozen, with these programs named. -/
structure Collateral (s : SvmState) (arr : UInt64) : Prop where
  mint : readPubkey s (Acc s arr 11 + 8) = ⟨QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3⟩
  program : readPubkey s (Acc s arr 12 + 8) = ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
  owned : readPubkey s (Acc s arr 13 + 40) = ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
  sized : s.readU64 (Acc s arr 13 + 80) = tokenAccountSize
  holds : readPubkey s (Acc s arr 13 + 88) = ⟨QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3⟩
  usable : s.readU8 (Acc s arr 13 + 88 + 108) = 1

theorem collateral_ok {arr : UInt64} {u : Unit} {s t : SvmState} (h : checkCollateral arr s = .ok u t) : Collateral s arr ∧ t = s := by
  unfold checkCollateral at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, z1⟩ := keyAt_ok.mp h1
  rw [z1, e1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨z2, e2⟩ := keyIs_ok h2
  rw [z2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨c3, z3⟩ := require_ok.mp h3
  rw [z3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := keyAt_ok.mp h4
  rw [z4, e4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨z5, e5⟩ := keyIs_ok h5
  rw [z5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨c6, z6⟩ := require_ok.mp h6
  rw [z6] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
  obtain ⟨e7, z7⟩ := acc_ok.mp h7
  rw [z7, e7] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h
  obtain ⟨z8, e8⟩ := keyIs_ok h8
  rw [z8] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  obtain ⟨c9, z9⟩ := require_ok.mp h9
  rw [z9] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  obtain ⟨e10, z10⟩ := len_ok.mp h10
  rw [z10] at h
  obtain ⟨_, _, h11, h⟩ := bind_ok.mp h
  obtain ⟨c11, z11⟩ := require_ok.mp h11
  rw [z11] at h
  obtain ⟨_, _, h12, h⟩ := bind_ok.mp h
  obtain ⟨z12, e12⟩ := keyIs_ok h12
  rw [z12] at h
  obtain ⟨_, _, h13, h⟩ := bind_ok.mp h
  obtain ⟨c13, z13⟩ := require_ok.mp h13
  rw [z13] at h
  obtain ⟨_, _, h14, h⟩ := bind_ok.mp h
  obtain ⟨e14, z14⟩ := load8_ok.mp h14
  rw [z14] at h
  obtain ⟨c15, z15⟩ := require_ok.mp h
  rw [e10] at c11; rw [e14] at c15
  exact ⟨⟨e2.mp c3, e5.mp c6, e8.mp c9, eq_of_beq c11, e12.mp c13, eq_of_beq c15⟩, z15⟩

/-! ### All programs of a proposal -/

/-- The digests that the proposal's context at `ctx` takes. -/
abbrev Digests (ctx : UInt64) (x : Nat) : Prop := ctx.toNat + 32 ≤ x ∧ x < ctx.toNat + 256

section
variable {s x t : SvmState} {arr ctx out prog pd : UInt64} {n k : Nat}

theorem listed (m : Moved s.stackSp.toNat k (Digests ctx) s x) (i : Input s arr n) (off : ctx.toNat + 256 ≤ arr.toNat) (j : UInt64)
    (l : j.toNat < n) : x.readU64 (arr + 8 * j) = Acc s arr j := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have := i.low; have := i.high
  have e : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have q : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e]
  exact m.r64 (by omega) (by omega) fun y _ _ z => by have := z.2; omega

theorem next_frozen {u : Unit} (h : frozenProgram prog pd out x = .ok u t) (m : Moved s.stackSp.toNat k (Digests ctx) s x)
    (room : k + 104 ≤ s.stackSp.toNat) (a : Account prog) (b : Account pd) (low : s.stackSp.toNat ≤ ctx.toNat)
    (from_ : ctx.toNat + 32 ≤ out.toNat) (to : out.toNat + 32 ≤ ctx.toNat + 256) (high : ctx.toNat + 256 ≤ ACC_MEM_LO.toNat) :
    Frozen s prog pd ∧ Moved s.stackSp.toNat (k + 104) (Digests ctx) s t := by
  have r := m.room
  have l := m.low
  obtain ⟨f, w⟩ := frozen_ok h (by omega) a b (by omega) (by omega)
  exact ⟨f.back m (by omega) (fun y z q => by have := q.2; omega) a b,
    m.trans (w.weaken l (Nat.le_refl _) fun y _ z => ⟨Nat.le_trans from_ z.1, Nat.lt_of_lt_of_le z.2 to⟩)⟩

theorem next_component {i a b : UInt64} {u : Unit} (h : frozenComponent (componentPair arr i) ctx i out x = .ok u t)
    (m : Moved s.stackSp.toNat k (Digests ctx) s x) (inp : Input s arr n) (off : ctx.toNat + 256 ≤ arr.toNat)
    (ea : componentPair arr i + 8 * 0 = arr + 8 * a) (eb : componentPair arr i + 8 * 1 = arr + 8 * b)
    (few : i < s.readU64 (ctx + Ctx.count) → a.toNat < n ∧ b.toNat < n)
    (room : k + 104 ≤ s.stackSp.toNat) (low : s.stackSp.toNat ≤ ctx.toNat)
    (from_ : ctx.toNat + 32 ≤ out.toNat) (to : out.toNat + 32 ≤ ctx.toNat + 256) :
    (i < s.readU64 (ctx + Ctx.count) → Frozen s (Acc s arr a) (Acc s arr b)) ∧ Moved s.stackSp.toNat (k + 104) (Digests ctx) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high := inp.high
  have c24 : (ctx + Ctx.count).toNat = ctx.toNat + 24 := plus (by have : Ctx.count.toNat = 24 := rfl; omega)
  unfold frozenComponent at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, z1⟩ := load64_ok.mp h1
  rw [z1, e1, m.r64 (by omega) (by omega) (fun y _ _ z => by have := z.1; omega)] at h
  split at h
  · rename_i less
    obtain ⟨la, lb⟩ := few less
    obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
    obtain ⟨e2, z2⟩ := acc_ok.mp h2
    rw [ea, listed m inp off a la] at e2
    rw [z2, e2] at h
    obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
    obtain ⟨e3, z3⟩ := acc_ok.mp h3
    rw [eb, listed m inp off b lb] at e3
    rw [z3, e3] at h
    obtain ⟨f, w⟩ := next_frozen h m room (inp.acc a la) (inp.acc b lb) low from_ to (by omega)
    exact ⟨fun _ => f, w⟩
  · rename_i more
    rw [(pure_ok.mp h).2]
    exact ⟨fun z => absurd z more, m.weaken (Nat.le_refl _) (by omega) fun _ _ z => z⟩

end

/-- The programs of a proposal: Wrapper, Verifier and feed program at the positions 5, 7 and 9 and `count` components from
    position 15 on, each followed by the account of its code. The Wrapper is neither the Register nor the Curve. -/
structure Programs (s : SvmState) (arr program count : UInt64) : Prop where
  other : readPubkey s (Acc s arr 5 + 8) ≠ readPubkey s program
  notCurve : readPubkey s (Acc s arr 5 + 8) ≠ ⟨CURVE_PROGRAM_0, CURVE_PROGRAM_1, CURVE_PROGRAM_2, CURVE_PROGRAM_3⟩
  wrapper : Frozen s (Acc s arr 5) (Acc s arr 6)
  verifier : Frozen s (Acc s arr 7) (Acc s arr 8)
  feed : Frozen s (Acc s arr 9) (Acc s arr 10)
  first : 0 < count → Frozen s (Acc s arr 15) (Acc s arr 16)
  second : 1 < count → Frozen s (Acc s arr 17) (Acc s arr 18)
  third : 2 < count → Frozen s (Acc s arr 19) (Acc s arr 20)
  fourth : 3 < count → Frozen s (Acc s arr 21) (Acc s arr 22)

theorem programs_ok {arr ctx : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : checkPrograms arr ctx s = .ok u t) (inp : Input s arr n)
    (off : ctx.toNat + 256 ≤ arr.toNat) (low : s.stackSp.toNat ≤ ctx.toNat) (room : 728 ≤ s.stackSp.toNat)
    (few : 15 + 2 * (s.readU64 (ctx + Ctx.count)).toNat ≤ n) :
    Programs s arr (s.readU64 (ctx + Ctx.program)) (s.readU64 (ctx + Ctx.count)) ∧
      Moved s.stackSp.toNat 728 (Digests ctx) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high := inp.high
  have place (o : UInt64) (l : o.toNat ≤ 256) : (ctx + o).toNat = ctx.toNat + o.toNat := plus (by omega)
  have place2 (o : UInt64) (l : o.toNat ≤ 192) : (ctx + Ctx.digests + o).toNat = ctx.toNat + 32 + o.toNat := by
    have e : (ctx + Ctx.digests).toNat = ctx.toNat + 32 := place 32 (by decide)
    rw [plus (by omega), e]
  have q0 : (ctx + Ctx.digests).toNat = ctx.toNat + 32 := place 32 (by decide)
  have q1 : (ctx + Ctx.digests + 32).toNat = ctx.toNat + 64 := place2 32 (by decide)
  have q2 : (ctx + Ctx.digests + 64).toNat = ctx.toNat + 96 := place2 64 (by decide)
  have q3 : (ctx + Ctx.digests + 96).toNat = ctx.toNat + 128 := place2 96 (by decide)
  have q4 : (ctx + Ctx.digests + 128).toNat = ctx.toNat + 160 := place2 128 (by decide)
  have q5 : (ctx + Ctx.digests + 160).toNat = ctx.toNat + 192 := place2 160 (by decide)
  have q6 : (ctx + Ctx.digests + 192).toNat = ctx.toNat + 224 := place2 192 (by decide)
  have fifteen (j : UInt64) (l : j.toNat < 15) : j.toNat < n := by omega
  unfold checkPrograms at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, z1⟩ := keyAt_ok.mp h1
  rw [z1, e1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, z2⟩ := load64_ok.mp h2
  rw [z2, e2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, z3⟩ := (pubkeyEq_ok_iff ..).mp h3
  rw [z3, e3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, z4⟩ := require_ok.mp h4
  rw [z4] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  obtain ⟨z5, e5⟩ := keyIs_ok h5
  rw [z5] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  obtain ⟨c6, z6⟩ := require_ok.mp h6
  rw [z6] at h
  have m0 : Moved s.stackSp.toNat 0 (Digests ctx) s s := Moved.refl s
  obtain ⟨_, _, a1, h⟩ := bind_ok.mp h
  obtain ⟨v1, y1⟩ := acc_ok.mp a1
  rw [y1, v1] at h
  obtain ⟨_, _, a2, h⟩ := bind_ok.mp h
  obtain ⟨v2, y2⟩ := acc_ok.mp a2
  rw [y2, v2] at h
  obtain ⟨_, x1, r1, h⟩ := bind_ok.mp h
  obtain ⟨f1, m1⟩ := next_frozen r1 m0 (by omega) (inp.acc 5 (fifteen 5 (by decide))) (inp.acc 6 (fifteen 6 (by decide))) low
    (by omega) (by omega) (by omega)
  obtain ⟨_, _, a3, h⟩ := bind_ok.mp h
  obtain ⟨v3, y3⟩ := acc_ok.mp a3
  rw [listed m1 inp off 7 (fifteen 7 (by decide))] at v3
  rw [y3, v3] at h
  obtain ⟨_, _, a4, h⟩ := bind_ok.mp h
  obtain ⟨v4, y4⟩ := acc_ok.mp a4
  rw [listed m1 inp off 8 (fifteen 8 (by decide))] at v4
  rw [y4, v4] at h
  obtain ⟨_, x2, r2, h⟩ := bind_ok.mp h
  obtain ⟨f2, m2⟩ := next_frozen r2 m1 (by omega) (inp.acc 7 (fifteen 7 (by decide))) (inp.acc 8 (fifteen 8 (by decide))) low
    (by omega) (by omega) (by omega)
  obtain ⟨_, _, a5, h⟩ := bind_ok.mp h
  obtain ⟨v5, y5⟩ := acc_ok.mp a5
  rw [listed m2 inp off 9 (fifteen 9 (by decide))] at v5
  rw [y5, v5] at h
  obtain ⟨_, _, a6, h⟩ := bind_ok.mp h
  obtain ⟨v6, y6⟩ := acc_ok.mp a6
  rw [listed m2 inp off 10 (fifteen 10 (by decide))] at v6
  rw [y6, v6] at h
  obtain ⟨_, x3, r3, h⟩ := bind_ok.mp h
  obtain ⟨f3, m3⟩ := next_frozen r3 m2 (by omega) (inp.acc 9 (fifteen 9 (by decide))) (inp.acc 10 (fifteen 10 (by decide))) low
    (by omega) (by omega) (by omega)
  have pair (i o w : UInt64) (e : 120 + 16 * i + o = w) : componentPair arr i + o = arr + w := by
    unfold componentPair; rw [UInt64.add_assoc, e]
  have room4 (i : UInt64) (a b : Nat) (la : a ≤ 15 + 2 * i.toNat) (lb : b ≤ 16 + 2 * i.toNat) (z : i < s.readU64 (ctx + Ctx.count)) :
      a < n ∧ b < n := by
    have := UInt64.lt_iff_toNat_lt.mp z
    omega
  obtain ⟨_, x4, r4, h⟩ := bind_ok.mp h
  obtain ⟨f4, m4⟩ := next_component (a := 15) (b := 16) r4 m3 inp off (pair 0 (8 * 0) (8 * 15) (by decide)) (pair 0 (8 * 1) (8 * 16) (by decide))
    (room4 0 _ _ (by decide) (by decide)) (by omega) low (by omega) (by omega)
  obtain ⟨_, x5, r5, h⟩ := bind_ok.mp h
  obtain ⟨f5, m5⟩ := next_component (a := 17) (b := 18) r5 m4 inp off (pair 1 (8 * 0) (8 * 17) (by decide)) (pair 1 (8 * 1) (8 * 18) (by decide))
    (room4 1 _ _ (by decide) (by decide)) (by omega) low (by omega) (by omega)
  obtain ⟨_, x6, r6, h⟩ := bind_ok.mp h
  obtain ⟨f6, m6⟩ := next_component (a := 19) (b := 20) r6 m5 inp off (pair 2 (8 * 0) (8 * 19) (by decide)) (pair 2 (8 * 1) (8 * 20) (by decide))
    (room4 2 _ _ (by decide) (by decide)) (by omega) low (by omega) (by omega)
  obtain ⟨f7, m7⟩ := next_component (a := 21) (b := 22) h m6 inp off (pair 3 (8 * 0) (8 * 21) (by decide)) (pair 3 (8 * 1) (8 * 22) (by decide))
    (room4 3 _ _ (by decide) (by decide)) (by omega) low (by omega) (by omega)
  refine ⟨⟨fun z => ?_, fun z => ?_, f1, f2, f3, f4, f5, f6, f7⟩, m7⟩
  · change readPubkey s (s.readU64 (arr + 8 * 5) + 8) = _ at z
    rw [z] at c4; simp at c4
  · rw [e5.mpr z] at c6; exact absurd c6 (by decide)

/-! ### The record of a new release -/

/-- **A release record is created only at an address that holds nothing yet**, and never with the last sequence number. The state
    is the one in which `createRelease` begins, after the calls of the Verifier and the Wrapper; `cfg` is the config record that
    the context names. -/
theorem release_new {arr ctx cfg r : UInt64} {n : Nat} {s t : SvmState} (h : createRelease arr ctx s = .ok r t) (inp : Input s arr n)
    (four : 3 < n) (low : s.stackSp.toNat ≤ ctx.toNat) (off : ctx.toNat + 256 ≤ arr.toNat) (room : 224 ≤ s.stackSp.toNat)
    (at_ : s.readU64 (ctx + Ctx.config) = cfg) (above : s.stackSp.toNat ≤ cfg.toNat ∧ cfg.toNat + 1024 < 2 ^ 63) :
    Absent s (Acc s arr 3) ∧ s.readU64 (cfg + Cfg.nextSequence) ≠ 0xffffffffffffffff := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high := inp.high
  have ltop : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have nw : seedBlock.toNat = 184 := rfl
  have nl : (40 : UInt64).toNat = 40 := rfl
  have c16 : (ctx + Ctx.config).toNat = ctx.toNat + 16 := plus (by have : Ctx.config.toNat = 16 := rfl; omega)
  have small : Cfg.nextSequence.toNat ≤ 1000 := by decide
  have cn : (cfg + Cfg.nextSequence).toNat = cfg.toNat + Cfg.nextSequence.toNat := plus (by omega)
  have a24 : (arr + 8 * 3).toNat = arr.toNat + 24 := plus (by have : (8 * 3 : UInt64).toNat = 24 := rfl; omega)
  unfold createRelease at h
  obtain ⟨w, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨ew, sp1, m1⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by omega)
  obtain ⟨list, s2, al2, h⟩ := bind_ok.mp h
  have r1 := m1.room
  obtain ⟨el, sp2, m2⟩ := alloc_moved (top := s.stackSp.toNat) al2 (by decide) (by omega)
  have m := m1.trans m2
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [(load64_ok.mp h1).2] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, z2⟩ := load64_ok.mp h2
  rw [m.r64 (by omega) (by omega) (fun _ _ _ z => z), at_] at e2
  rw [z2, e2] at h
  obtain ⟨seq, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, z3⟩ := load64_ok.mp h3
  rw [m.r64 (by omega) (by omega) (fun _ _ _ z => z)] at e3
  rw [z3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := acc_ok.mp h4
  rw [m.r64 (by omega) (by omega) (fun _ _ _ z => z)] at e4
  rw [z4, e4] at h
  obtain ⟨_, s3, h5, h⟩ := bind_ok.mp h
  have m5 := seed_moved h5 (top := s.stackSp.toNat) (by omega) hi
  have w168 : (w + 168).toNat = w.toNat + 168 := plus (by have : (168 : UInt64).toNat = 168 := rfl; omega)
  obtain ⟨_, s4, h6, h⟩ := bind_ok.mp h
  have m6 : Moved s.stackSp.toNat 0 Nowhere s3 s4 := by
    rw [store64_ok.mp h6]; exact write64_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s5, h7, h⟩ := bind_ok.mp h
  have m7 := part_moved h7 (n := 184) (top := s.stackSp.toNat) (by decide) (by omega) hi
  obtain ⟨_, s6, h8, h⟩ := bind_ok.mp h
  have m8 := find_moved h8 (top := s.stackSp.toNat) (by omega) hi
  have all := (((m.trans m5).trans m6).trans m7).trans m8
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  rw [((pubkeyEq_ok_iff ..).mp h9).2] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  rw [(require_ok.mp h10).2] at h
  obtain ⟨_, _, h11, h⟩ := bind_ok.mp h
  obtain ⟨z11, e11⟩ := absent_ok h11
  rw [z11] at h
  obtain ⟨_, _, h12, h⟩ := bind_ok.mp h
  obtain ⟨c12, z12⟩ := require_ok.mp h12
  rw [z12] at h
  obtain ⟨_, _, h13, -⟩ := bind_ok.mp h
  have c13 := (require_ok.mp h13).1
  have gone := e11.mp c12
  have a3 := inp.acc 3 four
  constructor
  · unfold Absent at gone ⊢
    rwa [same_word all ltop a3 (by decide), same_key all ltop a3 (by decide)] at gone
  · rw [← e3]; simpa using c13

/-! ### An accepted proposal -/

theorem four_ok {p a b c d : UInt64} {u : Unit} {s t1 t2 t3 t4 : SvmState} {top : Nat} (h1 : storeU64 p 0 a s = .ok u t1)
    (h2 : storeU64 p 8 b t1 = .ok u t2) (h3 : storeU64 p 16 c t2 = .ok u t3) (h4 : storeU64 p 24 d t3 = .ok u t4)
    (w : p.toNat + 32 ≤ top) (hi : top < 2 ^ 63) :
    t4.readU64 (p + 8) = b ∧ t4.readU64 (p + 24) = d ∧ Moved top 0 Nowhere s t4 := by
  have at' (o : UInt64) (l : o.toNat ≤ 32) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have a8 := at' 8 (by decide); have a16 := at' 16 (by decide); have a24 := at' 24 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  rw [store64_ok, UInt64.add_zero] at h1
  rw [store64_ok] at h2 h3 h4
  subst h4; subst h3; subst h2; subst h1
  have x3 := wrote64 ((s.writeU64 p a).writeU64 (p + 8) b) (p := p + 16) (v := c) (by omega)
  have x4 := wrote64 (((s.writeU64 p a).writeU64 (p + 8) b).writeU64 (p + 16) c) (p := p + 24) (v := d) (by omega)
  refine ⟨?_, SvmState.readU64_writeU64_same .., ?_⟩
  · rw [x4.r64 (by omega) (by omega), x3.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · exact ((((write64_moved (top := top) (p := p) (by omega) (fun x _ _ _ => by omega)).trans
      (write64_moved (p := p + 8) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := p + 16) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := p + 24) (by omega) (fun x _ _ _ => by omega)))

/-- What an accepted proposal has shown, in the state in which `proposeRelease` began. -/
structure Proposal (s : SvmState) (arr data program count : UInt64) : Prop where
  by_ : ByOperator s (Acc s arr 0) (Acc s arr 2) program
  head : s.readU64 (data + Prop5.headVersion) = s.readU64 (Acc s arr 2 + 88 + Cfg.headVersion)
  alone : readPubkey s (Acc s arr 2 + 88 + Cfg.pendingRelease) = Pubkey.zero
  programs : Programs s arr program count
  time : (s.readU16 (data + Prop5.timeOffset)).toUInt64 + 8 ≤ (s.readU32 (data + Prop5.minSize)).toUInt64
  slot : (s.readU16 (data + Prop5.slotOffset)).toUInt64 + 8 ≤ (s.readU32 (data + Prop5.minSize)).toUInt64
  collateral : Collateral s arr

theorem Programs.back {s x : SvmState} {arr program count : UInt64} {n k : Nat} (p : Programs x arr program count)
    (m : Moved s.stackSp.toNat k Nowhere s x) (inp : Input s arr n) (few : 15 + 2 * count.toNat ≤ n)
    (key : readPubkey x program = readPubkey s program) : Programs s arr program count := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have low := inp.low
  have high := inp.high
  have ltop : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  have at_ (j : UInt64) (l : j.toNat < n) : Acc x arr j = Acc s arr j := by
    have e : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have q : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e]
    exact m.r64 (by omega) (by omega) fun _ _ _ z => z
  have five : (5 : UInt64).toNat < n := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 15 _) few)
  have same : readPubkey x (Acc x arr 5 + 8) = readPubkey s (Acc s arr 5 + 8) := by
    rw [at_ 5 five]; exact same_key m ltop (inp.acc 5 five) (by decide)
  have back (a b : UInt64) (la : a.toNat < n) (lb : b.toNat < n) (f : Frozen x (Acc x arr a) (Acc x arr b)) :
      Frozen s (Acc s arr a) (Acc s arr b) := by
    rw [at_ a la, at_ b lb] at f
    exact f.back m ltop (fun _ _ z => z) (inp.acc a la) (inp.acc b lb)
  have fixed (a : Nat) (l : a < 15) : a < n := by omega
  have more (i : UInt64) (a : Nat) (la : a ≤ 16 + 2 * i.toNat) (z : i < count) : a < n := by
    have := UInt64.lt_iff_toNat_lt.mp z; omega
  exact {
    other := by rw [← same, ← key]; exact p.other
    notCurve := by rw [← same]; exact p.notCurve
    wrapper := back 5 6 (fixed _ (by decide)) (fixed _ (by decide)) p.wrapper
    verifier := back 7 8 (fixed _ (by decide)) (fixed _ (by decide)) p.verifier
    feed := back 9 10 (fixed _ (by decide)) (fixed _ (by decide)) p.feed
    first := fun z => back 15 16 (more 0 _ (by decide) z) (more 0 _ (by decide) z) (p.first z)
    second := fun z => back 17 18 (more 1 _ (by decide) z) (more 1 _ (by decide) z) (p.second z)
    third := fun z => back 19 20 (more 2 _ (by decide) z) (more 2 _ (by decide) z) (p.third z)
    fourth := fun z => back 21 22 (more 3 _ (by decide) z) (more 3 _ (by decide) z) (p.fourth z) }

theorem Collateral.back {s x : SvmState} {arr : UInt64} {n k : Nat} (p : Collateral x arr)
    (m : Moved s.stackSp.toNat k Nowhere s x) (inp : Input s arr n) (few : 15 ≤ n) : Collateral s arr := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have low := inp.low
  have high := inp.high
  have ltop : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  have at_ (j : UInt64) (l : j.toNat < 15) : Acc x arr j = Acc s arr j := by
    have e : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have q : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e]
    exact m.r64 (by omega) (by omega) fun _ _ _ z => z
  have acc (j : UInt64) (l : j.toNat < 15) : Account (Acc s arr j) := inp.acc j (by omega)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p
  rw [at_ 11 (by decide), same_key m ltop (acc 11 (by decide)) (by decide)] at p1
  rw [at_ 12 (by decide), same_key m ltop (acc 12 (by decide)) (by decide)] at p2
  rw [at_ 13 (by decide), same_key m ltop (acc 13 (by decide)) (by decide)] at p3
  rw [at_ 13 (by decide), same_word m ltop (acc 13 (by decide)) (by decide)] at p4
  rw [at_ 13 (by decide), same_key m ltop (acc 13 (by decide)) (by decide)] at p5
  have a := acc 13 (by decide)
  have a1 := a.1; have a2 := a.2
  have e : (Acc s arr 13 + (88 + 108)).toNat = (Acc s arr 13).toNat + (88 + 108 : UInt64).toNat := acc_add a (by decide)
  rw [at_ 13 (by decide), UInt64.add_assoc, m.r8 (by omega) (fun z => z), ← UInt64.add_assoc] at p6
  exact ⟨p1, p2, p3, p4, p5, p6⟩

theorem offsets_ok {data : UInt64} {u : Unit} {s t : SvmState} (h : checkEvidenceOffsets data s = .ok u t) : t = s ∧
    (s.readU16 (data + Prop5.timeOffset)).toUInt64 + 8 ≤ (s.readU32 (data + Prop5.minSize)).toUInt64 ∧
    (s.readU16 (data + Prop5.slotOffset)).toUInt64 + 8 ≤ (s.readU32 (data + Prop5.minSize)).toUInt64 := by
  unfold checkEvidenceOffsets at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, z1⟩ := load32_ok.mp h1
  rw [z1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, z2⟩ := load16_ok.mp h2
  rw [z2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨c3, z3⟩ := require_ok.mp h3
  rw [z3] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, z4⟩ := load16_ok.mp h4
  rw [z4] at h
  obtain ⟨c5, z5⟩ := require_ok.mp h
  subst e1 e2 e4
  exact ⟨z5, of_decide_eq_true c3, of_decide_eq_true c5⟩

/-- **An accepted proposal was signed by the operator that the config names, while no other was pending. Every program in it was
    one that nobody can change any more, and its vault is a usable token account of the quote mint.** The two places in the
    evidence that hold a time and a slot lie within its smallest size. -/
theorem proposal_ok {arr data program count : UInt64} {n : Nat} {u : Unit} {s t : SvmState}
    (h : proposeRelease arr data program count s = .ok u t) (g : RegisterHandlers.Given s arr data program n 102)
    (few : 15 + 2 * count.toNat ≤ n) : Proposal s arr data program count := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have inp := g.input
  have room := g.room
  have low := inp.low
  have high := inp.high
  have ltop : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  obtain ⟨d1, d2, -⟩ := g.data
  obtain ⟨b1, b2, -⟩ := g.program
  have fixed (a : Nat) (l : a < 15) : a < n := by omega
  have at_ {k : Nat} {x : SvmState} (m : Moved s.stackSp.toNat k Nowhere s x) (j : UInt64) (l : j.toNat < 15) :
      x.readU64 (arr + 8 * j) = Acc s arr j := by
    have e : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have q : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e]
    exact m.r64 (by omega) (by omega) fun _ _ _ z => z
  have key {k : Nat} {x : SvmState} (m : Moved s.stackSp.toNat k Nowhere s x) : readPubkey x program = readPubkey s program :=
    m.key (by omega) (by omega) fun _ _ _ z => z
  have put (o : UInt64) (l : o.toNat ≤ 94) : (data + o).toNat = data.toNat + o.toNat := plus (by omega)
  unfold proposeRelease at h
  obtain ⟨ctx, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨ec, sp1, m1⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by have : Ctx.size.toNat = 256 := rfl; omega)
  have n256 : Ctx.size.toNat = 256 := rfl
  have r1 := m1.room
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, z2⟩ := acc_ok.mp h2
  rw [at_ m1 0 (by decide)] at e2
  rw [z2, e2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h3).2] at h
  obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
  rw [(payer_ok h4).1] at h
  obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h5).2] at h
  obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h6).1] at h
  obtain ⟨_, _, h7, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h7).2] at h
  obtain ⟨_, _, h8, h⟩ := bind_ok.mp h
  rw [(writableReq_ok h8).1] at h
  obtain ⟨_, _, h9, h⟩ := bind_ok.mp h
  rw [(acc_ok.mp h9).2] at h
  obtain ⟨_, _, h10, h⟩ := bind_ok.mp h
  rw [(system_ok h10).1] at h
  obtain ⟨_, _, h11, h⟩ := bind_ok.mp h
  obtain ⟨e11, z11⟩ := acc_ok.mp h11
  rw [at_ m1 2 (by decide)] at e11
  rw [z11, e11] at h
  obtain ⟨cfg, s2, h12, h⟩ := bind_ok.mp h
  have a0 := inp.acc 0 (fixed _ (by decide))
  have a2 := inp.acc 2 (fixed _ (by decide))
  obtain ⟨e12, by1, m12⟩ := operator_ok h12 a0 a2 (by omega) (Nat.le_trans m1.low ltop)
  have m2 := m1.trans (m12.weaken (m1.low) (Nat.le_refl _) fun _ _ z => z)
  rw [e12] at h
  obtain ⟨_, t1, g1, h⟩ := bind_ok.mp h
  obtain ⟨_, t2, g2, h⟩ := bind_ok.mp h
  obtain ⟨_, t3, g3, h⟩ := bind_ok.mp h
  obtain ⟨_, t4, g4, h⟩ := bind_ok.mp h
  obtain ⟨wp, wc, m4⟩ := four_ok g1 g2 g3 g4 (top := s.stackSp.toNat) (by omega) (by omega)
  have m := m2.trans m4
  have r2 := m.room
  have l2 : t4.stackSp.toNat ≤ ctx.toNat := by
    have := m12.low; have := m4.low; rw [sp1] at *; omega
  obtain ⟨_, _, h13, h⟩ := bind_ok.mp h
  obtain ⟨e13, z13⟩ := load64_ok.mp h13
  rw [z13] at h
  obtain ⟨_, _, h14, h⟩ := bind_ok.mp h
  obtain ⟨e14, z14⟩ := load64_ok.mp h14
  rw [z14] at h
  obtain ⟨_, _, h15, h⟩ := bind_ok.mp h
  obtain ⟨c15, z15⟩ := require_ok.mp h15
  rw [z15] at h
  obtain ⟨_, _, h16, h⟩ := bind_ok.mp h
  obtain ⟨z16, e16⟩ := zeroKey_ok h16
  rw [z16] at h
  obtain ⟨_, _, h17, h⟩ := bind_ok.mp h
  obtain ⟨c17, z17⟩ := require_ok.mp h17
  rw [z17] at h
  obtain ⟨_, _, h18, h⟩ := bind_ok.mp h
  rw [(load16_ok.mp h18).2] at h
  obtain ⟨_, _, h19, h⟩ := bind_ok.mp h
  rw [(require_ok.mp h19).2] at h
  obtain ⟨_, _, h20, h⟩ := bind_ok.mp h
  rw [(load16_ok.mp h20).2] at h
  obtain ⟨_, _, h21, h⟩ := bind_ok.mp h
  rw [(require_ok.mp h21).2] at h
  obtain ⟨_, t5, h22, h⟩ := bind_ok.mp h
  have inp4 : Input t4 arr n := by
    have all (j : UInt64) (l : j.toNat < n) : t4.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) := by
      have e : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
      have q : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e]
      exact m.r64 (by omega) (by omega) fun _ _ _ z => z
    exact ⟨Nat.le_trans m.low low, high, fun j l => by rw [all j l]; exact inp.acc j l,
      fun i j li lj => by rw [all i li, all j lj]; exact inp.apart i j li lj⟩
  have wc' : t4.readU64 (ctx + Ctx.count) = count := wc
  have wp' : t4.readU64 (ctx + Ctx.program) = program := wp
  obtain ⟨progs, m22⟩ := programs_ok h22 inp4 (by omega) l2 (by omega) (by rw [wc']; exact few)
  rw [wc', wp'] at progs
  have m5 : Moved s.stackSp.toNat _ Nowhere s t5 := m.trans (m22.weaken m.low (Nat.le_refl _) fun y q z => by have := z.2; omega)
  obtain ⟨_, _, h23, h⟩ := bind_ok.mp h
  obtain ⟨z23, time, slot⟩ := offsets_ok h23
  rw [z23] at h
  obtain ⟨_, _, h24, -⟩ := bind_ok.mp h
  have coll := (collateral_ok h24).1
  have half (o : UInt64) (l : o.toNat ≤ 94) : t5.readU16 (data + o) = s.readU16 (data + o) := by
    have := put o l; exact m5.r16 (by omega) (by omega) fun _ _ _ z => z
  have size : t5.readU32 (data + Prop5.minSize) = s.readU32 (data + Prop5.minSize) := by
    have := put Prop5.minSize (by decide); have : Prop5.minSize.toNat = 17 := rfl
    exact m5.r32 (by omega) (by omega) fun _ _ _ z => z
  rw [half _ (by decide), size] at time slot
  have headed := eq_of_beq c15
  rw [e13, e14, m.r64 (by have := put Prop5.headVersion (by decide); omega) (by have := put Prop5.headVersion (by decide); have : Prop5.headVersion.toNat = 1 := rfl; omega)
    (fun _ _ _ z => z), UInt64.add_assoc, same_word m ltop a2 (by decide), ← UInt64.add_assoc] at headed
  have none_ := e16.mp c17
  rw [UInt64.add_assoc, same_key m ltop a2 (by decide), ← UInt64.add_assoc] at none_
  refine ⟨⟨?_, ?_, ?_⟩, headed, none_, progs.back m inp few (key m), time, slot, coll.back m5 inp (by omega)⟩
  · have a01 := a0.1; have a02 := a0.2
    have e : (Acc s arr 0 + 1).toNat = (Acc s arr 0).toNat + (1 : UInt64).toNat := acc_add a0 (by decide)
    have q := by1.signed
    have one : (1 : UInt64).toNat = 1 := rfl
    rwa [m1.r8 (by change _ ≤ (Acc s arr 0 + 1).toNat; change ACC_MEM_LO.toNat ≤ (Acc s arr 0).toNat at a01; omega) (fun z => z)] at q
  · obtain ⟨q1, q2, q3⟩ := by1.record
    rw [same_key m1 ltop a2 (by decide), key m1] at q1
    rw [same_word m1 ltop a2 (by decide)] at q2 q3
    exact ⟨q1, q2, q3⟩
  · have q := by1.named
    rwa [same_key m1 ltop a0 (by decide), UInt64.add_assoc, same_key m1 ltop a2 (by decide), ← UInt64.add_assoc] at q

end PerpUpG0004.RegisterProposed
