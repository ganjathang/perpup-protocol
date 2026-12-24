/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a successful run of `reserveCurve` and of `commitGraduation` has checked, what it wrote and what it left alone.
  Every theorem is about the function that the program calls, for every state of the memory.
-/
import PerpUpG0003.RegisterSteps

namespace PerpUpG0003.RegisterHandlers

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0003.Register PerpUpG0003.RegisterSteps

/-! ### Where the input lies -/

/-- The account at position `i` of the account list `arr`, as the state `s` has it. -/
abbrev Acc (s : SvmState) (arr i : UInt64) : UInt64 := s.readU64 (arr + 8 * i)

/-- `len` bytes at `p` that are part of the input but of none of the first `n` accounts: the instruction data and the
    program id. -/
def Outside (s : SvmState) (arr : UInt64) (n : Nat) (p : UInt64) (len : Nat) : Prop :=
  s.stackSp.toNat ≤ p.toNat ∧ p.toNat + len < 2 ^ 63 ∧ ∀ i : UInt64, i.toNat < n → ∀ x, p.toNat ≤ x → x < p.toNat + len →
    ¬ ((Acc s arr i).toNat ≤ x ∧ x < (Acc s arr i).toNat + extent)

/-- What the entry point hands to a handler. `n` is the number of accounts and `len` the length of the data. -/
structure Given (s : SvmState) (arr data program : UInt64) (n len : Nat) : Prop where
  input : Input s arr n
  room : 4096 ≤ s.stackSp.toNat
  data : Outside s arr n data len
  program : Outside s arr n program 32

/-- The addresses from `o` on, `n` of them, in the account at `a`. -/
abbrev In (a : UInt64) (o n x : Nat) : Prop := a.toNat + o ≤ x ∧ x < a.toNat + o + n

/-! ### Keys that are copied -/

theorem copy_ok {d src : UInt64} {x : Unit} {s t : SvmState} (h : pubkeyCopy d src s = .ok x t) (wd : d.toNat + 32 < 2 ^ 64)
    (ws : src.toNat + 32 < 2 ^ 64) (apart : src.toNat + 32 ≤ d.toNat ∨ d.toNat + 32 ≤ src.toNat) :
    readPubkey t d = readPubkey s src ∧ Wrote d.toNat 32 s t ∧ t.cpiHandler = s.cpiHandler ∧ t.slot = s.slot := by
  have at' (p o : UInt64) (l : o.toNat ≤ 24) (w : p.toNat + 32 < 2 ^ 64) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have d8 : (d + 8).toNat = d.toNat + 8 := at' d 8 (by decide) wd
  have d16 : (d + 16).toNat = d.toNat + 16 := at' d 16 (by decide) wd
  have d24 : (d + 24).toNat = d.toNat + 24 := at' d 24 (by decide) wd
  have s8 : (src + 8).toNat = src.toNat + 8 := at' src 8 (by decide) ws
  have s16 : (src + 16).toNat = src.toNat + 16 := at' src 16 (by decide) ws
  have s24 : (src + 24).toNat = src.toNat + 24 := at' src 24 (by decide) ws
  steps [pubkeyCopy] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, rfl, _, _, ⟨rfl, rfl⟩, _, rfl, _, _, ⟨rfl, rfl⟩, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩ := h
  have x1 := wrote64 s (p := d) (v := s.readU64 src) (by omega)
  have r8 : (s.writeU64 d (s.readU64 src)).readU64 (src + 8) = s.readU64 (src + 8) := x1.r64 (by omega) (by omega)
  rw [r8]
  have x2 := wrote64 (s.writeU64 d (s.readU64 src)) (p := d + 8) (v := s.readU64 (src + 8)) (by omega)
  have r16 : ((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))).readU64 (src + 16) = s.readU64 (src + 16) :=
    (x2.r64 (by omega) (by omega)).trans (x1.r64 (by omega) (by omega))
  rw [r16]
  have x3 := wrote64 ((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))) (p := d + 16) (v := s.readU64 (src + 16)) (by omega)
  have r24 : (((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))).writeU64 (d + 16) (s.readU64 (src + 16))).readU64 (src + 24) =
      s.readU64 (src + 24) :=
    (x3.r64 (by omega) (by omega)).trans ((x2.r64 (by omega) (by omega)).trans (x1.r64 (by omega) (by omega)))
  rw [r24]
  have x4 := wrote64 (((s.writeU64 d (s.readU64 src)).writeU64 (d + 8) (s.readU64 (src + 8))).writeU64 (d + 16) (s.readU64 (src + 16)))
    (p := d + 24) (v := s.readU64 (src + 24)) (by omega)
  refine ⟨?_, (((x1.wide (Nat.le_refl _) (n := 32) (by omega)).also (x2.wide (by omega) (by omega))).also (x3.wide (by omega) (by omega))).also
    (x4.wide (by omega) (by omega)), rfl, rfl⟩
  simp only [readPubkey, Pubkey.mk.injEq]
  refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
  · rw [x4.r64 (by omega) (by omega), x3.r64 (by omega) (by omega), x2.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [x4.r64 (by omega) (by omega), x3.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [x4.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]

theorem key_wrote {a n : Nat} {s t : SvmState} (w : Wrote a n s t) {p : UInt64} (h : p.toNat + 32 ≤ a ∨ a + n ≤ p.toNat)
    (k : p.toNat + 32 ≤ 2 ^ 64) : readPubkey t p = readPubkey s p := key_same k (fun x _ _ => w.mem x (by omega))

/-! ### The creation of an account -/

theorem allocate_moved {system payer target size seeds : UInt64} {s t : SvmState} {u : Unit} {top : Nat}
    (h : allocateSigned system target size seeds s = .ok u t) (p : Parties s payer target system)
    (leaves : SystemLeaves s payer target) (room : 128 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    Moved top 128 (Header payer.toNat target.toNat) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold allocateSigned at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by simp; omega)
  have n : (128 : UInt64).toNat = 128 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 127) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have b56 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
  have b112 : (b + 112).toNat = b.toNat + 112 := ad 112 (by decide)
  have b116 : (b + 116).toNat = b.toNat + 116 := ad 116 (by decide)
  obtain ⟨_, s1, d1, h⟩ := bind_ok.mp h
  obtain ⟨-, w1⟩ := entry_ok d1 (by omega)
  have m1 : Moved s.stackSp.toNat 0 Nowhere s0 s1 := moved_of_wrote w1 (handler_ok d1) (meta_clock d1) (fun x _ _ _ => by omega)
  obtain ⟨_, s2, d2, h⟩ := bind_ok.mp h
  obtain ⟨i2, w2⟩ := info_ok d2 (by omega)
  have m2 : Moved s.stackSp.toNat 0 Nowhere s1 s2 := moved_of_wrote w2 (handler_ok d2) (info_clock d2) (fun x _ _ _ => by omega)
  obtain ⟨_, s3, d3, h⟩ := bind_ok.mp h
  have m3 : Moved s.stackSp.toNat 0 Nowhere s2 s3 := by
    rw [store32_ok.mp d3]; exact write32_moved (by rw [b112]; omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s4, d4, h⟩ := bind_ok.mp h
  have q : b + 112 + 4 = b + 116 := by rw [UInt64.add_assoc]; rfl
  have m4 : Moved s.stackSp.toNat 0 Nowhere s3 s4 := by
    have d4' : s4 = s3.writeU64 (b + 116) size := by
      have := store64_ok.mp d4
      rw [this]
    rw [d4']; exact write64_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s5, d5, h⟩ := bind_ok.mp h
  obtain ⟨hd, w5⟩ := head_ok d5 (by omega)
  have m5 : Moved s.stackSp.toNat 0 Nowhere s4 s5 := moved_of_wrote w5 (handler_ok d5) (head_clock d5) (fun x _ _ _ => by omega)
  obtain ⟨rc, s6, call, h⟩ := bind_ok.mp h
  obtain ⟨z, rfl⟩ := require_ok.mp h
  have all := ((((m0.trans m1).trans m2).trans m3).trans m4).trans m5
  have p5 : Parties s5 payer target system := p.after (all.quiet (A := Header payer.toNat target.toNat)) (by omega)
  have b64 : (b + 56 + 8).toNat = b.toNat + 64 := by rw [plus (by rw [b56]; simp; omega), b56]; rfl
  have l1 : s5.readU64 (b + 56 + 8) = target + 72 := by
    refine (w5.r64 (by omega) (by omega)).trans ?_
    have w4 : Wrote (b.toNat + 112) 12 s2 s4 := by
      have a3 : Wrote (b.toNat + 112) 12 s2 s3 := by
        rw [store32_ok.mp d3]; exact (wrote32 s2 (by rw [b112]; omega)).wide (by omega) (by omega)
      have d4' : s4 = s3.writeU64 (b + 116) size := by
        have := store64_ok.mp d4
        rw [this]
      have a4 : Wrote (b.toNat + 112) 12 s3 s4 := by
        rw [d4']; exact (wrote64 s3 (by omega)).wide (by omega) (by omega)
      exact a3.also a4
    exact (w4.r64 (by omega) (by omega)).trans i2
  have sent : Moved s.stackSp.toNat 0 (Header payer.toNat target.toNat) s5 t := by
    refine sys_moved call z ?_ (leaves.of all.handler) (fun info m => ?_)
    · rw [hd.1]; exact p5.key
    · obtain ⟨a, c⟩ := info_at info m
      exact ⟨Or.inr (c.trans l1), by rw [a, b56]; omega⟩
  exact ((all.quiet).trans sent).weaken sp (by omega) (fun _ _ h => h)

theorem assign_moved {system payer target owner seeds : UInt64} {s t : SvmState} {u : Unit} {top : Nat}
    (h : assignSigned system target owner seeds s = .ok u t) (p : Parties s payer target system)
    (leaves : SystemLeaves s payer target) (room : 152 ≤ s.stackSp.toNat) (own : s.stackSp.toNat ≤ owner.toNat ∧ owner.toNat < 2 ^ 63)
    (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    Moved top 152 (Header payer.toNat target.toNat) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold assignSigned at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by simp; omega)
  have n : (152 : UInt64).toNat = 152 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 151) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have b56 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
  have b112 : (b + 112).toNat = b.toNat + 112 := ad 112 (by decide)
  have b116 : (b + 116).toNat = b.toNat + 116 := ad 116 (by decide)
  obtain ⟨_, s1, d1, h⟩ := bind_ok.mp h
  obtain ⟨-, w1⟩ := entry_ok d1 (by omega)
  have m1 : Moved s.stackSp.toNat 0 Nowhere s0 s1 := moved_of_wrote w1 (handler_ok d1) (meta_clock d1) (fun x _ _ _ => by omega)
  obtain ⟨_, s2, d2, h⟩ := bind_ok.mp h
  obtain ⟨i2, w2⟩ := info_ok d2 (by omega)
  have m2 : Moved s.stackSp.toNat 0 Nowhere s1 s2 := moved_of_wrote w2 (handler_ok d2) (info_clock d2) (fun x _ _ _ => by omega)
  obtain ⟨_, s3, d3, h⟩ := bind_ok.mp h
  have a3 : Wrote (b.toNat + 112) 36 s2 s3 := by
    rw [store32_ok.mp d3]; exact (wrote32 s2 (by rw [b112]; omega)).wide (by omega) (by omega)
  have m3 : Moved s.stackSp.toNat 0 Nowhere s2 s3 := by
    rw [store32_ok.mp d3]; exact write32_moved (by rw [b112]; omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s4, d4, h⟩ := bind_ok.mp h
  have q : b + 112 + 4 = b + 116 := by rw [UInt64.add_assoc]; rfl
  replace d4 : pubkeyCopy (b + 116) owner s3 = .ok _ s4 := d4
  obtain ⟨-, w4, k4, c4⟩ := copy_ok d4 (by omega) (by omega) (by omega)
  have m4 : Moved s.stackSp.toNat 0 Nowhere s3 s4 := moved_of_wrote w4 k4 c4 (fun x _ _ _ => by omega)
  obtain ⟨_, s5, d5, h⟩ := bind_ok.mp h
  obtain ⟨hd, w5⟩ := head_ok d5 (by omega)
  have m5 : Moved s.stackSp.toNat 0 Nowhere s4 s5 := moved_of_wrote w5 (handler_ok d5) (head_clock d5) (fun x _ _ _ => by omega)
  obtain ⟨rc, s6, call, h⟩ := bind_ok.mp h
  obtain ⟨z, rfl⟩ := require_ok.mp h
  have all := ((((m0.trans m1).trans m2).trans m3).trans m4).trans m5
  have p5 : Parties s5 payer target system := p.after (all.quiet (A := Header payer.toNat target.toNat)) (by omega)
  have b64 : (b + 56 + 8).toNat = b.toNat + 64 := by rw [plus (by rw [b56]; simp; omega), b56]; rfl
  have l1 : s5.readU64 (b + 56 + 8) = target + 72 :=
    (w5.r64 (by omega) (by omega)).trans ((w4.r64 (by omega) (by omega)).trans ((a3.r64 (by omega) (by omega)).trans i2))
  have sent : Moved s.stackSp.toNat 0 (Header payer.toNat target.toNat) s5 t := by
    refine sys_moved call z ?_ (leaves.of all.handler) (fun info m => ?_)
    · rw [hd.1]; exact p5.key
    · obtain ⟨a, c⟩ := info_at info m
      exact ⟨Or.inr (c.trans l1), by rw [a, b56]; omega⟩
  exact ((all.quiet).trans sent).weaken sp (by omega) (fun _ _ h => h)

theorem fund_moved {payer target system fund : UInt64} {s t : SvmState} {u : Unit} {top : Nat}
    (h : fundAddress payer target system fund s = .ok u t) (p : Parties s payer target system)
    (leaves : SystemLeaves s payer target) (room : 200 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    Moved top 200 (Header payer.toNat target.toNat) s t := by
  unfold fundAddress at h
  obtain ⟨held, x, h1, h⟩ := bind_ok.mp h
  have x1 : x = s := by
    unfold AccountView.lamports at h1
    exact (raw64_ok.mp h1).2
  rw [x1] at h
  obtain ⟨_, x2, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, x3⟩ := require_ok.mp h2
  rw [x3] at h
  split at h
  · exact transfer_moved h p leaves room sp hi
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact (Moved.refl _).weaken (Nat.le_refl _) (Nat.zero_le _) (fun _ _ h => h)

/-- **A creation** changes nothing above the caller's stack but the headers of the new account and of the payer. -/
theorem create_moved {list fund size payer target system program : UInt64} {s t : SvmState} {u : Unit} {top : Nat}
    (h : create list fund size s = .ok u t) (p : Parties s payer target system)
    (w0 : s.readU64 list = payer) (w1 : s.readU64 (list + 8) = target) (w2 : s.readU64 (list + 16) = system)
    (w3 : s.readU64 (list + 24) = program) (leaves : SystemLeaves s payer target) (room : 600 ≤ s.stackSp.toNat)
    (low : s.stackSp.toNat ≤ list.toNat) (high : list.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (own : s.stackSp.toNat ≤ program.toNat ∧ program.toNat < 2 ^ 63) (sp : s.stackSp.toNat ≤ top) (_below : top ≤ ACC_MEM_LO.toNat) :
    Moved top 600 (Header payer.toNat target.toNat) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold create at h
  obtain ⟨v1, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  rw [w1] at e1; rw [e1] at h
  obtain ⟨v2, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2] at h
  rw [w2] at e2; rw [e2] at h
  obtain ⟨v3, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨-, x3⟩ := load64_ok.mp h3
  rw [x3] at h
  obtain ⟨v4, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨e4, x4⟩ := load64_ok.mp h4
  rw [x4] at h
  rw [UInt64.add_zero, w0] at e4; rw [e4] at h
  obtain ⟨_, f, hf, h⟩ := bind_ok.mp h
  have mf := fund_moved (top := s.stackSp.toNat) hf p leaves (by omega) (Nat.le_refl _) (by omega)
  obtain ⟨_, g, hg, h⟩ := bind_ok.mp h
  have fl := mf.low; have fr := mf.room
  have mg := allocate_moved (top := s.stackSp.toNat) hg (p.after mf (by omega)) (leaves.of mf.handler) (by omega) fl (by omega)
  obtain ⟨v5, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨e5, x5⟩ := load64_ok.mp h5
  rw [x5] at h
  have m2 := mf.trans mg
  have l24 : (list + 24).toNat = list.toNat + 24 := plus (by simp; omega)
  have kept : g.readU64 (list + 24) = program :=
    (m2.r64 (by omega) (by omega) (fun x a b n => by
      have t1 := p.atarget.1; have q1 := p.apayer.1
      unfold Header at n; omega)).trans w3
  rw [kept] at e5; rw [e5] at h
  have gl := m2.low; have gr := m2.room
  have ma := assign_moved (top := s.stackSp.toNat) h (p.after m2 (by omega)) (leaves.of m2.handler) (by omega)
    ⟨by omega, own.2⟩ gl (by omega)
  exact (m2.trans ma).weaken sp (by omega) (fun _ _ h => h)

/-! ### Records -/

theorem config_ok {a program d : UInt64} {s t : SvmState} {top : Nat} (h : configRecord a program s = .ok d t)
    (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) :
    d = a + 88 ∧ IsRecord s a program configSize configMagic ∧ Moved top 168 Nowhere s t := by
  unfold configRecord at h
  obtain ⟨d0, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨x1, ed, rec⟩ := record_ok h1
  rw [x1, ed] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, x2⟩ := load8_ok.mp h2
  rw [x2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m := seedDiff_moved h3 room sp hi
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, x4⟩ := require_ok.mp h4
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  rw [eb, x4]
  exact ⟨ea, rec, m⟩

theorem release_ok {a program d : UInt64} {s t : SvmState} {top : Nat} (h : releaseRecord a program s = .ok d t)
    (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) :
    d = a + 88 ∧ IsRecord s a program releaseSize releaseMagic ∧ Moved top 168 Nowhere s t := by
  unfold releaseRecord at h
  obtain ⟨d0, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨x1, ed, rec⟩ := record_ok h1
  rw [x1, ed] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, x2⟩ := load8_ok.mp h2
  rw [x2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m := seedDiff_moved h3 room sp hi
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, x4⟩ := require_ok.mp h4
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  rw [eb, x4]
  exact ⟨ea, rec, m⟩

theorem slot_ok {a program d : UInt64} {s t : SvmState} {top : Nat} (h : slotRecord a program s = .ok d t)
    (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) :
    d = a + 88 ∧ IsRecord s a program slotSize slotMagic ∧ Moved top 168 Nowhere s t := by
  unfold slotRecord at h
  obtain ⟨d0, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨x1, ed, rec⟩ := record_ok h1
  rw [x1, ed] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, x2⟩ := load8_ok.mp h2
  rw [x2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m := seedDiff_moved h3 room sp hi
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, x4⟩ := require_ok.mp h4
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  rw [eb, x4]
  exact ⟨ea, rec, m⟩

/-- A word of an account, from the data on. -/
theorem acc_add {a o : UInt64} (ha : Account a) (l : o.toNat ≤ 20000) : (a + o).toNat = a.toNat + o.toNat := by
  have := ha.2
  exact plus (by omega)

theorem slotMint_ok {a mint program d : UInt64} {s t : SvmState} {top : Nat} (h : slotOfMint a mint program s = .ok d t)
    (ha : Account a) (hm : top ≤ mint.toNat ∧ mint.toNat < 2 ^ 63)
    (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    d = a + 88 ∧ IsRecord s a program slotSize slotMagic ∧ readPubkey s (a + 88 + 16) = readPubkey s mint ∧ Moved top 168 Nowhere s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold slotOfMint at h
  obtain ⟨d0, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ed, rec, m⟩ := slot_ok h1 room sp (by omega)
  rw [ed] at h
  obtain ⟨c, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ec, x2⟩ := (pubkeyEq_ok_iff ..).mp h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨hc, x3⟩ := require_ok.mp h3
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  have a1 := ha.1; have a2 := ha.2
  have q : a + 88 + Slot.mint = a + 104 := by rw [UInt64.add_assoc]; rfl
  have q' : a + 88 + 16 = a + 104 := by rw [UInt64.add_assoc]; rfl
  have e104 : (a + 104).toNat = a.toNat + 104 := acc_add ha (by decide)
  rw [ec, decide_eq_true_eq, q] at hc
  have k1 := m.key (p := a + 104) (by omega) (by omega) (fun _ _ _ z => z)
  have k2 := m.key (p := mint) hm.1 (by omega) (fun _ _ _ z => z)
  rw [eb, x3, x2, q']
  exact ⟨ea, rec, by rw [← k1, ← k2]; exact hc, m⟩

/-- The config of a platform with a head. -/
theorem active_ok {a program d : UInt64} {s t : SvmState} {top : Nat} (h : activeConfig a program s = .ok d t)
    (ha : Account a) (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    d = a + 88 ∧ IsRecord s a program configSize configMagic ∧ readPubkey s (a + 88 + 88) ≠ Pubkey.zero ∧ Moved top 168 Nowhere s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold activeConfig at h
  obtain ⟨d0, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ed, rec, m⟩ := config_ok h1 room sp (by omega)
  rw [ed] at h
  obtain ⟨z, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨x2, ez⟩ := zeroKey_ok h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨hc, x3⟩ := require_ok.mp h3
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  have a1 := ha.1
  have q : a + 88 + Cfg.head = a + 176 := by rw [UInt64.add_assoc]; rfl
  have q' : a + 88 + 88 = a + 176 := by rw [UInt64.add_assoc]; rfl
  have e176 : (a + 176).toNat = a.toNat + 176 := acc_add ha (by decide)
  have k := m.key (p := a + 176) (by omega) (by have := ha.2; omega) (fun _ _ _ z => z)
  rw [eb, x3, x2]
  refine ⟨ea, rec, ?_, m⟩
  rw [q'] ; intro c
  rw [q] at ez
  have : z = true := ez.mpr (k.trans c)
  simp [this] at hc

/-- The signer flag of the curve is set. That its address is the one of mint and epoch is checked by the program with a
    hash; nothing about the hash is used here. -/
theorem curve_ok {curve data : UInt64} {u : Unit} {s t : SvmState} {top : Nat} (h : curveSigner curve data s = .ok u t)
    (room : 200 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) :
    s.readU8 (curve + 1) ≠ 0 ∧ Moved top 200 Nowhere s t := by
  unfold curveSigner at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨eb, x1⟩ := signer_ok.mp h1
  rw [x1] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨hc, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨owner, s3, al, h⟩ := bind_ok.mp h
  obtain ⟨e, sp3, m0⟩ := alloc_moved (top := top) al (by decide) (by simp; omega)
  have n : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  have o8 : (owner + 8).toNat = owner.toNat + 8 := plus (by simp; omega)
  have o16 : (owner + 16).toNat = owner.toNat + 16 := plus (by simp; omega)
  have o24 : (owner + 24).toNat = owner.toNat + 24 := plus (by simp; omega)
  have m4 : Moved top 0 Nowhere s3 s4 := by
    steps [storeKeyWords] at h4
    obtain ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩ := h4
    exact (((write64_moved (top := top) (p := owner) (by omega) (fun x _ _ _ => by omega)).trans
      (write64_moved (p := owner + 8) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := owner + 16) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := owner + 24) (by omega) (fun x _ _ _ => by omega))
  obtain ⟨_, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨-, x5⟩ := load8_ok.mp h5
  rw [x5] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨-, x6⟩ := load16_ok.mp h6
  rw [x6] at h
  obtain ⟨diff, s7, h7, h⟩ := bind_ok.mp h
  have l4 := m4.low; have r4 := m4.room
  have l3 : s3.stackSp.toNat = owner.toNat := by rw [sp3]
  have m7 := epochDiff_moved (top := top) h7 (by omega) (by omega) hi
  obtain ⟨-, x7⟩ := require_ok.mp h
  refine ⟨?_, ?_⟩
  · rw [eb] at hc; simpa using hc
  · rw [x7]
    exact ((m0.trans m4).trans m7).weaken (Nat.le_refl _) (by omega) (fun _ _ h => h)

/-! ### The seeds of an address and the search for it -/

theorem seed_moved {p : UInt64} {tag : UInt32} {u : Unit} {s t : SvmState} {top : Nat} (h : seedTag p tag s = .ok u t)
    (w : p.toNat + 184 ≤ top) (hi : top < 2 ^ 63) : Moved top 0 Nowhere s t := by
  unfold seedTag at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
  have m1 : Moved top 0 Nowhere s s1 := by
    rw [store32_ok.mp h1, UInt64.add_zero]; exact write32_moved (by omega) (fun x _ _ _ => by omega)
  exact m1.trans (part_moved h (n := 184) (by decide) w hi)

theorem find_moved {p n program err : UInt64} {u : Unit} {s t : SvmState} {top : Nat} (h : findSeeds p n program err s = .ok u t)
    (w : p.toNat + 184 ≤ top) (hi : top < 2 ^ 63) : Moved top 0 Nowhere s t := by
  unfold findSeeds at h
  obtain ⟨rc, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, x⟩ := require_ok.mp h
  have wr : Wrote p.toNat 168 s s1 := find_wrote h1 (by decide) (by omega)
  have k : s1.cpiHandler = s.cpiHandler := handler_ok h1
  have c := find_clock h1
  rw [x]
  exact moved_of_wrote wr k c (fun x _ _ _ => by omega)

theorem signer_moved {p n q : UInt64} {bump : UInt8} {s t : SvmState} {top : Nat} (h : signerFor p n bump s = .ok q t)
    (l : n.toNat ≤ 4) (w : p.toNat + 184 ≤ top) (hi : top < 2 ^ 63) : q = p + 112 ∧ Moved top 0 Nowhere s t := by
  have at' (o : UInt64) (l : o.toNat ≤ 120) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have a4 := at' 4 (by decide); have a112 := at' 112 (by decide); have a120 := at' 120 (by decide)
  have n4 : (4 : UInt64).toNat = 4 := rfl
  have n112 : (112 : UInt64).toNat = 112 := rfl
  have n120 : (120 : UInt64).toNat = 120 := rfl
  unfold signerFor at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
  have m1 : Moved top 0 Nowhere s s1 := by
    rw [store8_ok.mp h1]; exact write8_moved (Or.inl (by omega))
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  have m2 := part_moved h2 (n := 184) (by simp; omega) w hi
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m3 : Moved top 0 Nowhere s2 s3 := by
    rw [store64_ok.mp h3]; exact write64_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  have m4 : Moved top 0 Nowhere s3 s4 := by
    rw [store64_ok.mp h4]; exact write64_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨ea, eb⟩ := pure_ok.mp h
  rw [eb]
  exact ⟨ea, ((m1.trans m2).trans m3).trans m4⟩

/-- The five words that describe a creation. -/
theorem list_ok {list a b c d e : UInt64} {s t1 t2 t3 t4 t5 : SvmState} {u : Unit} {top : Nat}
    (h1 : storeU64 list 0 a s = .ok u t1) (h2 : storeU64 list 8 b t1 = .ok u t2) (h3 : storeU64 list 16 c t2 = .ok u t3)
    (h4 : storeU64 list 24 d t3 = .ok u t4) (h5 : storeU64 list 32 e t4 = .ok u t5) (w : list.toNat + 40 ≤ top) (hi : top < 2 ^ 63) :
    t5.readU64 list = a ∧ t5.readU64 (list + 8) = b ∧ t5.readU64 (list + 16) = c ∧ t5.readU64 (list + 24) = d ∧ Moved top 0 Nowhere s t5 := by
  have at' (o : UInt64) (l : o.toNat ≤ 32) : (list + o).toNat = list.toNat + o.toNat := plus (by omega)
  have a8 := at' 8 (by decide); have a16 := at' 16 (by decide); have a24 := at' 24 (by decide); have a32 := at' 32 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  rw [store64_ok, UInt64.add_zero] at h1
  rw [store64_ok] at h2 h3 h4 h5
  subst h5; subst h4; subst h3; subst h2; subst h1
  have x2 := wrote64 (s.writeU64 list a) (p := list + 8) (v := b) (by omega)
  have x3 := wrote64 ((s.writeU64 list a).writeU64 (list + 8) b) (p := list + 16) (v := c) (by omega)
  have x4 := wrote64 (((s.writeU64 list a).writeU64 (list + 8) b).writeU64 (list + 16) c) (p := list + 24) (v := d) (by omega)
  have x5 := wrote64 ((((s.writeU64 list a).writeU64 (list + 8) b).writeU64 (list + 16) c).writeU64 (list + 24) d) (p := list + 32) (v := e) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [x5.r64 (by omega) (by omega), x4.r64 (by omega) (by omega), x3.r64 (by omega) (by omega), x2.r64 (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  · rw [x5.r64 (by omega) (by omega), x4.r64 (by omega) (by omega), x3.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [x5.r64 (by omega) (by omega), x4.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [x5.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · exact (((((write64_moved (top := top) (p := list) (by omega) (fun x _ _ _ => by omega)).trans
      (write64_moved (p := list + 8) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := list + 16) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := list + 24) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := list + 32) (by omega) (fun x _ _ _ => by omega)))

/-! ### What a handler may write -/

/-- Every address in `A` lies in one of the accounts of the instruction. -/
def Within (s : SvmState) (arr : UInt64) (n : Nat) (A : Nat → Prop) : Prop :=
  ∀ x, A x → ∃ i : UInt64, i.toNat < n ∧ (Acc s arr i).toNat ≤ x ∧ x < (Acc s arr i).toNat + extent

section
variable {s t : SvmState} {arr data program : UInt64} {n len k : Nat} {A : Nat → Prop}

theorem account_of (e : Given s arr data program n len) (i : UInt64) (l : i.toNat < n) : Account (Acc s arr i) := e.input.acc i l

theorem acc_of (e : Given s arr data program n len) (m : Moved s.stackSp.toNat k A s t) (w : Within s arr n A) (i : UInt64) (l : i.toNat < n) :
    Acc t arr i = Acc s arr i := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a := e.input.low; have b := e.input.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  refine read64_same (by omega) (fun x h1 h2 => m.mem x (by omega) (fun z => ?_))
  obtain ⟨j, hj, h3, -⟩ := w _ z
  have := (account_of e j hj).1
  omega

/-- Bytes of the data or of the program id. -/
theorem out_of {p : UInt64} {plen : Nat} (o : Outside s arr n p plen) (w : Within s arr n A) (x : Nat) (h1 : p.toNat ≤ x) (h2 : x < p.toNat + plen) : ¬ A x := by
  intro z
  obtain ⟨j, hj, h3, h4⟩ := w _ z
  exact o.2.2 j hj x h1 h2 ⟨h3, h4⟩

theorem apart_of (e : Given s arr data program n len) {i j : UInt64} (li : i.toNat < n) (lj : j.toNat < n) (d : Acc s arr i ≠ Acc s arr j) :
    (Acc s arr i).toNat + extent ≤ (Acc s arr j).toNat ∨ (Acc s arr j).toNat + extent ≤ (Acc s arr i).toNat :=
  (e.input.apart i j li lj).resolve_left d

/-- The handler's state after steps that write into its accounts still has the input of the entry point. -/
theorem entry_of (e : Given s arr data program n len) (m : Moved s.stackSp.toNat k A s t) (w : Within s arr n A) (room : 4096 ≤ t.stackSp.toNat)
    (lower : t.stackSp.toNat ≤ s.stackSp.toNat) : Given t arr data program n len := by
  have acc := acc_of e m w
  have out {p : UInt64} {plen : Nat} (o : Outside s arr n p plen) : Outside t arr n p plen :=
    ⟨Nat.le_trans lower o.1, o.2.1, fun i l x a b => by rw [acc i l]; exact o.2.2 i l x a b⟩
  refine ⟨⟨Nat.le_trans lower e.input.low, e.input.high,
    fun i l => by rw [show t.readU64 (arr + 8 * i) = Acc t arr i from rfl, acc i l]; exact e.input.acc i l, fun i j li lj => ?_⟩,
    room, out e.data, out e.program⟩
  rw [show t.readU64 (arr + 8 * i) = Acc t arr i from rfl, show t.readU64 (arr + 8 * j) = Acc t arr j from rfl, acc i li, acc j lj]
  exact e.input.apart i j li lj
end

theorem in_account {a : UInt64} {o m x : Nat} (h : In a o m x) (l : o + m ≤ extent) : a.toNat ≤ x ∧ x < a.toNat + extent := by
  unfold In at h; omega

theorem header_account {p t : UInt64} {x : Nat} (h : Header p.toNat t.toNat x) :
    (p.toNat ≤ x ∧ x < p.toNat + extent) ∨ (t.toNat ≤ x ∧ x < t.toNat + extent) := by
  unfold Header at h; simp only [extent]; omega

/-! ### ReserveCurve: a new slot -/

/-- What `newSlot` writes: magic and bump, the mint, and the headers of the new account and of its payer. -/
def NewSet (payer slot : UInt64) (x : Nat) : Prop := In slot 88 9 x ∨ In slot 104 32 x ∨ Header payer.toNat slot.toNat x

theorem newSlot_ok {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : newSlot arr data program s = .ok u t)
    (e : Given s arr data program 6 44) (sys : readPubkey s (Acc s arr 4 + 8) = Pubkey.zero)
    (leaves : SystemLeaves s (Acc s arr 1) (Acc s arr 3)) :
    s.readU16 (data + 33) = 0 ∧ readPubkey s (Acc s arr 5 + 8) = Pubkey.zero ∧
      Moved s.stackSp.toNat 1000 (NewSet (Acc s arr 1) (Acc s arr 3)) s t ∧
      t.readU64 (Acc s arr 3 + 88) = slotMagic ∧ readPubkey t (Acc s arr 3 + 104) = readPubkey s (data + 1) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have room := e.room
  have arrlo := e.input.low; have arrhi := e.input.high
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have data1 : (data + 1).toNat = data.toNat + 1 := by have := e.data.2.1; exact plus (by simp; omega)
  have data33 : (data + 33).toNat = data.toNat + 33 := by have := e.data.2.1; exact plus (by simp; omega)
  have data36 : (data + 36).toNat = data.toNat + 36 := by have := e.data.2.1; exact plus (by simp; omega)
  unfold newSlot at h
  obtain ⟨w, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨ew, sp1, m1⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by simp [seedBlock]; omega)
  have nw : seedBlock.toNat = 184 := rfl
  obtain ⟨list, s2, al2, h⟩ := bind_ok.mp h
  have l1 := m1.low; have r1 := m1.room
  obtain ⟨el, sp2, m2⟩ := alloc_moved (top := s.stackSp.toNat) al2 (by decide) (by simp; omega)
  have nl : (40 : UInt64).toNat = 40 := rfl
  have q1 : s1.stackSp.toNat = w.toNat := by rw [sp1]
  have q2 : s2.stackSp.toNat = list.toNat := by rw [sp2]
  obtain ⟨slot, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨es, x3⟩ := acc_ok.mp h3
  rw [x3] at h
  have m02 := (m1.trans m2)
  have within0 : Within s arr 6 Nowhere := fun _ z => z.elim
  have acc2 := acc_of e m02 within0
  have eslot : slot = Acc s arr 3 := by rw [es]; exact acc2 3 (by decide)
  have aslot := account_of e 3 (by decide)
  have apayer := account_of e 1 (by decide)
  have asys := account_of e 4 (by decide)
  have aprev := account_of e 5 (by decide)
  rw [← eslot] at aslot
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  have m4 := seed_moved h4 (top := s.stackSp.toNat) (by omega) hi
  obtain ⟨_, s5, h5, h⟩ := bind_ok.mp h
  have m5 := part_moved h5 (n := 184) (top := s.stackSp.toNat) (by decide) (by omega) hi
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  have m6 := find_moved h6 (top := s.stackSp.toNat) (by omega) hi
  obtain ⟨c, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨-, x7⟩ := (pubkeyEq_ok_iff ..).mp h7
  rw [x7] at h
  obtain ⟨_, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨-, x8⟩ := require_ok.mp h8
  rw [x8] at h
  obtain ⟨ep, s9, h9, h⟩ := bind_ok.mp h
  obtain ⟨v9, x9⟩ := load16_ok.mp h9
  rw [x9] at h
  obtain ⟨_, s10, h10, h⟩ := bind_ok.mp h
  obtain ⟨c10, x10⟩ := require_ok.mp h10
  rw [x10] at h
  obtain ⟨k5, s11, h11, h⟩ := bind_ok.mp h
  obtain ⟨v11, x11⟩ := keyAt_ok.mp h11
  rw [x11] at h
  obtain ⟨z, s12, h12, h⟩ := bind_ok.mp h
  obtain ⟨x12, ez⟩ := zeroKey_ok h12
  rw [x12] at h
  obtain ⟨_, s13, h13, h⟩ := bind_ok.mp h
  obtain ⟨c13, x13⟩ := require_ok.mp h13
  rw [x13] at h
  have m6' := (((m02.trans m4).trans m5).trans m6)
  have acc6 := acc_of e m6' within0
  have l6 := m6'.low; have r6 := m6'.room
  have d33 : s6.readU16 (data + 33) = s.readU16 (data + 33) :=
    m6'.r16 (by have := e.data.1; omega) (by have := e.data.2.1; omega) (fun _ _ _ z => z)
  have epoch0 : s.readU16 (data + 33) = 0 := by
    rw [← d33, ← v9]; simpa using c10
  have prevzero : readPubkey s (Acc s arr 5 + 8) = Pubkey.zero := by
    have ek : k5 = Acc s arr 5 + 8 := by rw [v11]; exact congrArg (· + 8) (acc6 5 (by decide))
    have e8 : (Acc s arr 5 + 8).toNat = (Acc s arr 5).toNat + 8 := plus (by have := aprev.2; simp; omega)
    have kk := m6'.key (p := Acc s arr 5 + 8) (by have := aprev.1; omega) (by have := aprev.2; omega) (fun _ _ _ z => z)
    rw [ek] at ez
    rw [← kk]; exact ez.mp c13
  obtain ⟨bump, s14, h14, h⟩ := bind_ok.mp h
  obtain ⟨-, x14⟩ := load8_ok.mp h14
  rw [x14] at h
  obtain ⟨seeds, s15, h15, h⟩ := bind_ok.mp h
  obtain ⟨-, m15⟩ := signer_moved h15 (top := s.stackSp.toNat) (by decide) (by omega) hi
  obtain ⟨payer, s16, h16, h⟩ := bind_ok.mp h
  obtain ⟨v16, x16⟩ := acc_ok.mp h16
  rw [x16] at h
  have m15' := m6'.trans m15
  have epayer : payer = Acc s arr 1 := by rw [v16]; exact acc_of e m15' within0 1 (by decide)
  obtain ⟨_, t1, g1, h⟩ := bind_ok.mp h
  obtain ⟨_, t2, g2, h⟩ := bind_ok.mp h
  obtain ⟨sys4, t2', g2', h⟩ := bind_ok.mp h
  obtain ⟨v17, x17⟩ := acc_ok.mp g2'
  rw [x17] at h
  obtain ⟨_, t3, g3, h⟩ := bind_ok.mp h
  obtain ⟨_, t4, g4, h⟩ := bind_ok.mp h
  obtain ⟨_, t5, g5, h⟩ := bind_ok.mp h
  have esys : sys4 = Acc s arr 4 := by
    have mm : Moved s.stackSp.toNat 0 Nowhere s15 t2 := by
      have a1 : Moved s.stackSp.toNat 0 Nowhere s15 t1 := by
        rw [store64_ok.mp g1, UInt64.add_zero]
        exact write64_moved (by have := m15'.low; omega) (fun x _ _ _ => by omega)
      have a2 : Moved s.stackSp.toNat 0 Nowhere t1 t2 := by
        have e8 : (list + 8).toNat = list.toNat + 8 := plus (by simp; omega)
        rw [store64_ok.mp g2]; exact write64_moved (by omega) (fun x _ _ _ => by omega)
      exact a1.trans a2
    rw [v17]; exact acc_of e (m15'.trans mm) within0 4 (by decide)
  obtain ⟨w0, w1, w2, w3, ml⟩ := list_ok g1 g2 g3 g4 g5 (top := s.stackSp.toNat) (by omega) hi
  rw [epayer] at w0; rw [eslot] at w1; rw [esys] at w2
  have m20 := m15'.trans ml
  have l20 := m20.low; have r20 := m20.room
  obtain ⟨fund, s21, h21, h⟩ := bind_ok.mp h
  obtain ⟨-, x21⟩ := load64_ok.mp h21
  rw [x21] at h
  obtain ⟨_, s22, h22, h⟩ := bind_ok.mp h
  have s5q : t5.stackSp.toNat = list.toNat := by
    have a1 := m15.low; have a2 := ml.low; have b1 := m4.low; have b2 := m5.low; have b3 := m6.low
    have c1 := m4.room; have c2 := m5.room; have c3 := m6.room; have c4 := m15.room; have c5 := ml.room
    omega
  have parties : Parties t5 (Acc s arr 1) (Acc s arr 3) (Acc s arr 4) := by
    have e8 : (Acc s arr 4 + 8).toNat = (Acc s arr 4).toNat + 8 := plus (by have := asys.2; simp; omega)
    refine ⟨apayer, by rw [← eslot]; exact aslot, asys, ?_, ?_⟩
    · exact (m20.key (p := Acc s arr 4 + 8) (by have := asys.1; omega) (by have := asys.2; omega) (fun _ _ _ z => z)).trans sys
    · intro x a b hd
      unfold Header at hd
      rcases hd with hd | hd
      · rcases e.input.apart 4 3 (by decide) (by decide) with q | q
        · have q' : Acc s arr 4 = Acc s arr 3 := q
          rw [q'] at a b; omega
        · simp only [extent] at q
          have q' : (Acc s arr 4).toNat + 10328 ≤ (Acc s arr 3).toNat ∨ (Acc s arr 3).toNat + 10328 ≤ (Acc s arr 4).toNat := q
          omega
      · rcases e.input.apart 4 1 (by decide) (by decide) with q | q
        · have q' : Acc s arr 4 = Acc s arr 1 := q
          rw [q'] at a b; omega
        · simp only [extent] at q
          have q' : (Acc s arr 4).toNat + 10328 ≤ (Acc s arr 1).toNat ∨ (Acc s arr 1).toNat + 10328 ≤ (Acc s arr 4).toNat := q
          omega
  have prog : t5.stackSp.toNat ≤ program.toNat ∧ program.toNat < 2 ^ 63 := by
    have a1 := e.program.1; have a2 := e.program.2.1
    omega
  have mc := create_moved (top := s.stackSp.toNat) h22 parties w0 w1 w2 w3 (leaves.of m20.handler) (by omega) (by omega) (by omega) prog (by omega) top
  have dat : s22.readU64 (data + 36) = s22.readU64 (data + 36) := rfl
  obtain ⟨_, s23, h23, h⟩ := bind_ok.mp h
  have ed : AccountView.dataPtr slot = slot + 88 := rfl
  have d8 : (slot + 88).toNat = slot.toNat + 88 := by have := aslot.2; exact plus (by simp; omega)
  rw [ed] at h23 h
  have k23 : s23 = s22.writeU64 (slot + 88) slotMagic := by rw [store64_ok.mp h23, UInt64.add_zero]
  obtain ⟨_, s24, h24, h⟩ := bind_ok.mp h
  have d96 : (slot + 88 + Slot.bump).toNat = slot.toNat + 96 := by
    rw [plus (by rw [d8]; have := aslot.2; simp [Slot.bump]; omega), d8]; rfl
  have k24 := store8_ok.mp h24
  have d104 : slot + 88 + Slot.mint = slot + 104 := by rw [UInt64.add_assoc]; rfl
  have n104 : (slot + 104).toNat = slot.toNat + 104 := by have := aslot.2; exact plus (by simp; omega)
  rw [d104] at h
  have off : data.toNat + 44 ≤ slot.toNat ∨ slot.toNat + extent ≤ data.toNat := by
    have o := e.data.2.2 3 (by decide)
    rw [← eslot] at o
    rcases Nat.lt_or_ge slot.toNat data.toNat with q | q
    · rcases Nat.lt_or_ge data.toNat (slot.toNat + extent) with r | r
      · exact absurd ⟨Nat.le_of_lt q, r⟩ (o data.toNat (Nat.le_refl _) (by omega))
      · exact Or.inr r
    · rcases Nat.lt_or_ge slot.toNat (data.toNat + 44) with r | r
      · exact absurd ⟨Nat.le_refl _, by simp only [extent]; omega⟩ (o slot.toNat q r)
      · exact Or.inl r
  simp only [extent] at off
  have s2' := aslot.2
  have dhi := e.data.2.1
  have alow := aslot.1
  obtain ⟨copied, wc, kc, cc⟩ := copy_ok h (by omega) (by omega) (by omega)
  have mw : Moved s.stackSp.toNat 0 (NewSet (Acc s arr 1) (Acc s arr 3)) s22 t := by
    have a1 : Moved s.stackSp.toNat 0 (NewSet (Acc s arr 1) (Acc s arr 3)) s22 s23 := by
      rw [k23]
      exact write64_moved (by omega) (fun x a b _ => by rw [← eslot]; exact Or.inl (by unfold In; omega))
    have a2 : Moved s.stackSp.toNat 0 (NewSet (Acc s arr 1) (Acc s arr 3)) s23 s24 := by
      rw [k24]
      refine write8_moved (Or.inr ?_)
      rw [d96, ← eslot]; exact Or.inl (by unfold In; omega)
    have a3 : Moved s.stackSp.toNat 0 (NewSet (Acc s arr 1) (Acc s arr 3)) s24 t :=
      moved_of_wrote wc kc cc (fun x a b _ => by rw [← eslot]; exact Or.inr (Or.inl (by unfold In; omega)))
    exact (a1.trans a2).trans a3
  have mh : Moved s.stackSp.toNat 600 (NewSet (Acc s arr 1) (Acc s arr 3)) t5 s22 :=
    mc.weaken (Nat.le_refl _) (Nat.le_refl _) (fun x _ z => Or.inr (Or.inr z))
  refine ⟨epoch0, prevzero, ((m20.quiet).trans mh).trans mw |>.weaken (Nat.le_refl _) (by decide) (fun _ _ z => z), ?_, ?_⟩
  · rw [← eslot]
    have a2 : (s24.readU64 (slot + 88)) = slotMagic := by
      rw [k24]
      have w8 := wrote8 s23 (p := slot + 88 + Slot.bump) (v := bump)
      refine (w8.r64 (Or.inl (by omega)) (by omega)).trans ?_
      rw [k23, SvmState.readU64_writeU64_same]
    exact (wc.r64 (Or.inl (by omega)) (by omega)).trans a2
  · rw [← eslot, copied]
    have m22 : Moved s.stackSp.toNat 1000 (NewSet (Acc s arr 1) (Acc s arr 3)) s s22 :=
      ((m20.quiet).trans mh).weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)
    have m24 : Moved s.stackSp.toNat 1000 (NewSet (Acc s arr 1) (Acc s arr 3)) s s24 := by
      have a1 : Moved s.stackSp.toNat 0 (NewSet (Acc s arr 1) (Acc s arr 3)) s22 s23 := by
        rw [k23]; exact write64_moved (by omega) (fun x a b _ => by rw [← eslot]; exact Or.inl (by unfold In; omega))
      have a2 : Moved s.stackSp.toNat 0 (NewSet (Acc s arr 1) (Acc s arr 3)) s23 s24 := by
        rw [k24]
        refine write8_moved (Or.inr ?_)
        rw [d96, ← eslot]; exact Or.inl (by unfold In; omega)
      exact (m22.trans a1).trans a2
    have within : Within s arr 6 (NewSet (Acc s arr 1) (Acc s arr 3)) := by
      intro x z
      rcases z with z | z | z
      · exact ⟨3, by decide, in_account z (by decide)⟩
      · exact ⟨3, by decide, in_account z (by decide)⟩
      · rcases header_account z with q | q
        · exact ⟨1, by decide, q⟩
        · exact ⟨3, by decide, q⟩
    exact m24.key (by have := e.data.1; omega) (by have := e.data.2.1; omega) (fun x a b => out_of e.data within x (by omega) (by omega))

/-! ### ReserveCurve: recording the reservation -/

theorem bump_moved {data program out : UInt64} {u : Unit} {s t : SvmState} {top : Nat} (h : marketBump data program out s = .ok u t)
    (room : 184 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) :
    ∃ s1 b, Moved top 184 Nowhere s s1 ∧ t = s1.writeU8 out b := by
  unfold marketBump at h
  obtain ⟨w, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨ew, sp1, m1⟩ := alloc_moved (top := top) al (by decide) (by simpa [seedBlock] using room)
  have nw : seedBlock.toNat = 184 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 180) : (w + o).toNat = w.toNat + o.toNat := plus (by omega)
  have a168 := at' 168 (by decide); have n168 : (168 : UInt64).toNat = 168 := rfl
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  have m2 := seed_moved h2 (top := top) (by omega) hi
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m3 := part_moved h3 (n := 184) (top := top) (by decide) (by omega) hi
  obtain ⟨ep, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, x4⟩ := load16_ok.mp h4
  rw [x4] at h
  obtain ⟨_, s5, h5, h⟩ := bind_ok.mp h
  have m5 : Moved top 0 Nowhere s3 s5 := by
    rw [store16_ok.mp h5]; exact write16_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  have m6 := part_moved h6 (n := 184) (top := top) (by decide) (by omega) hi
  obtain ⟨_, s7, h7, h⟩ := bind_ok.mp h
  have m7 := find_moved h7 (top := top) (by omega) hi
  obtain ⟨b, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨-, x8⟩ := load8_ok.mp h8
  rw [x8] at h
  refine ⟨s7, b, ((((((m1.trans m2).trans m3).trans m5).trans m6).trans m7)).weaken (Nat.le_refl _) (by omega) (fun _ _ z => z), ?_⟩
  rw [store8_ok.mp h, UInt64.add_zero]

/-- What `recordReservation` writes: the bump of the market record, the epoch and the funding curve. -/
def RecordSet (slot : UInt64) (x : Nat) : Prop := In slot 97 3 x ∨ In slot 136 32 x

theorem record_reservation_ok {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : recordReservation arr data program s = .ok u t)
    (e : Given s arr data program 6 44) (d : Acc s arr 0 ≠ Acc s arr 3) :
    Moved s.stackSp.toNat 184 (RecordSet (Acc s arr 3)) s t ∧ readPubkey t (Acc s arr 3 + 136) = readPubkey s (Acc s arr 0 + 8) ∧
      t.readU16 (Acc s arr 3 + 98) = s.readU16 (data + 33) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have room := e.room
  have arrlo := e.input.low; have arrhi := e.input.high
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have aslot := account_of e 3 (by decide)
  have acurve := account_of e 0 (by decide)
  unfold recordReservation at h
  obtain ⟨slot, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨es, x1⟩ := acc_ok.mp h1
  rw [x1] at h
  have eslot : slot = Acc s arr 3 := es
  rw [← eslot] at aslot
  have s2' := aslot.2
  have alow := aslot.1
  have d8 : (slot + 88).toNat = slot.toNat + 88 := plus (by simp; omega)
  have ed : AccountView.dataPtr slot = slot + 88 := rfl
  rw [ed] at h
  have d136 : slot + 88 + Slot.fundingCurve = slot + 136 := by rw [UInt64.add_assoc]; rfl
  have n136 : (slot + 136).toNat = slot.toNat + 136 := plus (by simp; omega)
  have d98 : slot + 88 + Slot.lastEpoch = slot + 98 := by rw [UInt64.add_assoc]; rfl
  have n98 : (slot + 98).toNat = slot.toNat + 98 := plus (by simp; omega)
  have d97 : (slot + 88 + Slot.instanceBump).toNat = slot.toNat + 97 := by
    rw [plus (by rw [d8]; simp [Slot.instanceBump]; omega), d8]; rfl
  obtain ⟨key, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ek, x2⟩ := keyAt_ok.mp h2
  rw [x2] at h
  have ekey : key = Acc s arr 0 + 8 := ek
  have c8 : (Acc s arr 0 + 8).toNat = (Acc s arr 0).toNat + 8 := plus (by have := acurve.2; simp; omega)
  have off : (Acc s arr 0).toNat + extent ≤ slot.toNat ∨ slot.toNat + extent ≤ (Acc s arr 0).toNat := by
    rw [eslot]; exact apart_of e (by decide) (by decide) d
  simp only [extent] at off
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  rw [d136, ekey] at h3
  have c2 := acurve.2
  obtain ⟨copied, wc, kc, cc⟩ := copy_ok h3 (by omega) (by omega) (by omega)
  have m3 : Moved s.stackSp.toNat 0 (RecordSet (Acc s arr 3)) s s3 :=
    moved_of_wrote wc kc cc (fun x a b _ => by rw [← eslot]; exact Or.inr (by unfold In; omega))
  have dlen := e.data.2.1
  have data33 : (data + 33).toNat = data.toNat + 33 := plus (by simp; omega)
  have within : Within s arr 6 (RecordSet (Acc s arr 3)) := by
    intro x z
    rcases z with z | z
    · exact ⟨3, by decide, in_account z (by decide)⟩
    · exact ⟨3, by decide, in_account z (by decide)⟩
  obtain ⟨ep, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨v4, x4⟩ := load16_ok.mp h4
  rw [x4] at h
  have ev : ep = s.readU16 (data + 33) :=
    v4.trans (m3.r16 (by have := e.data.1; omega) (by omega) (fun x a b => out_of e.data within x (by omega) (by omega)))
  obtain ⟨_, s5, h5, h⟩ := bind_ok.mp h
  have k5 : s5 = s3.writeU16 (slot + 98) ep := by rw [store16_ok.mp h5, d98]
  have m5 : Moved s.stackSp.toNat 0 (RecordSet (Acc s arr 3)) s3 s5 := by
    rw [k5]; exact write16_moved (by omega) (fun x a b _ => by rw [← eslot]; exact Or.inl (by unfold In; omega))
  have m35 := m3.trans m5
  have l5 := m35.low; have r5 := m35.room
  obtain ⟨s6, b, m6, k6⟩ := bump_moved h (top := s.stackSp.toNat) (by omega) (by omega) hi
  have m7 : Moved s.stackSp.toNat 0 (RecordSet (Acc s arr 3)) s6 t := by
    rw [k6]
    refine write8_moved (Or.inr ?_)
    rw [d97, ← eslot]; exact Or.inl (by unfold In; omega)
  have all := (m35.trans m6.quiet).trans m7
  refine ⟨all.weaken (Nat.le_refl _) (by omega) (fun _ _ z => z), ?_, ?_⟩
  · rw [← eslot]
    have w6 : ∀ x : UInt64, slot.toNat + 136 ≤ x.toNat → x.toNat < slot.toNat + 168 → t.mem x = s3.mem x := by
      intro x a b
      have q1 : s6.mem x = s5.mem x := m6.mem x (by omega) (fun z => z)
      have q2 : t.mem x = s6.mem x := by rw [k6]; exact (wrote8 _).mem x (by omega)
      have q3 : s5.mem x = s3.mem x := by rw [k5]; exact (wrote16 _ (by omega)).mem x (by omega)
      rw [q2, q1, q3]
    exact (key_same (by omega) (fun x a b => w6 x (by omega) (by omega))).trans copied
  · rw [← eslot, ← ev]
    have q : ∀ x : UInt64, slot.toNat + 98 ≤ x.toNat → x.toNat < slot.toNat + 100 → t.mem x = s5.mem x := by
      intro x a b
      have q1 : s6.mem x = s5.mem x := m6.mem x (by omega) (fun z => z)
      have q2 : t.mem x = s6.mem x := by rw [k6]; exact (wrote8 _).mem x (by omega)
      rw [q2, q1]
    exact (read16_same (by omega) (fun x a b => q x (by omega) (by omega))).trans (by rw [k5, LeanSVM.Verify.readU16_writeU16_same])

/-! ### ReserveCurve: the earlier curve and the earlier market -/

/-- The id of the Curve program that is compiled into the Register. -/
def curveProgram : Pubkey := ⟨CURVE_PROGRAM_0, CURVE_PROGRAM_1, CURVE_PROGRAM_2, CURVE_PROGRAM_3⟩

/-- The funding curve named by the slot was passed as the account `prev`: a curve record of the Curve program, bound to
    a release older than the head. -/
structure Overtaken (s : SvmState) (slot prev cfg : UInt64) : Prop where
  named : readPubkey s (prev + 8) = readPubkey s (slot + 136)
  owner : readPubkey s (prev + 40) = curveProgram
  size : s.readU64 (prev + 80) = curveSize
  magic : s.readU64 (prev + 88) = curveMagic
  bound : s.readU64 (prev + 584) ≠ 0
  older : s.readU64 (prev + 584) < s.readU64 (cfg + 208)

/-- The last market of the slot was passed as the account `prev`: a record of this program that is resolved, or whose
    release is older than the head. -/
structure Finished (s : SvmState) (slot prev cfg program : UInt64) : Prop where
  named : readPubkey s (prev + 8) = readPubkey s (slot + 168)
  record : IsRecord s prev program marketSize marketMagic
  done : s.readU8 (prev + 97) = 1 ∨ s.readU64 (slot + 232) < s.readU64 (cfg + 208)

theorem overtaken_ok {arr cfg d : UInt64} {u : Unit} {s t : SvmState} (h : overtakenCurve arr cfg d s = .ok u t)
    (aslot : Account (d - 88)) (hd : d = d - 88 + 88) (ahead : Account (s.readU64 (arr + 8 * 5))) (acfg : Account (cfg - 88)) (hc : cfg = cfg - 88 + 88)
    (arrh : s.stackSp.toNat ≤ (arr + 8 * 5).toNat ∧ (arr + 8 * 5).toNat + 8 ≤ ACC_MEM_LO.toNat)
    (room : 32 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) :
    Overtaken s (d - 88) (s.readU64 (arr + 8 * 5)) (cfg - 88) ∧ Moved s.stackSp.toNat 32 Nowhere s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  unfold overtakenCurve at h
  obtain ⟨funding, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ef, x1⟩ := acc_ok.mp h1
  rw [x1] at h
  generalize hp : s.readU64 (arr + 8 * 5) = prev at ef ahead ⊢
  have efu : funding = prev := ef
  rw [efu] at h
  generalize d - 88 = slot at hd aslot ⊢
  generalize cfg - 88 = config at hc acfg ⊢
  have a1 := ahead.1; have a2 := ahead.2
  have b1 := aslot.1; have b2 := aslot.2
  have c1 := acfg.1; have c2 := acfg.2
  have p8 : (prev + 8).toNat = prev.toNat + 8 := plus (by simp; omega)
  have e136 : slot + 88 + Slot.fundingCurve = slot + 136 := by rw [UInt64.add_assoc]; rfl
  have n136 : (slot + 136).toNat = slot.toNat + 136 := plus (by simp; omega)
  obtain ⟨c, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ec, x2⟩ := (pubkeyEq_ok_iff ..).mp h2
  rw [x2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨c3, x3⟩ := require_ok.mp h3
  rw [x3] at h
  have named : readPubkey s (prev + 8) = readPubkey s (slot + 136) := by
    rw [ec, decide_eq_true_eq, hd, e136] at c3
    exact c3
  obtain ⟨owner, s4, al, h⟩ := bind_ok.mp h
  obtain ⟨e, sp4, m0⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by simp; omega)
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have o8 : (owner + 8).toNat = owner.toNat + 8 := plus (by simp; omega)
  have o16 : (owner + 16).toNat = owner.toNat + 16 := plus (by simp; omega)
  have o24 : (owner + 24).toNat = owner.toNat + 24 := plus (by simp; omega)
  obtain ⟨_, s5, h5, h⟩ := bind_ok.mp h
  have keyed : readPubkey s5 owner = curveProgram ∧ Moved s.stackSp.toNat 0 Nowhere s4 s5 := by
    steps [storeKeyWords] at h5
    obtain ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩ := h5
    have x2' := wrote64 (s4.writeU64 owner CURVE_PROGRAM_0) (p := owner + 8) (v := CURVE_PROGRAM_1) (by omega)
    have x3' := wrote64 ((s4.writeU64 owner CURVE_PROGRAM_0).writeU64 (owner + 8) CURVE_PROGRAM_1) (p := owner + 16) (v := CURVE_PROGRAM_2) (by omega)
    have x4' := wrote64 (((s4.writeU64 owner CURVE_PROGRAM_0).writeU64 (owner + 8) CURVE_PROGRAM_1).writeU64 (owner + 16) CURVE_PROGRAM_2)
      (p := owner + 24) (v := CURVE_PROGRAM_3) (by omega)
    refine ⟨?_, (((write64_moved (top := s.stackSp.toNat) (p := owner) (by omega) (fun x _ _ _ => by omega)).trans
      (write64_moved (p := owner + 8) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := owner + 16) (by omega) (fun x _ _ _ => by omega))).trans
      (write64_moved (p := owner + 24) (by omega) (fun x _ _ _ => by omega))⟩
    simp only [readPubkey, curveProgram, Pubkey.mk.injEq]
    refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
    · rw [x4'.r64 (by omega) (by omega), x3'.r64 (by omega) (by omega), x2'.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
    · rw [x4'.r64 (by omega) (by omega), x3'.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
    · rw [x4'.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  obtain ⟨keyed, m5⟩ := keyed
  obtain ⟨cd, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨x6, ecd, rec⟩ := record_ok h6
  rw [x6, ecd] at h
  have m05 := m0.trans m5
  have acct (o : UInt64) (l : o.toNat ≤ 600) : (prev + o).toNat = prev.toNat + o.toNat := plus (by omega)
  have p40 := acct 40 (by decide); have p80 := acct 80 (by decide); have p88 := acct 88 (by decide); have p584 := acct 584 (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have n584 : (584 : UInt64).toNat = 584 := rfl
  have e584 : prev + 88 + Crv.boundVersion = prev + 584 := by rw [UInt64.add_assoc]; rfl
  have e208 : config + 88 + Cfg.headVersion = config + 208 := by rw [UInt64.add_assoc]; rfl
  have n208 : (config + 208).toNat = config.toNat + 208 := plus (by simp; omega)
  have nil : ∀ x, (fun _ : Nat => False) x → False := fun _ z => z
  have own : readPubkey s (prev + 40) = curveProgram := by
    have r := rec.1
    rw [keyed] at r
    rw [← r]; exact (m05.key (by omega) (by omega) (fun _ _ _ z => z)).symm
  have size : s.readU64 (prev + 80) = curveSize := by
    rw [← rec.2.1]; exact (m05.r64 (by omega) (by omega) (fun _ _ _ z => z)).symm
  have magic : s.readU64 (prev + 88) = curveMagic := by
    rw [← rec.2.2]; exact (m05.r64 (by omega) (by omega) (fun _ _ _ z => z)).symm
  obtain ⟨ver, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨v7, x7⟩ := load64_ok.mp h7
  rw [x7] at h
  rw [e584] at v7
  have ev : ver = s.readU64 (prev + 584) := v7.trans (m05.r64 (by omega) (by omega) (fun _ _ _ z => z))
  obtain ⟨hv, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨v8, x8⟩ := load64_ok.mp h8
  rw [x8] at h
  rw [hc, e208] at v8
  have ehv : hv = s.readU64 (config + 208) := v8.trans (m05.r64 (by omega) (by omega) (fun _ _ _ z => z))
  obtain ⟨c9, x9⟩ := require_ok.mp h
  rw [ev, ehv] at c9
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at c9
  refine ⟨⟨named, own, size, magic, c9.1, c9.2⟩, ?_⟩
  rw [x9]
  exact m05.weaken (Nat.le_refl _) (by omega) (fun _ _ z => z)

theorem finished_ok {arr program cfg d : UInt64} {u : Unit} {s t : SvmState} (h : finishedMarket arr program cfg d s = .ok u t)
    (aslot : Account (d - 88)) (hd : d = d - 88 + 88) (ahead : Account (s.readU64 (arr + 8 * 5))) (acfg : Account (cfg - 88)) (hc : cfg = cfg - 88 + 88) :
    t = s ∧ Finished s (d - 88) (s.readU64 (arr + 8 * 5)) (cfg - 88) program := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold finishedMarket at h
  obtain ⟨previous, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ef, x1⟩ := acc_ok.mp h1
  rw [x1] at h
  generalize s.readU64 (arr + 8 * 5) = prev at ef ahead ⊢
  have efu : previous = prev := ef
  rw [efu] at h
  generalize d - 88 = slot at hd aslot ⊢
  generalize cfg - 88 = config at hc acfg ⊢
  have a1 := ahead.1; have a2 := ahead.2
  have b1 := aslot.1; have b2 := aslot.2
  have c1 := acfg.1; have c2 := acfg.2
  have e168 : slot + 88 + Slot.lastInstance = slot + 168 := by rw [UInt64.add_assoc]; rfl
  have e232 : slot + 88 + Slot.lastReleaseSeq = slot + 232 := by rw [UInt64.add_assoc]; rfl
  have e208 : config + 88 + Cfg.headVersion = config + 208 := by rw [UInt64.add_assoc]; rfl
  have e97 : prev + 88 + Mkt.resolved = prev + 97 := by rw [UInt64.add_assoc]; rfl
  obtain ⟨c, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ec, x2⟩ := (pubkeyEq_ok_iff ..).mp h2
  rw [x2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨c3, x3⟩ := require_ok.mp h3
  rw [x3] at h
  have named : readPubkey s (prev + 8) = readPubkey s (slot + 168) := by
    rw [ec, decide_eq_true_eq, hd, e168] at c3
    exact c3
  obtain ⟨m, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨x4, em, rec⟩ := record_ok h4
  rw [x4, em] at h
  obtain ⟨res, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨v5, x5⟩ := load8_ok.mp h5
  rw [x5] at h
  obtain ⟨hv, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨v6, x6⟩ := load64_ok.mp h6
  rw [x6] at h
  obtain ⟨last, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨v7, x7⟩ := load64_ok.mp h7
  rw [x7] at h
  obtain ⟨c8, x8⟩ := require_ok.mp h
  rw [e97] at v5
  rw [hc, e208] at v6
  rw [hd, e232] at v7
  rw [v5, v6, v7] at c8
  refine ⟨x8, named, rec, ?_⟩
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at c8
  exact c8

/-! ### ReserveCurve: a further epoch -/

/-- A further epoch of a slot: the slot is a record of this program and of this mint, the epoch is the next one, and the
    slot is free with a finished last market or held by an overtaken curve. -/
structure Succeeded (s : SvmState) (arr data program : UInt64) : Prop where
  record : IsRecord s (Acc s arr 3) program slotSize slotMagic
  mint : readPubkey s (Acc s arr 3 + 104) = readPubkey s (data + 1)
  room : s.readU16 (Acc s arr 3 + 98) < 65535
  next : s.readU16 (data + 33) = s.readU16 (Acc s arr 3 + 98) + 1
  free : readPubkey s (Acc s arr 3 + 136) = Pubkey.zero → Finished s (Acc s arr 3) (Acc s arr 5) (Acc s arr 2) program
  held : readPubkey s (Acc s arr 3 + 136) ≠ Pubkey.zero → Overtaken s (Acc s arr 3) (Acc s arr 5) (Acc s arr 2)

theorem read16_moved {s t : SvmState} {top k : Nat} {A : Nat → Prop} (m : Moved top k A s t) {p : UInt64} (h : top ≤ p.toNat)
    (w : p.toNat + 2 ≤ 2 ^ 64) (n : ∀ x, p.toNat ≤ x → x < p.toNat + 2 → ¬ A x) : t.readU16 p = s.readU16 p := m.r16 h w n

/-- The last checks of a further epoch, which only read. -/
theorem epochTail_ok {arr data program cfg d : UInt64} {u : Unit} {s t : SvmState}
    (h : (loadU16 d Slot.lastEpoch >>= fun last =>
            SolanaM.require (decide (last < 65535)) errEpochOverflow >>= fun _ =>
            loadU16 data 33 >>= fun epoch =>
            SolanaM.require (epoch == last + 1) errEpoch >>= fun _ =>
            zeroKey (d + Slot.fundingCurve) >>= fun free =>
            if free = true then finishedMarket arr program cfg d else pure ()) s = .ok u t)
    (aslot : Account (d - 88)) (hd : d = d - 88 + 88) (ahead : Account (s.readU64 (arr + 8 * 5))) (acfg : Account (cfg - 88)) (hc : cfg = cfg - 88 + 88) :
    t = s ∧ s.readU16 (d + 10) < 65535 ∧ s.readU16 (data + 33) = s.readU16 (d + 10) + 1 ∧
      (readPubkey s (d + 48) = Pubkey.zero → Finished s (d - 88) (s.readU64 (arr + 8 * 5)) (cfg - 88) program) := by
  obtain ⟨last, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨v1, x1⟩ := load16_ok.mp h1
  rw [x1] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨epoch, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨v3, x3⟩ := load16_ok.mp h3
  rw [x3] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, x4⟩ := require_ok.mp h4
  rw [x4] at h
  obtain ⟨free, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨x5, ez⟩ := zeroKey_ok h5
  rw [x5] at h
  have e10 : d + Slot.lastEpoch = d + 10 := rfl
  have e48 : d + Slot.fundingCurve = d + 48 := rfl
  rw [e10] at v1
  rw [e48] at ez
  rw [v1, decide_eq_true_eq] at c2
  rw [v3, v1, beq_iff_eq] at c4
  have rest : t = s ∧ (free = true → Finished s (d - 88) (s.readU64 (arr + 8 * 5)) (cfg - 88) program) := by
    split at h
    · obtain ⟨et, f⟩ := finished_ok h aslot hd ahead acfg hc
      exact ⟨et, fun _ => f⟩
    · exact ⟨(pure_ok.mp h).2, fun x => absurd x (by assumption)⟩
  exact ⟨rest.1, c2, c4, fun z => rest.2 (ez.mpr z)⟩

theorem nextEpoch_ok {arr data program cfg : UInt64} {u : Unit} {s t : SvmState} (h : nextEpoch arr data program cfg s = .ok u t)
    (e : Given s arr data program 6 44) (hc : cfg = Acc s arr 2 + 88) :
    Succeeded s arr data program ∧ Moved s.stackSp.toNat 400 Nowhere s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have room := e.room
  have arrlo := e.input.low; have arrhi := e.input.high
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have dlen := e.data.2.1; have dlo := e.data.1
  have data1 : (data + 1).toNat = data.toNat + 1 := plus (by simp; omega)
  have data33 : (data + 33).toNat = data.toNat + 33 := plus (by simp; omega)
  have aslot := account_of e 3 (by decide)
  have aprev := account_of e 5 (by decide)
  have acfg := account_of e 2 (by decide)
  have s1' := aslot.1; have s2' := aslot.2
  have p1 := aprev.1; have p2 := aprev.2
  have c1 := acfg.1; have c2 := acfg.2
  have e40 : (arr + 8 * 5).toNat = arr.toNat + 40 := plus (by simp; omega)
  unfold nextEpoch at h
  obtain ⟨a3, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ea, x1⟩ := acc_ok.mp h1
  rw [x1] at h
  have ea3 : a3 = Acc s arr 3 := ea
  rw [ea3] at h
  obtain ⟨d, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ed, rec, mint, m2⟩ := slotMint_ok h2 (top := s.stackSp.toNat) aslot ⟨by omega, by omega⟩ (by omega) (Nat.le_refl _) top
  rw [ed] at h
  have d136 : (Acc s arr 3 + 136).toNat = (Acc s arr 3).toNat + 136 := plus (by simp; omega)
  have d98 : (Acc s arr 3 + 98).toNat = (Acc s arr 3).toNat + 98 := plus (by simp; omega)
  have d104 : (Acc s arr 3 + 104).toNat = (Acc s arr 3).toNat + 104 := plus (by simp; omega)
  have o48 : Acc s arr 3 + 88 + 48 = Acc s arr 3 + 136 := by rw [UInt64.add_assoc]; rfl
  have o10 : Acc s arr 3 + 88 + 10 = Acc s arr 3 + 98 := by rw [UInt64.add_assoc]; rfl
  have o16 : Acc s arr 3 + 88 + 16 = Acc s arr 3 + 104 := by rw [UInt64.add_assoc]; rfl
  have back : Acc s arr 3 + 88 - 88 = Acc s arr 3 := UInt64.add_sub_cancel ..
  have cback : cfg - 88 = Acc s arr 2 := by rw [hc]; exact UInt64.add_sub_cancel ..
  have none : ∀ x, ¬ Nowhere x := fun _ z => z
  have keys {v : SvmState} {k : Nat} (m : Moved s.stackSp.toNat k Nowhere s v) (p : UInt64) (l : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey v p = readPubkey s p := m.key l w (fun x _ _ => none x)
  have word {v : SvmState} {k : Nat} (m : Moved s.stackSp.toNat k Nowhere s v) (p : UInt64) (l : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 8 ≤ 2 ^ 64) :
      v.readU64 p = s.readU64 p := m.r64 l w (fun x _ _ => none x)
  have half {v : SvmState} {k : Nat} (m : Moved s.stackSp.toNat k Nowhere s v) (p : UInt64) (l : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 2 ≤ 2 ^ 64) :
      v.readU16 p = s.readU16 p := m.r16 l w (fun x _ _ => none x)
  have byte {v : SvmState} {k : Nat} (m : Moved s.stackSp.toNat k Nowhere s v) (p : UInt64) (l : s.stackSp.toNat ≤ p.toNat) :
      v.readU8 p = s.readU8 p := m.r8 l (none _)
  -- Whatever the checks before them wrote, the last checks see the accounts as they were.
  have finish (v : SvmState) (k : Nat) (m : Moved s.stackSp.toNat k Nowhere s v) {w : Unit} {z : SvmState}
      (g : (loadU16 (Acc s arr 3 + 88) Slot.lastEpoch >>= fun last =>
            SolanaM.require (decide (last < 65535)) errEpochOverflow >>= fun _ =>
            loadU16 data 33 >>= fun epoch =>
            SolanaM.require (epoch == last + 1) errEpoch >>= fun _ =>
            zeroKey (Acc s arr 3 + 88 + Slot.fundingCurve) >>= fun free =>
            if free = true then finishedMarket arr program cfg (Acc s arr 3 + 88) else pure ()) v = .ok w z) :
      z = v ∧ s.readU16 (Acc s arr 3 + 98) < 65535 ∧ s.readU16 (data + 33) = s.readU16 (Acc s arr 3 + 98) + 1 ∧
        (readPubkey s (Acc s arr 3 + 136) = Pubkey.zero → Finished s (Acc s arr 3) (Acc s arr 5) (Acc s arr 2) program) := by
    have prev : v.readU64 (arr + 8 * 5) = Acc s arr 5 := word m _ (by omega) (by omega)
    obtain ⟨ez, room, next, free⟩ := epochTail_ok g (by rw [back]; exact aslot) (by rw [back]) (by rw [prev]; exact aprev)
      (by rw [cback]; exact acfg) (by rw [cback]; exact hc)
    rw [o10] at room next
    rw [half m _ (by omega) (by omega)] at room next
    rw [half m _ (by omega) (by omega)] at next
    rw [back, o48, cback, prev, keys m _ (by omega) (by omega)] at free
    refine ⟨ez, room, next, fun z0 => ?_⟩
    obtain ⟨named, record, done⟩ := free z0
    have a8 : (Acc s arr 5 + 8).toNat = (Acc s arr 5).toNat + 8 := plus (by simp; omega)
    have a40 : (Acc s arr 5 + 40).toNat = (Acc s arr 5).toNat + 40 := plus (by simp; omega)
    have a80 : (Acc s arr 5 + 80).toNat = (Acc s arr 5).toNat + 80 := plus (by simp; omega)
    have a88 : (Acc s arr 5 + 88).toNat = (Acc s arr 5).toNat + 88 := plus (by simp; omega)
    have a97 : (Acc s arr 5 + 97).toNat = (Acc s arr 5).toNat + 97 := plus (by simp; omega)
    have d168 : (Acc s arr 3 + 168).toNat = (Acc s arr 3).toNat + 168 := plus (by simp; omega)
    have d232 : (Acc s arr 3 + 232).toNat = (Acc s arr 3).toNat + 232 := plus (by simp; omega)
    have c208 : (Acc s arr 2 + 208).toNat = (Acc s arr 2).toNat + 208 := plus (by simp; omega)
    have plo := e.program.1; have plen := e.program.2.1
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [keys m _ (by omega) (by omega), keys m _ (by omega) (by omega)] at named; exact named
    · have r := record.1
      rw [keys m _ (by omega) (by omega), keys m _ (by omega) (by omega)] at r; exact r
    · have r := record.2.1
      rwa [word m _ (by omega) (by omega)] at r
    · have r := record.2.2
      rwa [word m _ (by omega) (by omega)] at r
    · rwa [byte m _ (by omega), word m _ (by omega) (by omega), word m _ (by omega) (by omega)] at done
  obtain ⟨free, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨x3, ez⟩ := zeroKey_ok h3
  rw [x3] at h
  have e48 : Acc s arr 3 + 88 + Slot.fundingCurve = Acc s arr 3 + 136 := o48
  rw [e48, keys m2 _ (by omega) (by omega)] at ez
  have slotRec : IsRecord s (Acc s arr 3) program slotSize slotMagic := rec
  have minted : readPubkey s (Acc s arr 3 + 104) = readPubkey s (data + 1) := by rw [← o16]; exact mint
  cases free with
  | true =>
    have z0 : readPubkey s (Acc s arr 3 + 136) = Pubkey.zero := ez.mp rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨et, lt, next, fin⟩ := finish s2 168 m2 h
    refine ⟨⟨slotRec, minted, lt, next, fin, fun nz => absurd z0 nz⟩, ?_⟩
    rw [et]; exact m2.weaken (Nat.le_refl _) (by omega) (fun _ _ z => z)
  | false =>
    have nz : readPubkey s (Acc s arr 3 + 136) ≠ Pubkey.zero := fun z0 => Bool.noConfusion (ez.mpr z0)
    simp only [Bool.not_false, ↓reduceIte] at h
    obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
    have low := m2.low; have used := m2.room
    have prev2 : s2.readU64 (arr + 8 * 5) = Acc s arr 5 := word m2 _ (by omega) (by omega)
    obtain ⟨over, m4⟩ := overtaken_ok h4 (by rw [back]; exact aslot) (by rw [back]) (by rw [prev2]; exact aprev)
      (by rw [cback]; exact acfg) (by rw [cback]; exact hc) ⟨by omega, by omega⟩ (by omega) (by omega)
    rw [back, cback, prev2] at over
    have m24 : Moved s.stackSp.toNat 200 Nowhere s s4 :=
      (m2.trans (m4.weaken (top' := s.stackSp.toNat) low (Nat.le_refl _) (fun _ _ z => z))).weaken (Nat.le_refl _) (by omega) (fun _ _ z => z)
    obtain ⟨et, lt, next, -⟩ := finish s4 200 m24 h
    refine ⟨⟨slotRec, minted, lt, next, fun z0 => absurd z0 nz, fun _ => ?_⟩, ?_⟩
    · have a8 : (Acc s arr 5 + 8).toNat = (Acc s arr 5).toNat + 8 := plus (by simp; omega)
      have a40 : (Acc s arr 5 + 40).toNat = (Acc s arr 5).toNat + 40 := plus (by simp; omega)
      have a80 : (Acc s arr 5 + 80).toNat = (Acc s arr 5).toNat + 80 := plus (by simp; omega)
      have a88 : (Acc s arr 5 + 88).toNat = (Acc s arr 5).toNat + 88 := plus (by simp; omega)
      have a584 : (Acc s arr 5 + 584).toNat = (Acc s arr 5).toNat + 584 := plus (by simp; omega)
      have c208 : (Acc s arr 2 + 208).toNat = (Acc s arr 2).toNat + 208 := plus (by simp; omega)
      obtain ⟨named, owner, size, magic, bound, older⟩ := over
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [keys m2 _ (by omega) (by omega), keys m2 _ (by omega) (by omega)] at named
      · rwa [keys m2 _ (by omega) (by omega)] at owner
      · rwa [word m2 _ (by omega) (by omega)] at size
      · rwa [word m2 _ (by omega) (by omega)] at magic
      · rwa [word m2 _ (by omega) (by omega)] at bound
      · rwa [word m2 _ (by omega) (by omega), word m2 _ (by omega) (by omega)] at older
    · rw [et]; exact m24.weaken (Nat.le_refl _) (by omega) (fun _ _ z => z)

/-! ### ReserveCurve: the handler -/

section
variable {s p : SvmState} {top k : Nat} {x o : UInt64}

/-- Steps on the stack leave every account as it was. -/
theorem same_key (m : Moved top k Nowhere s p) (h : top ≤ ACC_MEM_LO.toNat) (a : Account x) (l : o.toNat ≤ 9000) :
    readPubkey p (x + o) = readPubkey s (x + o) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact m.key (by omega) (by omega) (fun _ _ _ z => z)

theorem same_word (m : Moved top k Nowhere s p) (h : top ≤ ACC_MEM_LO.toNat) (a : Account x) (l : o.toNat ≤ 9000) :
    p.readU64 (x + o) = s.readU64 (x + o) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact m.r64 (by omega) (by omega) (fun _ _ _ z => z)

theorem same_half (m : Moved top k Nowhere s p) (h : top ≤ ACC_MEM_LO.toNat) (a : Account x) (l : o.toNat ≤ 9000) :
    p.readU16 (x + o) = s.readU16 (x + o) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact m.r16 (by omega) (by omega) (fun _ _ _ z => z)

theorem same_byte (m : Moved top k Nowhere s p) (h : top ≤ ACC_MEM_LO.toNat) (a : Account x) (l : o.toNat ≤ 9000) :
    p.readU8 (x + o) = s.readU8 (x + o) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact m.r8 (by omega) (fun z => z)
end

theorem succeeded_back {s p : SvmState} {arr data program : UInt64} {k : Nat} (e : Given s arr data program 6 44)
    (m : Moved s.stackSp.toNat k Nowhere s p) (g : Succeeded p arr data program) : Succeeded s arr data program := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by have := e.input.low; have := e.input.high; omega
  have within : Within s arr 6 Nowhere := fun _ z => z.elim
  have acc := acc_of e m within
  have dlen := e.data.2.1; have dlo := e.data.1
  have plen := e.program.2.1; have plo := e.program.1
  have data1 : (data + 1).toNat = data.toNat + 1 := plus (by simp; omega)
  have data33 : (data + 33).toNat = data.toNat + 33 := plus (by simp; omega)
  have mint : readPubkey p (data + 1) = readPubkey s (data + 1) := m.key (by omega) (by omega) (fun _ _ _ z => z)
  have epoch : p.readU16 (data + 33) = s.readU16 (data + 33) := m.r16 (by omega) (by omega) (fun _ _ _ z => z)
  have prog : readPubkey p program = readPubkey s program := m.key plo (by omega) (fun _ _ _ z => z)
  have a2 := account_of e 2 (by decide)
  have a3 := account_of e 3 (by decide)
  have a5 := account_of e 5 (by decide)
  have key3 (o : UInt64) (l : o.toNat ≤ 9000) := same_key (o := o) m top a3 l
  have key5 (o : UInt64) (l : o.toNat ≤ 9000) := same_key (o := o) m top a5 l
  have word3 (o : UInt64) (l : o.toNat ≤ 9000) := same_word (o := o) m top a3 l
  have word5 (o : UInt64) (l : o.toNat ≤ 9000) := same_word (o := o) m top a5 l
  have word2 (o : UInt64) (l : o.toNat ≤ 9000) := same_word (o := o) m top a2 l
  obtain ⟨record, gm, groom, next, free, held⟩ := g
  simp only [acc 2 (by decide), acc 3 (by decide), acc 5 (by decide)] at record gm groom next free held
  have half : p.readU16 (Acc s arr 3 + 98) = s.readU16 (Acc s arr 3 + 98) := same_half m top a3 (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, fun z => ?_, fun z => ?_⟩
  · have r := record.1; rwa [key3 40 (by decide), prog] at r
  · have r := record.2.1; rwa [word3 80 (by decide)] at r
  · have r := record.2.2; rwa [word3 88 (by decide)] at r
  · rwa [key3 104 (by decide), mint] at gm
  · rwa [half] at groom
  · rwa [epoch, half] at next
  · obtain ⟨named, rec, done⟩ := free (by rw [key3 136 (by decide)]; exact z)
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rwa [key5 8 (by decide), key3 168 (by decide)] at named
    · have r := rec.1; rwa [key5 40 (by decide), prog] at r
    · have r := rec.2.1; rwa [word5 80 (by decide)] at r
    · have r := rec.2.2; rwa [word5 88 (by decide)] at r
    · rwa [same_byte (o := 97) m top a5 (by decide), word3 232 (by decide), word2 208 (by decide)] at done
  · obtain ⟨named, owner, size, magic, bound, older⟩ := held (by rw [key3 136 (by decide)]; exact z)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [key5 8 (by decide), key3 136 (by decide)] at named
    · rwa [key5 40 (by decide)] at owner
    · rwa [word5 80 (by decide)] at size
    · rwa [word5 88 (by decide)] at magic
    · rwa [word5 584 (by decide)] at bound
    · rwa [word5 584 (by decide), word2 208 (by decide)] at older

/-- What a new slot writes. -/
def FreshSet (payer slot : UInt64) (x : Nat) : Prop := NewSet payer slot x ∨ RecordSet slot x

/-- What a successful `reserveCurve` checked and wrote. Accounts: 0 the signing curve, 1 payer, 2 config, 3 mint slot,
    4 system program, 5 the last market record or the funding curve. -/
structure Reserved (s t : SvmState) (arr data program : UInt64) : Prop where
  config : IsRecord s (Acc s arr 2) program configSize configMagic
  headed : readPubkey s (Acc s arr 2 + 176) ≠ Pubkey.zero
  curveSigned : s.readU8 (Acc s arr 0 + 1) ≠ 0
  payerSigned : s.readU8 (Acc s arr 1 + 1) ≠ 0
  payerWritable : s.readU8 (Acc s arr 1 + 2) ≠ 0
  slotWritable : s.readU8 (Acc s arr 3 + 2) ≠ 0
  funding : readPubkey t (Acc s arr 3 + 136) = readPubkey s (Acc s arr 0 + 8)
  epoch : t.readU16 (Acc s arr 3 + 98) = s.readU16 (data + 33)
  path :
    (Absent s (Acc s arr 3) ∧ s.readU16 (data + 33) = 0 ∧ readPubkey s (Acc s arr 5 + 8) = Pubkey.zero ∧
      t.readU64 (Acc s arr 3 + 88) = slotMagic ∧ readPubkey t (Acc s arr 3 + 104) = readPubkey s (data + 1) ∧
      Moved s.stackSp.toNat 2000 (FreshSet (Acc s arr 1) (Acc s arr 3)) s t) ∨
    (¬ Absent s (Acc s arr 3) ∧ Succeeded s arr data program ∧ Moved s.stackSp.toNat 2000 (RecordSet (Acc s arr 3)) s t)

/-- **ReserveCurve.** A successful run of the handler the program is compiled from. The runtime rule about the system
    program is needed only for the run that creates the slot. -/
theorem reserveCurve_writes {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : reserveCurve arr data program s = .ok u t)
    (e : Given s arr data program 6 44) (deep : 8192 ≤ s.stackSp.toNat) (apart : Acc s arr 0 ≠ Acc s arr 3)
    (leaves : Absent s (Acc s arr 3) → SystemLeaves s (Acc s arr 1) (Acc s arr 3)) : Reserved s t arr data program := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have arrlo := e.input.low; have arrhi := e.input.high
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by omega
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have dlen := e.data.2.1; have dlo := e.data.1
  have data1 : (data + 1).toNat = data.toNat + 1 := plus (by simp; omega)
  have data33 : (data + 33).toNat = data.toNat + 33 := plus (by simp; omega)
  have a0 := account_of e 0 (by decide)
  have a1 := account_of e 1 (by decide)
  have a2 := account_of e 2 (by decide)
  have a3 := account_of e 3 (by decide)
  have a4 := account_of e 4 (by decide)
  have within0 : Within s arr 6 Nowhere := fun _ z => z.elim
  unfold reserveCurve at h
  obtain ⟨cfgA, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨v1, x1⟩ := acc_ok.mp h1
  rw [x1] at h
  have e1 : cfgA = Acc s arr 2 := v1
  rw [e1] at h
  obtain ⟨cfg, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ecfg, crec, chead, m2⟩ := active_ok h2 (top := s.stackSp.toNat) a2 (by omega) (Nat.le_refl _) top
  rw [ecfg] at h
  have acc2 := acc_of e m2 within0
  have l2 := m2.low; have r2 := m2.room
  obtain ⟨curve, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨v3, x3⟩ := acc_ok.mp h3
  rw [x3] at h
  have e3 : curve = Acc s arr 0 := by rw [v3]; exact acc2 0 (by decide)
  rw [e3] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨signed, m4⟩ := curve_ok h4 (top := s.stackSp.toNat) (by omega) l2 hi
  have m24 := m2.trans m4
  have acc4 := acc_of e m24 within0
  obtain ⟨sys, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨v5, x5⟩ := acc_ok.mp h5
  rw [x5] at h
  have e5 : sys = Acc s arr 4 := by rw [v5]; exact acc4 4 (by decide)
  rw [e5] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨x6, syszero⟩ := system_ok h6
  rw [x6] at h
  obtain ⟨payer, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨v7, x7⟩ := acc_ok.mp h7
  rw [x7] at h
  have e7 : payer = Acc s arr 1 := by rw [v7]; exact acc4 1 (by decide)
  rw [e7] at h
  obtain ⟨_, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨x8, psig, pwr⟩ := payer_ok h8
  rw [x8] at h
  obtain ⟨slotA, s9, h9, h⟩ := bind_ok.mp h
  obtain ⟨v9, x9⟩ := acc_ok.mp h9
  rw [x9] at h
  have e9 : slotA = Acc s arr 3 := by rw [v9]; exact acc4 3 (by decide)
  rw [e9] at h
  obtain ⟨_, s10, h10, h⟩ := bind_ok.mp h
  obtain ⟨x10, swr⟩ := writableReq_ok h10
  rw [x10] at h
  obtain ⟨slotB, s11, h11, h⟩ := bind_ok.mp h
  obtain ⟨v11, x11⟩ := acc_ok.mp h11
  rw [x11] at h
  have e11 : slotB = Acc s arr 3 := by rw [v11]; exact acc4 3 (by decide)
  rw [e11] at h
  obtain ⟨gone, s12, h12, h⟩ := bind_ok.mp h
  obtain ⟨x12, egone⟩ := absent_ok h12
  rw [x12] at h
  -- The facts read before this point hold in the state the handler was entered with.
  have signed' : s.readU8 (Acc s arr 0 + 1) ≠ 0 := by rwa [same_byte m2 top a0 (by decide)] at signed
  have psig' : s.readU8 (Acc s arr 1 + 1) ≠ 0 := by rwa [same_byte m24 top a1 (by decide)] at psig
  have pwr' : s.readU8 (Acc s arr 1 + 2) ≠ 0 := by rwa [same_byte m24 top a1 (by decide)] at pwr
  have swr' : s.readU8 (Acc s arr 3 + 2) ≠ 0 := by rwa [same_byte m24 top a3 (by decide)] at swr
  have headed : readPubkey s (Acc s arr 2 + 176) ≠ Pubkey.zero := by
    have o : Acc s arr 2 + 88 + 88 = Acc s arr 2 + 176 := by rw [UInt64.add_assoc]; rfl
    rwa [o] at chead
  have absent4 : Absent s4 (Acc s arr 3) ↔ Absent s (Acc s arr 3) := by
    unfold Absent
    rw [same_word m24 top a3 (by decide), same_key m24 top a3 (by decide)]
  have l4 := m24.low; have r4 := m24.room
  have nb : seedBlock.toNat = 184 := rfl
  have entry4 : Given s4 arr data program 6 44 := entry_of e m24 within0 (by omega) l4
  have d33 : s4.readU16 (data + 33) = s.readU16 (data + 33) := m24.r16 (by omega) (by omega) (fun _ _ _ z => z)
  have mint4 : readPubkey s4 (data + 1) = readPubkey s (data + 1) := m24.key (by omega) (by omega) (fun _ _ _ z => z)
  have curve4 : readPubkey s4 (Acc s arr 0 + 8) = readPubkey s (Acc s arr 0 + 8) := same_key m24 top a0 (by decide)
  have d03 := apart_of e (i := 0) (j := 3) (by decide) (by decide) apart
  have d01 := e.input.apart 0 1 (by decide) (by decide)
  have c8 : (Acc s arr 0 + 8).toNat = (Acc s arr 0).toNat + 8 := plus (by have := a0.2; simp; omega)
  cases gone with
  | true =>
    have gone4 : Absent s4 (Acc s arr 3) := egone.mp rfl
    have gone' := absent4.mp gone4
    simp only [↓reduceIte] at h
    obtain ⟨_, s13, h13, h⟩ := bind_ok.mp h
    have sys4 : readPubkey s4 (Acc s4 arr 4 + 8) = Pubkey.zero := by
      rw [acc4 4 (by decide)]
      exact (same_key m24 top a4 (by decide)).trans (by rwa [same_key m24 top a4 (by decide)] at syszero)
    have leaves4 : SystemLeaves s4 (Acc s4 arr 1) (Acc s4 arr 3) := by
      rw [acc4 1 (by decide), acc4 3 (by decide)]; exact (leaves gone').of m24.handler
    obtain ⟨zero, prev, m13, magic, gm⟩ := newSlot_ok h13 entry4 sys4 leaves4
    rw [acc4 1 (by decide), acc4 3 (by decide)] at m13
    rw [acc4 3 (by decide)] at magic gm
    rw [acc4 5 (by decide)] at prev
    have within : Within s arr 6 (NewSet (Acc s arr 1) (Acc s arr 3)) := by
      intro x z
      rcases z with z | z | z
      · exact ⟨3, by decide, in_account z (by decide)⟩
      · exact ⟨3, by decide, in_account z (by decide)⟩
      · rcases header_account z with q | q
        · exact ⟨1, by decide, q⟩
        · exact ⟨3, by decide, q⟩
    have m13' : Moved s.stackSp.toNat 1368 (NewSet (Acc s arr 1) (Acc s arr 3)) s s13 :=
      ((m24.quiet).trans (m13.weaken (top' := s.stackSp.toNat) l4 (Nat.le_refl _) (fun _ _ z => z))).weaken (Nat.le_refl _) (by omega) (fun _ _ z => z)
    have l13 := m13.low; have r13 := m13.room
    have entry13 : Given s13 arr data program 6 44 := entry_of e m13' within (by omega) (by omega)
    have acc13 := acc_of e m13' within
    have d13 : Acc s13 arr 0 ≠ Acc s13 arr 3 := by rw [acc13 0 (by decide), acc13 3 (by decide)]; exact apart
    obtain ⟨m14, fund, ep⟩ := record_reservation_ok h entry13 d13
    rw [acc13 3 (by decide)] at m14 fund ep
    rw [acc13 0 (by decide)] at fund
    have s3' := a3.2
    have curve13 : readPubkey s13 (Acc s arr 0 + 8) = readPubkey s (Acc s arr 0 + 8) := by
      refine m13'.key (by have := a0.1; omega) (by have := a0.2; omega) (fun x b c z => ?_)
      simp only [extent] at d03
      rcases z with z | z | z
      · unfold In at z; omega
      · unfold In at z; omega
      · unfold Header at z
        rcases d01 with q | q
        · have q' : Acc s arr 0 = Acc s arr 1 := q
          rw [q'] at b c c8 d03; omega
        · simp only [extent] at q
          have q' : (Acc s arr 0).toNat + 10328 ≤ (Acc s arr 1).toNat ∨ (Acc s arr 1).toNat + 10328 ≤ (Acc s arr 0).toNat := q
          omega
    have ep13 : s13.readU16 (data + 33) = s.readU16 (data + 33) :=
      m13'.r16 (by omega) (by omega) (fun x b c => out_of e.data within x (by omega) (by omega))
    have m14' := m14.weaken (top' := s.stackSp.toNat) (k' := 184) (B := RecordSet (Acc s arr 3)) (by omega) (Nat.le_refl _) (fun _ _ z => z)
    have s1' := a3.1
    have d8 : (Acc s arr 3 + 88).toNat = (Acc s arr 3).toNat + 88 := plus (by simp; omega)
    have d104 : (Acc s arr 3 + 104).toNat = (Acc s arr 3).toNat + 104 := plus (by simp; omega)
    have magic' : t.readU64 (Acc s arr 3 + 88) = slotMagic := by
      refine (m14.r64 (by omega) (by omega) (fun x b c z => ?_)).trans magic
      unfold RecordSet In at z; omega
    have gm' : readPubkey t (Acc s arr 3 + 104) = readPubkey s (data + 1) := by
      refine (m14.key (by omega) (by omega) (fun x b c z => ?_)).trans (gm.trans mint4)
      unfold RecordSet In at z; omega
    have all : Moved s.stackSp.toNat 2000 (FreshSet (Acc s arr 1) (Acc s arr 3)) s t :=
      ((m13'.weaken (B := FreshSet (Acc s arr 1) (Acc s arr 3)) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => Or.inl z)).trans
        (m14'.weaken (B := FreshSet (Acc s arr 1) (Acc s arr 3)) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => Or.inr z))).weaken
        (Nat.le_refl _) (by omega) (fun _ _ z => z)
    exact ⟨crec, headed, signed', psig', pwr', swr', fund.trans curve13, ep.trans ep13,
      Or.inl ⟨gone', by rw [← d33]; exact zero, by rwa [same_key m24 top (account_of e 5 (by decide)) (by decide)] at prev,
        magic', gm', all⟩⟩
  | false =>
    have gone' : ¬ Absent s (Acc s arr 3) := fun z => Bool.noConfusion (egone.mpr (absent4.mpr z))
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, s13, h13, h⟩ := bind_ok.mp h
    have cfgd : Acc s arr 2 + 88 = Acc s4 arr 2 + 88 := by rw [acc4 2 (by decide)]
    obtain ⟨succ, m13⟩ := nextEpoch_ok h13 entry4 cfgd
    have m13' : Moved s.stackSp.toNat 768 Nowhere s s13 :=
      (m24.trans (m13.weaken (top' := s.stackSp.toNat) l4 (Nat.le_refl _) (fun _ _ z => z))).weaken (Nat.le_refl _) (by omega) (fun _ _ z => z)
    have l13 := m13.low; have r13 := m13.room
    have entry13 : Given s13 arr data program 6 44 := entry_of e m13' within0 (by omega) (by omega)
    have acc13 := acc_of e m13' within0
    have d13 : Acc s13 arr 0 ≠ Acc s13 arr 3 := by rw [acc13 0 (by decide), acc13 3 (by decide)]; exact apart
    obtain ⟨m14, fund, ep⟩ := record_reservation_ok h entry13 d13
    rw [acc13 3 (by decide)] at m14 fund ep
    rw [acc13 0 (by decide)] at fund
    have curve13 : readPubkey s13 (Acc s arr 0 + 8) = readPubkey s (Acc s arr 0 + 8) := same_key m13' top a0 (by decide)
    have ep13 : s13.readU16 (data + 33) = s.readU16 (data + 33) := m13'.r16 (by omega) (by omega) (fun _ _ _ z => z)
    have all : Moved s.stackSp.toNat 2000 (RecordSet (Acc s arr 3)) s t :=
      ((m13'.quiet).trans (m14.weaken (top' := s.stackSp.toNat) (by omega) (Nat.le_refl _) (fun _ _ z => z))).weaken
        (Nat.le_refl _) (by omega) (fun _ _ z => z)
    exact ⟨crec, headed, signed', psig', pwr', swr', fund.trans curve13, ep.trans ep13,
      Or.inr ⟨gone', succeeded_back e m24 succ, all⟩⟩

end PerpUpG0003.RegisterHandlers
