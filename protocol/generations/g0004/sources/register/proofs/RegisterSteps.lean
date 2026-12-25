/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Steps of the Register's handlers: which memory above a bound each of them can change, and what the creation of an
  account through the system program leaves behind.
-/
import PerpUpG0004.Register.Market
import PerpUpG0003.Payment

namespace PerpUpG0004.RegisterSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register

/-! ### What a run can have changed -/

/-- `t` came from `s` by steps that change, from the address `top` on, only addresses in `A`. The called programs and
    the clock are the same, and at most `k` bytes of stack were taken. -/
structure Moved (top k : Nat) (A : Nat → Prop) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, top ≤ a.toNat → ¬ A a.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  handler : t.cpiHandler = s.cpiHandler
  clock : t.slot = s.slot

/-- Nothing from `top` on. -/
abbrev Nowhere : Nat → Prop := fun _ => False

theorem Moved.refl {top : Nat} {A : Nat → Prop} (s : SvmState) : Moved top 0 A s s := ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem Moved.trans {top j k : Nat} {A : Nat → Prop} {s t u : SvmState} (a : Moved top j A s t) (b : Moved top k A t u) : Moved top (j + k) A s u :=
  ⟨fun x h n => (b.mem x h n).trans (a.mem x h n), Nat.le_trans b.low a.low, by have := a.room; have := b.room; omega,
    b.handler.trans a.handler, b.clock.trans a.clock⟩

theorem Moved.weaken {top top' k k' : Nat} {A B : Nat → Prop} {s t : SvmState} (a : Moved top k A s t) (h : top ≤ top') (m : k ≤ k')
    (i : ∀ x, top' ≤ x → A x → B x) : Moved top' k' B s t :=
  ⟨fun x hx n => a.mem x (Nat.le_trans h hx) (fun z => n (i _ hx z)), a.low, Nat.le_trans a.room (by omega), a.handler, a.clock⟩

theorem Moved.quiet {top k : Nat} {A : Nat → Prop} {s t : SvmState} (a : Moved top k Nowhere s t) : Moved top k A s t :=
  a.weaken (Nat.le_refl _) (Nat.le_refl _) (fun _ _ h => h.elim)

/-! ### Reads of memory that was not changed -/

theorem read16_same {s t : SvmState} {p : UInt64} (k : p.toNat + 2 ≤ 2 ^ 64)
    (h : ∀ a : UInt64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 2 → t.mem a = s.mem a) : t.readU16 p = s.readU16 p := by
  have e1 : (p + 1).toNat = p.toNat + 1 := plus (by simp; omega)
  simp only [SvmState.readU16, h p (Nat.le_refl _) (by omega), h (p + 1) (by omega) (by omega)]

section
variable {top k : Nat} {A : Nat → Prop} {s t : SvmState} {p : UInt64}

theorem Moved.r8 (m : Moved top k A s t) (h : top ≤ p.toNat) (n : ¬ A p.toNat) : t.readU8 p = s.readU8 p := m.mem p h n
theorem Moved.r16 (m : Moved top k A s t) (h : top ≤ p.toNat) (w : p.toNat + 2 ≤ 2 ^ 64)
    (n : ∀ x, p.toNat ≤ x → x < p.toNat + 2 → ¬ A x) : t.readU16 p = s.readU16 p :=
  read16_same w (fun x a b => m.mem x (Nat.le_trans h a) (n _ a b))
theorem Moved.r32 (m : Moved top k A s t) (h : top ≤ p.toNat) (w : p.toNat + 4 ≤ 2 ^ 64)
    (n : ∀ x, p.toNat ≤ x → x < p.toNat + 4 → ¬ A x) : t.readU32 p = s.readU32 p :=
  read32_same w (fun x a b => m.mem x (Nat.le_trans h a) (n _ a b))
theorem Moved.r64 (m : Moved top k A s t) (h : top ≤ p.toNat) (w : p.toNat + 8 ≤ 2 ^ 64)
    (n : ∀ x, p.toNat ≤ x → x < p.toNat + 8 → ¬ A x) : t.readU64 p = s.readU64 p :=
  read64_same w (fun x a b => m.mem x (Nat.le_trans h a) (n _ a b))
theorem Moved.key (m : Moved top k A s t) (h : top ≤ p.toNat) (w : p.toNat + 32 ≤ 2 ^ 64)
    (n : ∀ x, p.toNat ≤ x → x < p.toNat + 32 → ¬ A x) : readPubkey t p = readPubkey s p :=
  key_same w (fun x a b => m.mem x (Nat.le_trans h a) (n _ a b))
end

/-! ### Single steps -/

theorem alloc_moved {n p : UInt64} {s t : SvmState} {top : Nat} (h : stackAlloc n s = .ok p t)
    (k : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) (room : n.toNat ≤ s.stackSp.toNat) :
    p.toNat + n.toNat = s.stackSp.toNat ∧ t.stackSp = p ∧ Moved top n.toNat Nowhere s t := by
  obtain ⟨e, sp, u⟩ := alloc_ok h k room
  simp only [stackAlloc, rawStackAlloc, k, SvmStep.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨e, sp, ⟨fun _ _ _ => rfl, u.low, u.room, rfl, rfl⟩⟩

theorem moved_of_wrote {top a n : Nat} {A : Nat → Prop} {s t : SvmState} (w : Wrote a n s t) (h : t.cpiHandler = s.cpiHandler)
    (c : t.slot = s.slot) (i : ∀ x, a ≤ x → x < a + n → top ≤ x → A x) : Moved top 0 A s t :=
  ⟨fun x hx na => w.mem x (by
      rcases Nat.lt_or_ge x.toNat a with l | l
      · exact Or.inl l
      rcases Nat.lt_or_ge x.toNat (a + n) with r | r
      · exact absurd (i _ l r hx) na
      · exact Or.inr r), by rw [w.sp]; exact Nat.le_refl _, by rw [w.sp]; exact Nat.le_refl _, h, c⟩

theorem wrote16 (s : SvmState) {p : UInt64} {v : UInt16} (w : p.toNat + 2 < 2 ^ 64) : Wrote p.toNat 2 s (s.writeU16 p v) := by
  have e : (p + 1).toNat = p.toNat + 1 := plus (by simp; omega)
  exact ((wrote8 s).wide (Nat.le_refl _) (by omega)).also ((wrote8 _).wide (by omega) (by omega))

theorem store16_ok {p o : UInt64} {v : UInt16} {u : Unit} {s t : SvmState} : storeU16 p o v s = .ok u t ↔ t = s.writeU16 (p + o) v := by
  simp [storeU16, rawStoreU16, eq_comm]

section
variable {top : Nat} {A : Nat → Prop} {s t : SvmState} {p : UInt64}

theorem write8_moved {v : UInt8} (i : p.toNat < top ∨ A p.toNat) :
    Moved top 0 A s (s.writeU8 p v) := by
  refine moved_of_wrote (wrote8 s) rfl rfl (fun x a b c => ?_)
  have e : x = p.toNat := by omega
  subst e
  rcases i with i | i
  · omega
  · exact i
theorem write16_moved {v : UInt16} (w : p.toNat + 2 < 2 ^ 64) (i : ∀ x, p.toNat ≤ x → x < p.toNat + 2 → top ≤ x → A x) :
    Moved top 0 A s (s.writeU16 p v) := moved_of_wrote (wrote16 s w) rfl rfl i
theorem write32_moved {v : UInt32} (w : p.toNat + 4 < 2 ^ 64) (i : ∀ x, p.toNat ≤ x → x < p.toNat + 4 → top ≤ x → A x) :
    Moved top 0 A s (s.writeU32 p v) := moved_of_wrote (wrote32 s w) rfl rfl i
theorem write64_moved {v : UInt64} (w : p.toNat + 8 < 2 ^ 64) (i : ∀ x, p.toNat ≤ x → x < p.toNat + 8 → top ≤ x → A x) :
    Moved top 0 A s (s.writeU64 p v) := moved_of_wrote (wrote64 s w) rfl rfl i
end

theorem writeBytes_keeps (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64),
    (s.writeBytes p bs).cpiHandler = s.cpiHandler ∧ (s.writeBytes p bs).slot = s.slot := by
  induction bs with
  | nil => intro s p; exact ⟨rfl, rfl⟩
  | cons b bs ih => intro s p; exact ih (s.writeU8 p b) (p + 1)

theorem sha_moved {v n o rc : UInt64} {s t : SvmState} {top : Nat} (h : sysSha256 v n o s = .ok rc t) (w : o.toNat + 32 ≤ 2 ^ 64)
    (l : o.toNat + 32 ≤ top) : Moved top 0 Nowhere s t := by
  have wr := sha_wrote h w
  unfold sysSha256 at h
  split at h
  · cases h
  simp only [SvmStep.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨a, b⟩ := writeBytes_keeps (Sha256.hash (s.readSliceVec v n.toNat)) s o
  exact moved_of_wrote wr a b (fun x _ _ _ => by omega)

theorem result_clock {a b rc : UInt64} {s t : SvmState} {r : Option (List UInt8 × UInt8)} (h : applyPdaResult a b s r = .ok rc t) : t.slot = s.slot := by
  unfold applyPdaResult at h
  cases r with
  | none => simp only [SvmStep.ok.injEq] at h; rw [← h.2]
  | some r =>
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq] at h
    rw [← h.2]
    exact (writeBytes_keeps _ _ _).2

theorem find_clock {v n g o b rc : UInt64} {s t : SvmState} (h : sysTryFindProgramAddress v n g o b s = .ok rc t) : t.slot = s.slot := by
  unfold sysTryFindProgramAddress tryFindPdaDecoded at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [SvmStep.ok.injEq] at h; rw [← h.2]
  exact result_clock h

theorem clock_keeps {p rc : UInt64} {s t : SvmState} (h : sysGetClock p s = .ok rc t) : t.cpiHandler = s.cpiHandler ∧ t.slot = s.slot := by
  unfold sysGetClock at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  split at h
  · cases h
  cases h
  exact ⟨rfl, rfl⟩

/-! ### Small functions of the program -/

theorem acc_ok {arr i a : UInt64} {s t : SvmState} : Register.acc arr i s = .ok a t ↔ a = s.readU64 (arr + 8 * i) ∧ t = s := by
  simp only [Register.acc, load64_ok]

theorem keyAt_ok {arr i a : UInt64} {s t : SvmState} : keyAt arr i s = .ok a t ↔ a = s.readU64 (arr + 8 * i) + 8 ∧ t = s := by
  unfold keyAt
  simp only [bind_ok, acc_ok, pure_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem keyIs_ok {p w0 w1 w2 w3 : UInt64} {b : Bool} {s t : SvmState} (h : Register.keyIs p w0 w1 w2 w3 s = .ok b t) :
    t = s ∧ (b = true ↔ readPubkey s p = ⟨w0, w1, w2, w3⟩) := by
  unfold Register.keyIs at h
  obtain ⟨a0, u0, h0, h⟩ := bind_ok.mp h
  obtain ⟨e0, x0⟩ := load64_ok.mp h0
  rw [x0] at h
  obtain ⟨a1, u1, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨a2, u2, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2] at h
  obtain ⟨a3, u3, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := load64_ok.mp h3
  rw [x3] at h
  obtain ⟨eb, et⟩ := pure_ok.mp h
  rw [UInt64.add_zero] at e0
  refine ⟨et, ?_⟩
  rw [eb, e0, e1, e2, e3]
  simp only [readPubkey, Pubkey.mk.injEq, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem zeroKey_ok {p : UInt64} {b : Bool} {s t : SvmState} (h : zeroKey p s = .ok b t) : t = s ∧ (b = true ↔ readPubkey s p = Pubkey.zero) :=
  keyIs_ok h

theorem sign_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : Register.requireSignature a s = .ok u t) : t = s ∧ s.readU8 (a + 1) ≠ 0 := by
  unfold Register.requireSignature at h
  obtain ⟨b, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨eb, ex⟩ := signer_ok.mp h1
  obtain ⟨c, et⟩ := require_ok.mp h2
  rw [eb] at c
  exact ⟨et.trans ex, by simpa using c⟩

theorem writableReq_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : Register.requireWritable a s = .ok u t) : t = s ∧ s.readU8 (a + 2) ≠ 0 := by
  unfold Register.requireWritable at h
  obtain ⟨b, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨eb, ex⟩ := writable_ok.mp h1
  obtain ⟨c, et⟩ := require_ok.mp h2
  rw [eb] at c
  exact ⟨et.trans ex, by simpa using c⟩

theorem payer_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : requirePayer a s = .ok u t) :
    t = s ∧ s.readU8 (a + 1) ≠ 0 ∧ s.readU8 (a + 2) ≠ 0 := by
  unfold requirePayer at h
  obtain ⟨_, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, a1⟩ := sign_ok h1
  obtain ⟨rfl, a2⟩ := writableReq_ok h2
  exact ⟨rfl, a1, a2⟩

theorem system_ok {a : UInt64} {u : Unit} {s t : SvmState} (h : requireSystem a s = .ok u t) : t = s ∧ readPubkey s (a + 8) = Pubkey.zero := by
  unfold requireSystem at h
  obtain ⟨z, x, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := zeroKey_ok h1
  obtain ⟨c, rfl⟩ := require_ok.mp h2
  exact ⟨rfl, e.mp c⟩

/-- An account that does not exist: no data, owned by the system program. -/
def Absent (s : SvmState) (a : UInt64) : Prop := s.readU64 (a + 80) = 0 ∧ readPubkey s (a + 40) = Pubkey.zero

theorem absent_ok {a : UInt64} {b : Bool} {s t : SvmState} (h : absent a s = .ok b t) : t = s ∧ (b = true ↔ Absent s a) := by
  unfold absent at h
  obtain ⟨n, x, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := len_ok.mp h1
  obtain ⟨z, y, h2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := zeroKey_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  refine ⟨rfl, ?_⟩
  simp only [Absent, Bool.and_eq_true, beq_iff_eq, e]
  rfl

/-- The account at `a` carries the record of the program at `program`: owner, length and magic. -/
def IsRecord (s : SvmState) (a program size magic : UInt64) : Prop :=
  readPubkey s (a + 40) = readPubkey s program ∧ s.readU64 (a + 80) = size ∧ s.readU64 (a + 88) = magic

theorem record_ok {a program size magic err d : UInt64} {s t : SvmState} (h : Register.record a program size magic err s = .ok d t) :
    t = s ∧ d = a + 88 ∧ IsRecord s a program size magic := by
  unfold Register.record at h
  obtain ⟨c1, u1, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [x1] at h
  obtain ⟨_, u2, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨len, u3, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := len_ok.mp h3
  rw [x3] at h
  obtain ⟨_, u4, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, x4⟩ := require_ok.mp h4
  rw [x4] at h
  obtain ⟨m, u5, h5, h⟩ := bind_ok.mp h
  obtain ⟨e5, x5⟩ := load64_ok.mp h5
  rw [x5] at h
  obtain ⟨_, u6, h6, h⟩ := bind_ok.mp h
  obtain ⟨c6, x6⟩ := require_ok.mp h6
  rw [x6] at h
  obtain ⟨ed, et⟩ := pure_ok.mp h
  rw [e1, decide_eq_true_eq] at c2
  rw [e3, beq_iff_eq] at c4
  rw [UInt64.add_zero] at e5
  rw [e5, beq_iff_eq] at c6
  exact ⟨et, ed, c2, c4, c6⟩

/-! ### Blocks of new stack -/

theorem part_moved {p o i q len : UInt64} {n top : Nat} {u : Unit} {s t : SvmState} (h : Register.part (p + o) i q len s = .ok u t)
    (l : o.toNat + 16 * i.toNat + 16 ≤ n) (w : p.toNat + n ≤ top) (hi : top < 2 ^ 63) : Moved top 0 Nowhere s t := by
  have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e2 : (16 * i).toNat = 16 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e3 : (p + o + 16 * i).toNat = p.toNat + o.toNat + 16 * i.toNat := by rw [plus (by omega), e1, e2]
  have e : p + o + (16 * i + 8) = p + o + 16 * i + 8 := (UInt64.add_assoc _ _ _).symm
  simp only [Register.part, bind_ok, store64_ok, e] at h
  generalize p + o + 16 * i = q' at h e3
  have e8 : (q' + 8).toNat = q'.toNat + 8 := plus (by simp; omega)
  obtain ⟨_, _, rfl, rfl⟩ := h
  exact (write64_moved (top := top) (by omega) (fun x _ _ _ => by omega)).trans (write64_moved (by omega) (fun x _ _ _ => by omega))

theorem tail_moved {p : UInt64} {tag : UInt32} {bump : UInt8} {top : Nat} {u : Unit} {s t : SvmState} (h : addressTail p tag bump s = .ok u t)
    (w : p.toNat + 37 ≤ top) (hi : top < 2 ^ 63) : Moved top 0 Nowhere s t := by
  have at' (o : UInt64) (l : o.toNat ≤ 36) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have a4 := at' 4 (by decide); have a16 := at' 16 (by decide); have a24 := at' 24 (by decide)
  have a32 := at' 32 (by decide); have a36 := at' 36 (by decide)
  have n4 : (4 : UInt64).toNat = 4 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n36 : (36 : UInt64).toNat = 36 := rfl
  simp only [addressTail, bind_ok, store32_ok, store8_ok, store64_ok, UInt64.add_zero] at h
  obtain ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩ := h
  exact ((((((write32_moved (top := top) (p := p) (by omega) (fun x _ _ _ => by omega)).trans
    (write8_moved (p := p + 4) (Or.inl (by omega)))).trans
    (write64_moved (p := p + 16) (by omega) (fun x _ _ _ => by omega))).trans
    (write64_moved (p := p + 24) (by omega) (fun x _ _ _ => by omega))).trans
    (write32_moved (p := p + 32) (by omega) (fun x _ _ _ => by omega))).trans
    (write8_moved (p := p + 36) (Or.inl (by omega))))

theorem seedDiff_moved {packed seed len program target r : UInt64} {top : Nat} {s t : SvmState} (h : seedDiff packed seed len program target s = .ok r t)
    (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) : Moved top 168 Nowhere s t := by
  unfold seedDiff at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := top) al (by decide) room
  have n : (168 : UInt64).toNat = 168 := rfl
  have w : b.toNat + 168 ≤ top := by omega
  have b136 : (b + 136).toNat = b.toNat + 136 := plus (by simp; omega)
  have b4 : (b + 4).toNat = b.toNat + 4 := plus (by simp; omega)
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
  have m1 := tail_moved h1 (top := top) (by omega) hi
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  have m2 := part_moved h2 (n := 168) (by decide) w hi
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m3 := part_moved h3 (n := 168) (by decide) w hi
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  have m4 := part_moved h4 (n := 168) (by decide) w hi
  obtain ⟨_, s5, h5, h⟩ := bind_ok.mp h
  have m5 := part_moved h5 (n := 168) (by decide) w hi
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  have m6 := part_moved h6 (n := 168) (by decide) w hi
  obtain ⟨_, s7, h7, h⟩ := bind_ok.mp h
  have m7 := sha_moved h7 (top := top) (by omega) (by omega)
  obtain ⟨_, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨-, x8⟩ := require_ok.mp h8
  rw [x8] at h
  obtain ⟨c, s9, h9, h⟩ := bind_ok.mp h
  have x9 := ((pubkeyEq_ok_iff ..).mp h9).2
  have x10 : t = s9 := by split at h <;> exact (pure_ok.mp h).2
  rw [x10, x9]
  exact (((((((m0.trans m1).trans m2).trans m3).trans m4).trans m5).trans m6).trans m7)

theorem epochDiff_moved {packed key : UInt64} {epoch : UInt16} {program target r : UInt64} {top : Nat} {s t : SvmState}
    (h : epochSeedDiff packed key epoch program target s = .ok r t)
    (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top < 2 ^ 63) : Moved top 168 Nowhere s t := by
  unfold epochSeedDiff at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := top) al (by decide) room
  have n : (168 : UInt64).toNat = 168 := rfl
  have w : b.toNat + 168 ≤ top := by omega
  have b136 : (b + 136).toNat = b.toNat + 136 := plus (by simp; omega)
  have b8 : (b + 8).toNat = b.toNat + 8 := plus (by simp; omega)
  obtain ⟨_, s1, h1, h⟩ := bind_ok.mp h
  have m1 := tail_moved h1 (top := top) (by omega) hi
  obtain ⟨_, s1', h1', h⟩ := bind_ok.mp h
  have m1' : Moved top 0 Nowhere s1 s1' := by
    rw [store16_ok.mp h1']
    exact write16_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  have m2 := part_moved h2 (n := 168) (by decide) w hi
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  have m3 := part_moved h3 (n := 168) (by decide) w hi
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  have m4 := part_moved h4 (n := 168) (by decide) w hi
  obtain ⟨_, s5, h5, h⟩ := bind_ok.mp h
  have m5 := part_moved h5 (n := 168) (by decide) w hi
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  have m6 := part_moved h6 (n := 168) (by decide) w hi
  obtain ⟨_, s6', h6', h⟩ := bind_ok.mp h
  have m6' := part_moved h6' (n := 168) (by decide) w hi
  obtain ⟨_, s7, h7, h⟩ := bind_ok.mp h
  have m7 := sha_moved h7 (top := top) (by omega) (by omega)
  obtain ⟨_, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨-, x8⟩ := require_ok.mp h8
  rw [x8] at h
  obtain ⟨c, s9, h9, h⟩ := bind_ok.mp h
  have x9 := ((pubkeyEq_ok_iff ..).mp h9).2
  have x10 : t = s9 := by split at h <;> exact (pure_ok.mp h).2
  rw [x10, x9]
  exact ((((((((m0.trans m1).trans m1').trans m2).trans m3).trans m4).trans m5).trans m6).trans m6').trans m7

/-! ### The bump that a search writes -/

/-- The four bytes of a seed tag. -/
def tagBytes (t : UInt32) : List UInt8 :=
  [t.toUInt16.toUInt8, (t.toUInt16 >>> 8).toUInt8, (t >>> 16).toUInt16.toUInt8, ((t >>> 16).toUInt16 >>> 8).toUInt8]

/-- `bump` is the canonical bump of `seeds` under the program whose id is at `program`, as the runtime semantics searches
    it: the highest bump whose hash is no curve point. -/
def CanonicalBump (s : SvmState) (program : UInt64) (seeds : List UInt8) (bump : UInt8) : Prop :=
  ∃ address, tryFindPda seeds (s.readBytes program 32) = some (address, bump)

theorem bytes_congr {s t : SvmState} : ∀ (n : Nat) (p : UInt64), p.toNat + n < 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → t.mem x = s.mem x) → t.readBytes p n = s.readBytes p n
  | 0, _, _, _ => rfl
  | n + 1, p, k, h => by
    have q : (p + 1).toNat = p.toNat + 1 := plus (show p.toNat + 1 < 2 ^ 64 by omega)
    have first : t.readU8 p = s.readU8 p := h p (Nat.le_refl _) (by omega)
    have rest := bytes_congr n (p + 1) (by omega) (fun x a b => h x (by omega) (by omega))
    simp only [SvmState.readBytes, first, rest]

theorem tag_read (s : SvmState) (p : UInt64) (v : UInt32) (k : p.toNat + 4 < 2 ^ 64) : (s.writeU32 p v).readBytes p 4 = tagBytes v := by
  have ne (i j : UInt64) (li : i.toNat < 4) (lj : j.toNat < 4) (d : i.toNat ≠ j.toNat) : p + i ≠ p + j := by
    intro e
    have := congrArg UInt64.toNat e
    rw [plus (show p.toNat + i.toNat < 2 ^ 64 by omega), plus (show p.toNat + j.toNat < 2 ^ 64 by omega)] at this
    omega
  have ne0 (j : UInt64) (lj : j.toNat < 4) (d : j.toNat ≠ 0) : p ≠ p + j := by
    have := ne 0 j (by decide) lj (by simpa using d.symm)
    rwa [UInt64.add_zero] at this
  have two : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
  have s1 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  have s2 : p + 2 + 1 = p + 3 := two
  have n10 := ne0 1 (by decide) (by decide)
  have n20 := ne0 2 (by decide) (by decide)
  have n30 := ne0 3 (by decide) (by decide)
  have n12 := ne 1 2 (by decide) (by decide) (by decide)
  have n13 := ne 1 3 (by decide) (by decide) (by decide)
  have n23 := ne 2 3 (by decide) (by decide) (by decide)
  simp only [tagBytes, SvmState.readBytes, s1, s2, SvmState.readU8, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    beq_iff_eq, n10, n20, n30, n12, n13, n23, ↓reduceIte]

/-- A search that reports success has written the bump of the decoded seeds. -/
theorem search_bump {v n g a b : UInt64} {s t : SvmState} (h : sysTryFindProgramAddress v n g a b s = .ok 0 t)
    (w : a.toNat + 32 < 2 ^ 64) (apart : b.toNat < a.toNat ∨ a.toNat + 32 ≤ b.toNat) :
    ∃ seeds bump, decodeSignerSeedGroup s.mem v n.toNat = some seeds ∧ t.readU8 b = bump ∧ CanonicalBump s g seeds bump := by
  unfold sysTryFindProgramAddress at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i seeds decoded
  split at h
  · simp only [SvmStep.ok.injEq] at h; exact absurd h.1 (by decide)
  unfold tryFindPdaDecoded at h
  dsimp only at h
  cases f : tryFindPda seeds (s.readBytes g 32) with
  | none => rw [f] at h; simp only [applyPdaResult, SvmStep.ok.injEq] at h; exact absurd h.1 (by decide)
  | some r =>
    rw [f] at h
    obtain ⟨d, y⟩ := r
    have len : d.length = 32 := (tryFindPda_some_spec _ _ f).2.2.2.1
    unfold applyPdaResult at h
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq, true_and] at h
    refine ⟨seeds, y, decoded, ?_, d, f⟩
    subst h
    have out : ((s.writeU8 b y).writeBytes a d).mem b = (s.writeU8 b y).mem b :=
      SvmState.writeBytes_mem_outside _ a d b (by omega) (by omega)
    show ((s.writeU8 b y).writeBytes a d).mem b = y
    rw [out]
    simp [SvmState.writeU8]

theorem seeds_head {m : UInt64 → UInt8} {v : UInt64} {k : Nat} {r : List UInt8} (h : decodeSignerSeedGroup m v (k + 1) = some r) :
    ∃ rest, decodeSignerSeedGroup m (v + 16) k = some rest ∧ r = memReadBytes m (memReadU64 m v) (memReadU64 m (v + 8)).toNat ++ rest := by
  simp only [decodeSignerSeedGroup] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i rest e
  simp only [Option.some.injEq] at h
  exact ⟨rest, e, h.symm⟩

/-! ### The system program -/

/-- The bytes a system instruction about `payer` and `target` writes back: owner, lamports and data length of the
    target, and the lamports of the payer. -/
def Header (payer target x : Nat) : Prop := (target + 40 ≤ x ∧ x < target + 88) ∨ (payer + 72 ≤ x ∧ x < payer + 80)

/-- The data of the account at `target`, as far as a creation can give it length. -/
def Data (target x : Nat) : Prop := target + 88 ≤ x ∧ x < target + 88 + 10240

/-- The three calls to the system program that the Register makes about `payer` and `target`, as the runtime sees them
    in the memory `m`: a Transfer from the one to the other, or an Allocate or Assign of the target alone. Every account
    listed points into one of the two serialized accounts, and every account meta names a listed account. -/
structure SystemCall (m : UInt64 → UInt8) (inv : CpiInvocation) (payer target : UInt64) : Prop where
  program : memReadPubkey m inv.progKeyPtr = Pubkey.zero
  layout : ∀ info ∈ inv.infos, info.dataPtr = info.lamportsPtr + 16 ∧ info.ownerPtr = info.lamportsPtr - 32 ∧
    info.infoPtr.toNat + 56 < 2 ^ 64
  shape : (memReadU32 m inv.dataPtr = 2 ∧ inv.infos.map (·.lamportsPtr) = [payer + 72, target + 72]) ∨
    ((memReadU32 m inv.dataPtr = 8 ∨ memReadU32 m inv.dataPtr = 1) ∧ inv.infos.map (·.lamportsPtr) = [target + 72])
  metas : ∀ w ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, ∃ info ∈ inv.infos, w.pubkeyPtr = info.keyPtr

/-- ASSUMED RUNTIME RULE, proved below for the runtime's built-in system program. One of the three calls above changes no
    memory except `Header` and the data lengths in the account list of the call, and it may zero data of the target.
    It is a hypothesis of the theorems that use it, never an axiom. -/
def SystemLeaves (s : SvmState) (payer target : UInt64) : Prop :=
  Account payer → Account target → ∀ (m : UInt64 → UInt8) (inv : CpiInvocation), SystemCall m inv payer target →
    ∀ a : UInt64, ¬ Header payer.toNat target.toNat a.toNat →
      (∀ info ∈ inv.infos, a.toNat < info.infoPtr.toNat + 16 ∨ info.infoPtr.toNat + 24 ≤ a.toNat) →
      (s.cpiHandler m inv).2 a = m a ∨ (Data target.toNat a.toNat ∧ (s.cpiHandler m inv).2 a = 0)

theorem SystemLeaves.of {s t : SvmState} {payer target : UInt64} (h : SystemLeaves s payer target) (e : t.cpiHandler = s.cpiHandler) :
    SystemLeaves t payer target := by unfold SystemLeaves at *; rw [e]; exact h

/-! ### The built-in system program obeys the rule -/

theorem write64_out (m : UInt64 → UInt8) (p v a : UInt64) (k : p.toNat + 8 < 2 ^ 64) (h : a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) :
    memWriteU64 m p v a = m a := by
  have ne (i : UInt64) (l : i.toNat < 8) : (a == p + i) = false := by
    refine beq_eq_false_iff_ne.mpr fun e => ?_
    rw [e, plus (by omega)] at h
    omega
  have ne0 : (a == p) = false := by
    have := ne 0 (by decide)
    rwa [UInt64.add_zero] at this
  simp only [memWriteU64, memWriteU8, ne0, ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide),
    ne 5 (by decide), ne 6 (by decide), ne 7 (by decide), Bool.false_eq_true, ↓reduceIte]

theorem zero_out (m : UInt64 → UInt8) (p a : UInt64) (n : Nat) (k : p.toNat + n < 2 ^ 64) (h : a.toNat < p.toNat ∨ p.toNat + n ≤ a.toNat) :
    memZeroBytes m p n a = m a := by
  unfold memZeroBytes memFillBytes
  refine ite_eq_right ?_
  have := a.toNat_lt
  have := p.toNat_lt
  rw [UInt64.toNat_sub]
  omega

theorem zero_in (m : UInt64 → UInt8) (p a : UInt64) (n : Nat) (l : p.toNat ≤ a.toNat) (h : a.toNat < p.toNat + n) : memZeroBytes m p n a = 0 := by
  unfold memZeroBytes memFillBytes
  refine ite_eq_left ?_
  have := a.toNat_lt
  rw [UInt64.toNat_sub]
  omega

theorem copy_out (m : UInt64 → UInt8) (d p a : UInt64) (n : Nat) (k : d.toNat + n < 2 ^ 64) (h : a.toNat < d.toNat ∨ d.toNat + n ≤ a.toNat) :
    memCopyBytes m d p n a = m a := by
  unfold memCopyBytes
  refine ite_eq_right ?_
  have := a.toNat_lt
  have := d.toNat_lt
  rw [UInt64.toNat_sub]
  omega

theorem resolved_listed {m : UInt64 → UInt8} {infos : List CpiAccountInfo} {slots : List CpiCallerSlot} {ms : List CpiAccountMeta}
    {r : List CpiAccountInfo} (named : ∀ w ∈ ms, ∃ info ∈ infos, w.pubkeyPtr = info.keyPtr)
    (h : resolveCpiMetaInfos m infos ms slots = some r) : ∀ x ∈ r, x ∈ infos := by
  induction ms generalizing r with
  | nil =>
    simp only [resolveCpiMetaInfos, Option.some.injEq] at h
    subst h; intro x hx; cases hx
  | cons w ms ih =>
    obtain ⟨i, hi, key⟩ := named w List.mem_cons_self
    have self : memEq32 m i.keyPtr w.pubkeyPtr = true := by simp [memEq32, key]
    have some_ : (infos.find? (fun info => memEq32 m info.keyPtr w.pubkeyPtr)).isSome = true :=
      List.find?_isSome.mpr ⟨i, hi, self⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp some_
    simp only [resolveCpiMetaInfos, hj] at h
    cases rest : resolveCpiMetaInfos m infos ms slots with
    | none => rw [rest] at h; cases h
    | some tail =>
      rw [rest] at h
      simp only [Option.some.injEq] at h
      subst h
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact List.mem_of_find?_eq_some hj
      · exact ih (fun w h => named w (List.mem_cons_of_mem _ h)) rest x hx

/-- **The rule holds for the system program that the runtime semantics has built in.** -/
theorem systemLeaves_builtin {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) (payer target : UInt64) : SystemLeaves s payer target := by
  intro apayer atarget m inv call a header lens
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have p1 := apayer.1; have p2 := apayer.2; have t1 := atarget.1; have t2 := atarget.2
  have at72 (x : UInt64) (l : x.toNat < 2 ^ 62) : (x + 72).toNat = x.toNat + 72 := plus (by simp; omega)
  unfold Header at header
  -- The listed account of a lamports pointer is the payer or the target.
  have listed : ∀ x ∈ inv.infos, x.lamportsPtr = payer + 72 ∨ x.lamportsPtr = target + 72 := by
    intro x hx
    have mm : x.lamportsPtr ∈ inv.infos.map (·.lamportsPtr) := List.mem_map_of_mem hx
    rcases call.shape with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at mm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    · exact mm
    · exact Or.inr mm
  have lamports (u : UInt64 → UInt8) (v : UInt64) : ∀ x ∈ inv.infos, memWriteU64 u x.lamportsPtr v a = u a := by
    intro x hx
    rcases listed x hx with e | e <;> rw [e]
    · have := at72 payer p2
      exact write64_out _ _ _ _ (by omega) (by omega)
    · have := at72 target t2
      exact write64_out _ _ _ _ (by omega) (by omega)
  -- An Allocate or Assign lists the target alone.
  have alone : (memReadU32 m inv.dataPtr = 8 ∨ memReadU32 m inv.dataPtr = 1) → ∀ x ∈ inv.infos, x.lamportsPtr = target + 72 := by
    intro op x hx
    have mm : x.lamportsPtr ∈ inv.infos.map (·.lamportsPtr) := List.mem_map_of_mem hx
    rcases call.shape with ⟨two, -⟩ | ⟨-, e⟩
    · rcases op with op | op <;> rw [op] at two <;> exact absurd two (by decide)
    · rw [e] at mm; simpa using mm
  have zero := call.program
  simp only [memReadPubkey, Pubkey.zero, Pubkey.mk.injEq] at zero
  obtain ⟨z0, z1, z2, z3⟩ := zero
  rw [h]
  unfold defaultCpiHandler
  cases res : resolveDefaultCpiInfos m inv with
  | none => exact Or.inl rfl
  | some r =>
    have mem : ∀ x ∈ r, x ∈ inv.infos := by
      unfold resolveDefaultCpiInfos at res
      split at res
      · cases res
      · exact resolved_listed call.metas res
    have system : ((memReadU64 m inv.progKeyPtr ||| memReadU64 m (inv.progKeyPtr + 8) ||| memReadU64 m (inv.progKeyPtr + 16) |||
        memReadU64 m (inv.progKeyPtr + 24)) == 0) = true := by rw [z0, z1, z2, z3]; rfl
    simp only [system, ↓reduceIte]
    split
    · exact Or.inl rfl
    split
    · -- Transfer
      split
      · exact Or.inl rfl
      split
      · rename_i src dst rest
        split
        · exact Or.inl rfl
        split
        · exact Or.inl rfl
        split
        · exact Or.inl rfl
        refine Or.inl ?_
        have hs := mem src List.mem_cons_self
        have hd := mem dst (List.mem_cons_of_mem _ List.mem_cons_self)
        exact (lamports _ _ dst hd).trans (lamports _ _ src hs)
      · exact Or.inl rfl
    split
    · -- Allocate
      rename_i op8
      have op : memReadU32 m inv.dataPtr = 8 := eq_of_beq op8
      split
      · exact Or.inl rfl
      split
      · rename_i x rest
        split
        · exact Or.inl rfl
        rename_i ok
        have hx := mem x List.mem_cons_self
        have el := alone (Or.inl op) x hx
        have ed := (call.layout x hx).1
        have small : (memReadU64 m (inv.dataPtr + 4)).toNat ≤ 10240 := by
          simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at ok
          have big := ok.1.1.2
          exact Nat.le_of_not_lt (fun c => big (UInt64.lt_iff_toNat_lt.mpr c))
        have e72 := at72 target t2
        have e88 : x.dataPtr.toNat = target.toNat + 88 := by
          rw [ed, el, UInt64.add_assoc]; exact plus (show target.toNat + 88 < 2 ^ 64 by omega)
        have e80 : (x.lamportsPtr + 8).toNat = target.toNat + 80 := by
          rw [el, UInt64.add_assoc]; exact plus (show target.toNat + 80 < 2 ^ 64 by omega)
        have len := lens x hx
        have cell := (call.layout x hx).2.2
        have e16 : (x.infoPtr + 16).toNat = x.infoPtr.toNat + 16 := plus (show x.infoPtr.toNat + 16 < 2 ^ 64 by omega)
        have before : ∀ v, memWriteU64 (memWriteU64 m (x.infoPtr + 16) v) (x.lamportsPtr + 8) v a = m a := fun v =>
          (write64_out _ _ _ _ (by omega) (by omega)).trans (write64_out _ _ _ _ (by omega) (by omega))
        by_cases inside : x.dataPtr.toNat ≤ a.toNat ∧ a.toNat < x.dataPtr.toNat + (memReadU64 m (inv.dataPtr + 4)).toNat
        · refine Or.inr ⟨?_, zero_in _ _ _ _ inside.1 inside.2⟩
          unfold Data; omega
        · exact Or.inl ((zero_out _ _ _ _ (by omega) (by omega)).trans (before _))
      · exact Or.inl rfl
    split
    · -- Assign
      rename_i op1
      have op : memReadU32 m inv.dataPtr = 1 := eq_of_beq op1
      split
      · exact Or.inl rfl
      split
      · rename_i x rest
        split
        · exact Or.inl rfl
        split
        · exact Or.inl rfl
        refine Or.inl ?_
        have hx := mem x List.mem_cons_self
        have el := alone (Or.inr op) x hx
        have e72 := at72 target t2
        have eo : x.ownerPtr.toNat = target.toNat + 40 := by
          have q : target + 72 - 32 = target + 40 := by
            rw [show target + 72 = target + 40 + 32 by rw [UInt64.add_assoc]; rfl, UInt64.add_sub_cancel]
          rw [(call.layout x hx).2.1, el, q]
          exact plus (show target.toNat + 40 < 2 ^ 64 by omega)
        exact copy_out _ _ _ _ _ (by omega) (by omega)
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- Every byte after a call is the byte before it or the byte the called program returned. -/
theorem call_byte {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) (a : UInt64) :
    t.mem a = s.mem a ∨ t.mem a = (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 a := by
  unfold callOf
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h
                dsimp only
                split
                · exact Or.inr rfl
                · exact Or.inl rfl

/-- Bytes of the data of `target` that are not zero in `s`. -/
def Dirty (s : SvmState) (target : UInt64) (x : Nat) : Prop := Data target.toNat x ∧ ∃ a : UInt64, a.toNat = x ∧ s.mem a ≠ 0

/-- What a creation may change, counted from the state `s`: the headers, and data of the target that was not zero. -/
def Created (s : SvmState) (payer target : UInt64) (x : Nat) : Prop := Header payer.toNat target.toNat x ∨ Dirty s target x

/-- A byte that is zero is not among the dirty ones. -/
theorem not_dirty {s : SvmState} {target a : UInt64} (z : s.mem a = 0) : ¬ Dirty s target a.toNat :=
  fun ⟨_, _, e, n⟩ => n (UInt64.toNat_inj.mp e ▸ z)

/-- A creation step after another: what was zero stays zero, so both are counted from the first state. -/
theorem Moved.then_created {top j k : Nat} {payer target : UInt64} {s t u : SvmState} (a : Moved top j (Created s payer target) s t)
    (b : Moved top k (Created t payer target) t u) : Moved top (j + k) (Created s payer target) s u := by
  refine a.trans (b.weaken (Nat.le_refl _) (Nat.le_refl _) (fun x hx z => ?_))
  rcases z with z | ⟨d, y, e, nz⟩
  · exact Or.inl z
  · refine Classical.byContradiction fun n => ?_
    have same := a.mem y (by rw [e]; exact hx) (by rw [e]; exact n)
    exact n (Or.inr ⟨d, y, e, by rw [← same]; exact nz⟩)

/-- One accepted call to the system program. -/
theorem sys_moved {ix infos n seeds q rc payer target : UInt64} {s t : SvmState} {top : Nat} (h : sysInvokeSignedC ix infos n seeds q s = .ok rc t)
    (z : (rc == 0) = true) (call : SystemCall s.mem (callOf s ix infos n seeds q) payer target) (leaves : SystemLeaves s payer target)
    (apayer : Account payer) (atarget : Account target)
    (named : ∀ info ∈ decodeCpiInfos s.mem infos n.toNat, info.infoPtr.toNat + 56 ≤ top) :
    Moved top 0 (Created s payer target) s t := by
  obtain ⟨-, sp⟩ := call_recorded h (eq_of_beq z)
  refine ⟨fun a ha no => ?_, by rw [sp]; exact Nat.le_refl _, by rw [sp]; exact Nat.le_refl _, call_handler h,
    (sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ h).2.1⟩
  have il : (callOf s ix infos n seeds q).infos = decodeCpiInfos s.mem infos n.toNat := rfl
  have rule := leaves apayer atarget s.mem _ call a (fun x => no (Or.inl x)) (fun info m => Or.inr (by
    rw [il] at m
    have := named info m
    omega))
  rcases call_byte h a with e | e
  · exact e
  · rcases rule with r | ⟨d, r⟩
    · exact e.trans r
    · have zero : s.mem a = 0 := Classical.byContradiction fun c => no (Or.inr ⟨d, a, rfl, c⟩)
      rw [e, r, zero]

/-- The description of an account that goes with a call, in full: the four pointers into the serialized account. -/
theorem info_full {p a : UInt64} {u : Unit} {s t : SvmState} (h : CPI.writeAccountInfo p a s = .ok u t) (k : p.toNat + 56 < 2 ^ 64) :
    t.readU64 p = a + 8 ∧ t.readU64 (p + 8) = a + 72 ∧ t.readU64 (p + 24) = a + 88 ∧ t.readU64 (p + 32) = a + 40 := by
  have r8' {q : UInt64} {v : UInt8} {x y : SvmState} : rawLoadU8 q x = .ok v y ↔ v = x.readU8 q ∧ y = x := by simp [rawLoadU8, eq_comm]
  steps [CPI.writeAccountInfo, r8'] at h
  subst h
  have e (o : UInt64) (l : o.toNat ≤ 56) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e8 : (p + 8).toNat = p.toNat + 8 := e 8 (by decide); have e16 : (p + 16).toNat = p.toNat + 16 := e 16 (by decide)
  have e24 : (p + 24).toNat = p.toNat + 24 := e 24 (by decide); have e32 : (p + 32).toNat = p.toNat + 32 := e 32 (by decide)
  have e40 : (p + 40).toNat = p.toNat + 40 := e 40 (by decide); have e48 : (p + 48).toNat = p.toNat + 48 := e 48 (by decide)
  have e49 : (p + 49).toNat = p.toNat + 49 := e 49 (by decide); have e50 : (p + 50).toNat = p.toNat + 50 := e 50 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
    rfl
  · rw [(wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [(wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
    rfl
  · rw [(wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
    rfl

theorem info_at {u : SvmState} {p : UInt64} : ∀ info ∈ decodeCpiInfos u.mem p 1, info.infoPtr = p ∧ info.lamportsPtr = u.readU64 (p + 8) := by
  intro info h
  simp only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem info_two {u : SvmState} {p : UInt64} : ∀ info ∈ decodeCpiInfos u.mem p 2,
    (info.infoPtr = p ∧ info.lamportsPtr = u.readU64 (p + 8)) ∨ (info.infoPtr = p + 56 ∧ info.lamportsPtr = u.readU64 (p + 56 + 8)) := by
  intro info h
  simp only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> subst h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Steps that leave the id of the system program where it is. -/
theorem zero_stays {s t : SvmState} {top k : Nat} {A : Nat → Prop} (m : Moved top k A s t) {sys : UInt64} (z : readPubkey s (sys + 8) = Pubkey.zero)
    (h : top ≤ (sys + 8).toNat) (w : (sys + 8).toNat + 32 ≤ 2 ^ 64) (n : ∀ x, (sys + 8).toNat ≤ x → x < (sys + 8).toNat + 32 → ¬ A x) :
    readPubkey t (sys + 8) = Pubkey.zero := (m.key h w n).trans z

/-- Where the accounts of a creation lie: in the region of the accounts, and the id of the system program is no byte
    that the creation writes back. -/
structure Parties (s : SvmState) (payer target system : UInt64) : Prop where
  apayer : Account payer
  atarget : Account target
  asystem : Account system
  key : readPubkey s (system + 8) = Pubkey.zero
  apart : ∀ x, system.toNat + 8 ≤ x → x < system.toNat + 40 → ¬ (Header payer.toNat target.toNat x ∨ Data target.toNat x)

theorem Parties.after {s t u : SvmState} {payer target system : UInt64} {top k : Nat} (p : Parties s payer target system)
    (m : Moved top k (Created u payer target) s t) (h : top ≤ ACC_MEM_LO.toNat) : Parties t payer target system := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := p.asystem.1; have a2 := p.asystem.2
  have e : (system + 8).toNat = system.toNat + 8 := plus (by simp; omega)
  exact { p with key := zero_stays m p.key (by omega) (by omega) (fun x a b z => p.apart x (by omega) (by omega) (by
    rcases z with z | z
    · exact Or.inl z
    · exact Or.inr z.1)) }

theorem meta_clock {p a : UInt64} {w g : UInt8} {u : Unit} {s t : SvmState} (h : CPI.writeMeta p a w g s = .ok u t) : t.slot = s.slot := by
  steps [CPI.writeMeta] at h
  subst h; rfl

theorem info_clock {p a : UInt64} {u : Unit} {s t : SvmState} (h : CPI.writeAccountInfo p a s = .ok u t) : t.slot = s.slot := by
  have r8' {q : UInt64} {v : UInt8} {x y : SvmState} : rawLoadU8 q x = .ok v y ↔ v = x.readU8 q ∧ y = x := by simp [rawLoadU8, eq_comm]
  steps [CPI.writeAccountInfo, r8'] at h
  subst h; rfl

theorem head_clock {p a b c d e : UInt64} {u : Unit} {s t : SvmState} (h : CPI.writeInstruction p a b c d e s = .ok u t) : t.slot = s.slot := by
  steps [CPI.writeInstruction] at h
  subst h; rfl

theorem Moved.created_before {top j : Nat} {payer target : UInt64} {s t : SvmState} (a : Moved top j Nowhere s t) {x : Nat}
    (hx : top ≤ x) (z : Created t payer target x) : Created s payer target x := by
  rcases z with z | ⟨d, y, e, nz⟩
  · exact Or.inl z
  · exact Or.inr ⟨d, y, e, by rw [← a.mem y (by rw [e]; exact hx) (fun z => z)]; exact nz⟩

/-- A creation step after steps on the stack is counted from the state before them. -/
theorem Moved.after_quiet {top j k : Nat} {payer target : UInt64} {s t u : SvmState} (a : Moved top j Nowhere s t)
    (b : Moved top k (Created t payer target) t u) : Moved top (j + k) (Created s payer target) s u :=
  a.quiet.trans (b.weaken (Nat.le_refl _) (Nat.le_refl _) (fun _ hx z => a.created_before hx z))

/-- An Allocate or an Assign of `target` as the Register lays it out in a block `b` of its stack. -/
theorem single_call {b payer target : UInt64} {u : SvmState} {seeds k : UInt64} (w : b.toNat + 152 < 2 ^ 64)
    (program : memReadPubkey u.mem (u.readU64 b) = Pubkey.zero) (metas : u.readU64 (b + 8) = b + 40) (count : u.readU64 (b + 16) = 1)
    (data : u.readU64 (b + 24) = b + 112) (opcode : u.readU32 (b + 112) = 8 ∨ u.readU32 (b + 112) = 1)
    (named : u.readU64 (b + 40) = target + 8)
    (key : u.readU64 (b + 56) = target + 8) (lamports : u.readU64 (b + 56 + 8) = target + 72)
    (body : u.readU64 (b + 56 + 24) = target + 88) (owner : u.readU64 (b + 56 + 32) = target + 40) :
    SystemCall u.mem (callOf u b (b + 56) 1 seeds k) payer target := by
  have il : (callOf u b (b + 56) 1 seeds k).infos =
      [{ infoPtr := b + 56, keyPtr := u.readU64 (b + 56), lamportsPtr := u.readU64 (b + 56 + 8),
         dataLen := u.readU64 (b + 56 + 16), dataPtr := u.readU64 (b + 56 + 24), ownerPtr := u.readU64 (b + 56 + 32),
         isSigner := u.mem (b + 56 + 48) != 0, isWritable := u.mem (b + 56 + 49) != 0 }] := rfl
  have kp : (callOf u b (b + 56) 1 seeds k).progKeyPtr = u.readU64 b := rfl
  have mp : (callOf u b (b + 56) 1 seeds k).metasPtr = u.readU64 (b + 8) := rfl
  have ml : (callOf u b (b + 56) 1 seeds k).metasLen = u.readU64 (b + 16) := rfl
  have dp : (callOf u b (b + 56) 1 seeds k).dataPtr = u.readU64 (b + 24) := rfl
  have shift : target + 72 - 32 = target + 40 := by
    rw [show target + 72 = target + 40 + 32 by rw [UInt64.add_assoc]; rfl, UInt64.add_sub_cancel]
  have past : target + 72 + 16 = target + 88 := by rw [UInt64.add_assoc]; rfl
  have b56 : (b + 56).toNat = b.toNat + 56 := plus (show b.toNat + 56 < 2 ^ 64 by omega)
  refine ⟨by rw [kp]; exact program, fun x hx => ?_, Or.inr ⟨by rw [dp, data]; exact opcode, ?_⟩, fun m hm => ?_⟩
  · rw [il] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨by simp only [body, lamports, past], by simp only [owner, lamports, shift], by simp only [b56]; omega⟩
  · rw [il]; simp only [List.map_cons, List.map_nil, lamports]
  · rw [mp, ml, metas, count] at hm
    have one : (1 : UInt64).toNat = 1 := rfl
    simp only [one, decodeCpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact ⟨_, by rw [il]; exact List.mem_cons_self, named.trans key.symm⟩

theorem transfer_moved {system payer target amount : UInt64} {s t : SvmState} {u : Unit} {top : Nat}
    (h : systemTransfer system payer target amount s = .ok u t) (p : Parties s payer target system)
    (leaves : SystemLeaves s payer target) (room : 200 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    Moved top 200 (Created s payer target) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi' : top < 2 ^ 63 := by omega
  unfold systemTransfer at h
  obtain ⟨b, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by simp; omega)
  have n : (200 : UInt64).toNat = 200 := rfl
  have ad (o : UInt64) (l : o.toNat ≤ 199) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have b56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [UInt64.add_assoc]; exact ad 56 (by decide)
  have b72 : (b + 72).toNat = b.toNat + 72 := ad 72 (by decide)
  have b128 : (b + 72 + 56).toNat = b.toNat + 128 := by rw [UInt64.add_assoc]; exact ad 128 (by decide)
  have b184 : (b + 184).toNat = b.toNat + 184 := ad 184 (by decide)
  have b188 : (b + 184 + 4).toNat = b.toNat + 188 := by rw [UInt64.add_assoc]; exact ad 188 (by decide)
  have w : b.toNat + 200 ≤ s.stackSp.toNat := by omega
  obtain ⟨_, s1, d1, h⟩ := bind_ok.mp h
  have m1 : Moved s.stackSp.toNat 0 Nowhere s0 s1 := by
    rw [store32_ok.mp d1, UInt64.add_zero]; exact write32_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s2, d2, h⟩ := bind_ok.mp h
  have m2 : Moved s.stackSp.toNat 0 Nowhere s1 s2 := by
    rw [store64_ok.mp d2]; exact write64_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s3, d3, h⟩ := bind_ok.mp h
  obtain ⟨-, w3⟩ := entry_ok d3 (by omega)
  have m3 : Moved s.stackSp.toNat 0 Nowhere s2 s3 :=
    moved_of_wrote w3 (handler_ok d3) (meta_clock d3) (fun x _ _ _ => by omega)
  obtain ⟨_, s4, d4, h⟩ := bind_ok.mp h
  obtain ⟨-, w4⟩ := entry_ok d4 (by omega)
  have m4 : Moved s.stackSp.toNat 0 Nowhere s3 s4 :=
    moved_of_wrote w4 (handler_ok d4) (meta_clock d4) (fun x _ _ _ => by omega)
  obtain ⟨_, s5, d5, h⟩ := bind_ok.mp h
  obtain ⟨i5, w5⟩ := info_ok d5 (by omega)
  have m5 : Moved s.stackSp.toNat 0 Nowhere s4 s5 := moved_of_wrote w5 (handler_ok d5) (info_clock d5) (fun x _ _ _ => by omega)
  obtain ⟨_, s6, d6, h⟩ := bind_ok.mp h
  obtain ⟨i6, w6⟩ := info_ok d6 (by omega)
  have m6 : Moved s.stackSp.toNat 0 Nowhere s5 s6 := moved_of_wrote w6 (handler_ok d6) (info_clock d6) (fun x _ _ _ => by omega)
  obtain ⟨_, s7, d7, h⟩ := bind_ok.mp h
  obtain ⟨hd, w7⟩ := head_ok d7 (by omega)
  have m7 : Moved s.stackSp.toNat 0 Nowhere s6 s7 :=
    moved_of_wrote w7 (handler_ok d7) (head_clock d7) (fun x _ _ _ => by omega)
  obtain ⟨rc, s8, call, h⟩ := bind_ok.mp h
  obtain ⟨z, rfl⟩ := require_ok.mp h
  have all := ((((((m0.trans m1).trans m2).trans m3).trans m4).trans m5).trans m6).trans m7
  have p7 : Parties s7 payer target system := p.after (all.quiet (A := Created s payer target)) (by omega)
  have s1' := p.asystem.1; have s2' := p.asystem.2
  have e8 : (system + 8).toNat = system.toNat + 8 := plus (by simp; omega)
  -- The two listed accounts, as the last state before the call has them.
  have f5 := info_full d5 (by omega)
  have f6 := info_full d6 (by omega)
  have keep {p : UInt64} (l : b.toNat + 72 ≤ p.toNat) (h : p.toNat + 8 ≤ b.toNat + 128) : s7.readU64 p = s5.readU64 p :=
    (w7.r64 (by omega) (by omega)).trans (w6.r64 (by omega) (by omega))
  have keep' {p : UInt64} (l : b.toNat + 128 ≤ p.toNat) (h : p.toNat + 8 ≤ b.toNat + 184) : s7.readU64 p = s6.readU64 p :=
    w7.r64 (by omega) (by omega)
  have at72 (o : UInt64) (l : o.toNat ≤ 40) : (b + 72 + o).toNat = b.toNat + 72 + o.toNat := by
    rw [plus (by omega), b72]
  have at128 (o : UInt64) (l : o.toNat ≤ 40) : (b + 72 + 56 + o).toNat = b.toNat + 128 + o.toNat := by
    rw [plus (by omega), b128]
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have x0 : s7.readU64 (b + 72) = payer + 8 := (keep (by omega) (by omega)).trans f5.1
  have x1 : s7.readU64 (b + 72 + 8) = payer + 72 :=
    (keep (by rw [at72 8 (by decide)]; omega) (by rw [at72 8 (by decide)]; omega)).trans f5.2.1
  have x3 : s7.readU64 (b + 72 + 24) = payer + 88 :=
    (keep (by rw [at72 24 (by decide)]; omega) (by rw [at72 24 (by decide)]; omega)).trans f5.2.2.1
  have x4 : s7.readU64 (b + 72 + 32) = payer + 40 :=
    (keep (by rw [at72 32 (by decide)]; omega) (by rw [at72 32 (by decide)]; omega)).trans f5.2.2.2
  have y0 : s7.readU64 (b + 72 + 56) = target + 8 := (keep' (by omega) (by omega)).trans f6.1
  have y1 : s7.readU64 (b + 72 + 56 + 8) = target + 72 :=
    (keep' (by rw [at128 8 (by decide)]; omega) (by rw [at128 8 (by decide)]; omega)).trans f6.2.1
  have y3 : s7.readU64 (b + 72 + 56 + 24) = target + 88 :=
    (keep' (by rw [at128 24 (by decide)]; omega) (by rw [at128 24 (by decide)]; omega)).trans f6.2.2.1
  have y4 : s7.readU64 (b + 72 + 56 + 32) = target + 40 :=
    (keep' (by rw [at128 32 (by decide)]; omega) (by rw [at128 32 (by decide)]; omega)).trans f6.2.2.2
  -- The account metas, written before the descriptions of the accounts.
  have q16 : (b + 40 + 16).toNat = b.toNat + 56 := b56
  have meta1 : s7.readU64 (b + 40) = payer + 8 := by
    refine (w7.r64 (by omega) (by omega)).trans ((w6.r64 (by omega) (by omega)).trans ((w5.r64 (by omega) (by omega)).trans ?_))
    exact (w4.r64 (by omega) (by omega)).trans (entry_ok d3 (by omega)).1.1
  have meta2 : s7.readU64 (b + 40 + 16) = target + 8 := by
    refine (w7.r64 (by omega) (by omega)).trans ((w6.r64 (by omega) (by omega)).trans ((w5.r64 (by omega) (by omega)).trans ?_))
    exact (entry_ok d4 (by omega)).1.1
  -- The opcode, written first.
  have b184' : (b + 184).toNat + 4 < 2 ^ 64 := by omega
  have op : s7.readU32 (b + 184) = 2 := by
    have first : s1.readU32 (b + 184) = 2 := by
      rw [store32_ok.mp d1, UInt64.add_zero, LeanSVM.Verify.readU32_writeU32_same]
    have later : ∀ x : UInt64, b.toNat + 184 ≤ x.toNat → x.toNat < b.toNat + 188 → s7.mem x = s1.mem x := by
      intro x l u
      have q2 : s2.mem x = s1.mem x := by
        rw [store64_ok.mp d2]; exact (wrote64 _ (by omega)).mem x (by omega)
      exact (w7.mem x (by omega)).trans ((w6.mem x (by omega)).trans ((w5.mem x (by omega)).trans
        ((w4.mem x (by omega)).trans ((w3.mem x (by omega)).trans q2))))
    exact (read32_same (by omega) (fun x l u => later x (by omega) (by omega))).trans first
  have listed : (callOf s7 (b) (b + 72) 2 0 0).infos = decodeCpiInfos s7.mem (b + 72) 2 := rfl
  have sent : Moved s.stackSp.toNat 0 (Created s7 payer target) s7 t := by
    refine sys_moved call z ?_ (leaves.of all.handler) p.apayer p.atarget (fun info m => ?_)
    · have kp : (callOf s7 b (b + 72) 2 0 0).progKeyPtr = s7.readU64 b := rfl
      have mp : (callOf s7 b (b + 72) 2 0 0).metasPtr = s7.readU64 (b + 8) := rfl
      have ml : (callOf s7 b (b + 72) 2 0 0).metasLen = s7.readU64 (b + 16) := rfl
      have dp : (callOf s7 b (b + 72) 2 0 0).dataPtr = s7.readU64 (b + 24) := rfl
      have il : (callOf s7 b (b + 72) 2 0 0).infos =
          [{ infoPtr := b + 72, keyPtr := s7.readU64 (b + 72), lamportsPtr := s7.readU64 (b + 72 + 8),
             dataLen := s7.readU64 (b + 72 + 16), dataPtr := s7.readU64 (b + 72 + 24), ownerPtr := s7.readU64 (b + 72 + 32),
             isSigner := s7.mem (b + 72 + 48) != 0, isWritable := s7.mem (b + 72 + 49) != 0 },
           { infoPtr := b + 72 + 56, keyPtr := s7.readU64 (b + 72 + 56), lamportsPtr := s7.readU64 (b + 72 + 56 + 8),
             dataLen := s7.readU64 (b + 72 + 56 + 16), dataPtr := s7.readU64 (b + 72 + 56 + 24),
             ownerPtr := s7.readU64 (b + 72 + 56 + 32), isSigner := s7.mem (b + 72 + 56 + 48) != 0,
             isWritable := s7.mem (b + 72 + 56 + 49) != 0 }] := rfl
      have shift (x : UInt64) : x + 72 - 32 = x + 40 := by
        rw [show x + 72 = x + 40 + 32 by rw [UInt64.add_assoc]; rfl, UInt64.add_sub_cancel]
      have roles : target + 72 - 32 = target + 40 ∧ payer + 72 - 32 = payer + 40 := ⟨shift _, shift _⟩
      have data_ (x : UInt64) : x + 72 + 16 = x + 88 := by rw [UInt64.add_assoc]; rfl
      refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩, ?_⟩
      · rw [kp, hd.1]; exact p7.key
      · intro x hx
        rw [il] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx <;> subst hx
        · exact ⟨by simp only [x3, x1, data_], by simp only [x4, x1, roles.2], by simp only [b72]; omega⟩
        · exact ⟨by simp only [y3, y1, data_], by simp only [y4, y1, roles.1], by simp only [b128]; omega⟩
      · rw [dp, hd.2.2.2.1]; exact op
      · rw [il]; simp only [List.map_cons, List.map_nil, x1, y1]
      · intro w hw
        rw [mp, ml, hd.2.1, hd.2.2.1] at hw
        have two : (2 : UInt64).toNat = 2 := rfl
        simp only [two, decodeCpiMetas, List.mem_cons, List.not_mem_nil, or_false] at hw
        rw [il]
        rcases hw with hw | hw <;> subst hw
        · exact ⟨_, List.mem_cons_self, meta1.trans x0.symm⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, meta2.trans y0.symm⟩
    · rcases info_two info m with ⟨a, -⟩ | ⟨a, -⟩
      · rw [a, b72]; omega
      · rw [a, b128]; omega
  have before : Moved s.stackSp.toNat 200 (Created s payer target) s s7 := all.quiet
  have from_s : Moved s.stackSp.toNat 0 (Created s payer target) s7 t := by
    refine sent.weaken (Nat.le_refl _) (Nat.le_refl _) (fun x hx c => ?_)
    rcases c with c | ⟨d, y, e, nz⟩
    · exact Or.inl c
    · exact Or.inr ⟨d, y, e, by rw [← all.mem y (by rw [e]; exact hx) (fun z => z)]; exact nz⟩
  exact ((before.trans from_s).weaken sp (by omega) (fun _ _ h => h))


end PerpUpG0004.RegisterSteps
