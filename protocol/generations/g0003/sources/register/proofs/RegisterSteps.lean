/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Steps of the Register's handlers: which memory above a bound each of them can change, and what the creation of an
  account through the system program leaves behind.
-/
import PerpUpG0003.Register.Market
import PerpUpG0003.Payment

namespace PerpUpG0003.RegisterSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0003.Register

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

/-! ### The system program -/

/-- The bytes a system instruction about `payer` and `target` writes back: owner, lamports and data length of the
    target, and the lamports of the payer. -/
def Header (payer target x : Nat) : Prop := (target + 40 ≤ x ∧ x < target + 88) ∨ (payer + 72 ≤ x ∧ x < payer + 80)

/-- ASSUMED RUNTIME RULE. A call to the program with the zero id, the system program, that is handed no account but
    `payer` and `target` changes no memory except `Header` and the data lengths in the account list of the call. In
    particular it writes no account data: the data of a new account stays the zeros the loader put there. It is a
    hypothesis of the theorems that use it, never an axiom. -/
def SystemLeaves (s : SvmState) (payer target : UInt64) : Prop :=
  ∀ (m : UInt64 → UInt8) (inv : CpiInvocation), memReadPubkey m inv.progKeyPtr = Pubkey.zero →
    (∀ info ∈ inv.infos, info.lamportsPtr = payer + 72 ∨ info.lamportsPtr = target + 72) →
    ∀ a : UInt64, ¬ Header payer.toNat target.toNat a.toNat →
      (∀ info ∈ inv.infos, a.toNat < info.infoPtr.toNat + 16 ∨ info.infoPtr.toNat + 24 ≤ a.toNat) → (s.cpiHandler m inv).2 a = m a

/-- The rule can be met: a called program that changes nothing satisfies it. -/
theorem systemLeaves_of_idle {s : SvmState} (h : ∀ m inv, s.cpiHandler m inv = (0, m)) (payer target : UInt64) : SystemLeaves s payer target :=
  fun m inv _ _ a _ _ => by rw [h]

theorem SystemLeaves.of {s t : SvmState} {payer target : UInt64} (h : SystemLeaves s payer target) (e : t.cpiHandler = s.cpiHandler) :
    SystemLeaves t payer target := by unfold SystemLeaves at *; rw [e]; exact h

/-- One accepted call to the system program. -/
theorem sys_moved {ix infos n seeds q rc payer target : UInt64} {s t : SvmState} {top : Nat} (h : sysInvokeSignedC ix infos n seeds q s = .ok rc t)
    (z : (rc == 0) = true) (prog : memReadPubkey s.mem (s.readU64 ix) = Pubkey.zero) (leaves : SystemLeaves s payer target)
    (named : ∀ info ∈ decodeCpiInfos s.mem infos n.toNat,
      (info.lamportsPtr = payer + 72 ∨ info.lamportsPtr = target + 72) ∧ info.infoPtr.toNat + 56 ≤ top) :
    Moved top 0 (Header payer.toNat target.toNat) s t := by
  obtain ⟨-, sp⟩ := call_recorded h (eq_of_beq z)
  refine ⟨fun a ha no => call_same h ?_, by rw [sp]; exact Nat.le_refl _, by rw [sp]; exact Nat.le_refl _, call_handler h,
    (sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ h).2.1⟩
  have kp : (callOf s ix infos n seeds q).progKeyPtr = s.readU64 ix := rfl
  have il : (callOf s ix infos n seeds q).infos = decodeCpiInfos s.mem infos n.toNat := rfl
  generalize callOf s ix infos n seeds q = inv at kp il ⊢
  refine leaves s.mem inv (by rw [kp]; exact prog) (fun info m => ?_) a no (fun info m => Or.inr ?_)
  · rw [il] at m; exact (named info m).1
  · rw [il] at m
    have := (named info m).2
    omega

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
  apart : ∀ x, system.toNat + 8 ≤ x → x < system.toNat + 40 → ¬ Header payer.toNat target.toNat x

theorem Parties.after {s t : SvmState} {payer target system : UInt64} {top k : Nat} (p : Parties s payer target system)
    (m : Moved top k (Header payer.toNat target.toNat) s t) (h : top ≤ ACC_MEM_LO.toNat) : Parties t payer target system := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := p.asystem.1; have a2 := p.asystem.2
  have e : (system + 8).toNat = system.toNat + 8 := plus (by simp; omega)
  exact { p with key := zero_stays m p.key (by omega) (by omega) (fun x a b => p.apart x (by omega) (by omega)) }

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

theorem transfer_moved {system payer target amount : UInt64} {s t : SvmState} {u : Unit} {top : Nat}
    (h : systemTransfer system payer target amount s = .ok u t) (p : Parties s payer target system)
    (leaves : SystemLeaves s payer target) (room : 200 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    Moved top 200 (Header payer.toNat target.toNat) s t := by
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
  have p7 : Parties s7 payer target system := p.after (all.quiet (A := Header payer.toNat target.toNat)) (by omega)
  have s1' := p.asystem.1; have s2' := p.asystem.2
  have e8 : (system + 8).toNat = system.toNat + 8 := plus (by simp; omega)
  have l1 : s7.readU64 (b + 72 + 8) = payer + 72 :=
    (w7.r64 (by rw [plus (by simp; omega), b72]; simp) (by rw [plus (by simp; omega), b72]; simp; omega)).trans
      ((w6.r64 (by rw [plus (by simp; omega), b72, b128]; simp) (by rw [plus (by simp; omega), b72]; simp; omega)).trans i5)
  have l2 : s7.readU64 (b + 72 + 56 + 8) = target + 72 :=
    (w7.r64 (by rw [plus (by simp; omega), b128]; simp) (by rw [plus (by simp; omega), b128]; simp; omega)).trans i6
  have sent : Moved s.stackSp.toNat 0 (Header payer.toNat target.toNat) s7 t := by
    refine sys_moved call z ?_ (leaves.of all.handler) (fun info m => ?_)
    · rw [hd.1]; exact p7.key
    · rcases info_two info m with ⟨a, c⟩ | ⟨a, c⟩
      · exact ⟨Or.inl (c.trans l1), by rw [a, b72]; omega⟩
      · exact ⟨Or.inr (c.trans l2), by rw [a, b128]; omega⟩
  exact (((all.quiet).trans sent).weaken sp (by omega) (fun _ _ h => h))


end PerpUpG0003.RegisterSteps
