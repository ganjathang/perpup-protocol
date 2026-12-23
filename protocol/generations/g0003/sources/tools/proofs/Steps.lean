/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  How single steps of lean-svm act on the state: what an accepted step says about the memory it read, which memory it
  can have changed, and what a cross-program call leaves behind. The proofs about instruction handlers build on it.
-/
import LeanSVM
import LeanSVM.Verify.Memory
import LeanSVM.Verify.Specs

namespace PerpUpG0003.Steps

open LeanSVM LeanSVM.Verify

/-! ### Accepted steps -/

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {b : β} :
    (m >>= f) s = .ok b t ↔ ∃ a u, m s = .ok a u ∧ f a u = .ok b t := by
  show SolanaM.bind m f s = _ ↔ _
  unfold SolanaM.bind
  cases m s <;> simp [and_assoc]

theorem pure_ok {α : Type} {a b : α} {s t : SvmState} : (pure a : SolanaM α) s = .ok b t ↔ b = a ∧ t = s := by
  show SolanaM.pure a s = _ ↔ _
  simp [SolanaM.pure, eq_comm]

theorem require_ok {c : Bool} {e : UInt64} {u : Unit} {s t : SvmState} : SolanaM.require c e s = .ok u t ↔ c = true ∧ t = s := by
  cases c <;> simp [SolanaM.require, SolanaM.fail, SolanaM.pure, eq_comm]

theorem load8_ok {p o : UInt64} {b : UInt8} {s t : SvmState} : loadU8 p o s = .ok b t ↔ b = s.readU8 (p + o) ∧ t = s := by
  simp [loadU8, rawLoadU8, eq_comm]
theorem load16_ok {p o : UInt64} {b : UInt16} {s t : SvmState} : loadU16 p o s = .ok b t ↔ b = s.readU16 (p + o) ∧ t = s := by
  simp [loadU16, rawLoadU16, eq_comm]
theorem load32_ok {p o : UInt64} {b : UInt32} {s t : SvmState} : loadU32 p o s = .ok b t ↔ b = s.readU32 (p + o) ∧ t = s := by
  simp [loadU32, rawLoadU32, eq_comm]
theorem load64_ok {p o v : UInt64} {s t : SvmState} : loadU64 p o s = .ok v t ↔ v = s.readU64 (p + o) ∧ t = s := by
  simp [loadU64, rawLoadU64, eq_comm]
theorem raw64_ok {p v : UInt64} {s t : SvmState} : rawLoadU64 p s = .ok v t ↔ v = s.readU64 p ∧ t = s := by
  simp [rawLoadU64, eq_comm]
theorem store32_ok {p o : UInt64} {v : UInt32} {u : Unit} {s t : SvmState} : storeU32 p o v s = .ok u t ↔ t = s.writeU32 (p + o) v := by
  simp [storeU32, rawStoreU32, eq_comm]
theorem store64_ok {p o v : UInt64} {u : Unit} {s t : SvmState} : storeU64 p o v s = .ok u t ↔ t = s.writeU64 (p + o) v := by
  simp [storeU64, rawStoreU64, eq_comm]
theorem put64_ok {p v : UInt64} {u : Unit} {s t : SvmState} : rawStoreU64 p v s = .ok u t ↔ t = s.writeU64 p v := by
  simp [rawStoreU64, eq_comm]
theorem len_ok {a v : UInt64} {s t : SvmState} : AccountView.dataLen a s = .ok v t ↔ v = s.readU64 (a + 80) ∧ t = s := raw64_ok
theorem load8 {p o : UInt64} {s : SvmState} : loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl
theorem store8_ok {p o : UInt64} {v : UInt8} {u : Unit} {s t : SvmState} : storeU8 p o v s = .ok u t ↔ t = s.writeU8 (p + o) v := by
  simp [storeU8, rawStoreU8, eq_comm]
theorem signer_ok {a : UInt64} {b : Bool} {s t : SvmState} : AccountView.isSigner a s = .ok b t ↔ b = (s.readU8 (a + 1) != 0) ∧ t = s := by
  simp only [AccountView.isSigner, bind_ok, rawLoadU8, pure_ok]
  constructor
  · rintro ⟨_, _, h, rfl, rfl⟩; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl, rfl⟩
theorem writable_ok {a : UInt64} {b : Bool} {s t : SvmState} : AccountView.isWritable a s = .ok b t ↔ b = (s.readU8 (a + 2) != 0) ∧ t = s := by
  simp only [AccountView.isWritable, bind_ok, rawLoadU8, pure_ok]
  constructor
  · rintro ⟨_, _, h, rfl, rfl⟩; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl, rfl⟩

theorem plus {p : UInt64} {n : UInt64} (h : p.toNat + n.toNat < 2 ^ 64) : (p + n).toNat = p.toNat + n.toNat := by
  rw [UInt64.toNat_add]; omega

/-- Runs through the accepted steps of `h` and unfolds the functions named. -/
macro "steps" " [" ds:ident,* "]" " at " h:ident : tactic =>
  `(tactic| simp only [$[$ds:ident],*, bind_ok, pure_ok, require_ok, load8_ok, load16_ok, load32_ok, load64_ok, raw64_ok, put64_ok, store8_ok, store32_ok,
    store64_ok, len_ok, pubkeyEq_ok_iff, UInt64.add_zero, and_assoc, exists_and_left, exists_eq_left, exists_const] at $h:ident)

/-! ### The memory a step leaves alone -/

/-- `t` came from `s` by writing to the `n` bytes from address `a` on, without a call. -/
structure Wrote (a n : Nat) (s t : SvmState) : Prop where
  mem : ∀ x : UInt64, x.toNat < a ∨ a + n ≤ x.toNat → t.mem x = s.mem x
  sp : t.stackSp = s.stackSp
  calls : t.cpiTrace = s.cpiTrace

/-- `t` came from `s` by writing to at most `k` bytes of new stack, without a call: every address from the stack
    pointer of `s` on, and with it every account, keeps its byte. -/
structure Uses (k : Nat) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  calls : t.cpiTrace = s.cpiTrace

/-- The memory `m` is that of `s` from the stack pointer of `s` on, so in every account. -/
def Unwritten (s : SvmState) (m : UInt64 → UInt8) : Prop := ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → m a = s.mem a

/-- `t` came from `s` by steps that may write to accounts and call other programs. The part of the stack that was in
    use keeps its bytes. -/
structure Ran (k : Nat) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k

theorem Uses.refl (s : SvmState) : Uses 0 s s := ⟨fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩
theorem Uses.trans {j k : Nat} {s t u : SvmState} (a : Uses j s t) (b : Uses k t u) : Uses (j + k) s u :=
  ⟨fun x h => (b.mem x (Nat.le_trans a.low h)).trans (a.mem x h), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega, b.calls.trans a.calls⟩
theorem Uses.more {j k : Nat} {s t : SvmState} (a : Uses j s t) (h : j ≤ k) : Uses k s t :=
  { a with room := Nat.le_trans a.room (by omega) }
theorem Uses.ran {k : Nat} {s t : SvmState} (a : Uses k s t) : Ran k s t := ⟨fun x h _ => a.mem x h, a.low, a.room⟩
theorem Ran.trans {j k : Nat} {s t u : SvmState} (a : Ran j s t) (b : Ran k t u) : Ran (j + k) s u :=
  ⟨fun x h l => (b.mem x (Nat.le_trans a.low h) l).trans (a.mem x h l), Nat.le_trans b.low a.low, by have := a.room; have := b.room; omega⟩

theorem Wrote.trans {a b n m : Nat} {s t u : SvmState} (w : Wrote a n s t) (v : Wrote b m t u) (hb : a ≤ b) (hm : b + m ≤ a + n) : Wrote a n s u :=
  ⟨fun x h => (v.mem x (by omega)).trans (w.mem x h), v.sp.trans w.sp, v.calls.trans w.calls⟩
theorem Wrote.join {a b n m : Nat} {s t u : SvmState} (w : Wrote a n s t) (v : Wrote b m t u) (h : b + m ≤ a + n + m) (k : a + n ≤ b) : Wrote a (n + m) s u :=
  ⟨fun x h => (v.mem x (by omega)).trans (w.mem x (by omega)), v.sp.trans w.sp, v.calls.trans w.calls⟩
theorem Wrote.wide {a b n m : Nat} {s t : SvmState} (w : Wrote b m s t) (hb : a ≤ b) (hm : b + m ≤ a + n) : Wrote a n s t :=
  ⟨fun x h => w.mem x (by omega), w.sp, w.calls⟩
theorem Uses.wrote {k a n : Nat} {s t u : SvmState} (h : Uses k s t) (w : Wrote a n t u) (l : a + n ≤ s.stackSp.toNat) : Uses k s u :=
  ⟨fun x hx => (w.mem x (Or.inr (by omega))).trans (h.mem x hx), by rw [w.sp]; exact h.low, by rw [w.sp]; exact h.room, w.calls.trans h.calls⟩
/-- A write into an account. -/
theorem Ran.wrote {k a n : Nat} {s t u : SvmState} (h : Ran k s t) (w : Wrote a n t u) (l : ACC_MEM_LO.toNat ≤ a) : Ran k s u :=
  ⟨fun x hx hl => (w.mem x (Or.inl (by omega))).trans (h.mem x hx hl), by rw [w.sp]; exact h.low, by rw [w.sp]; exact h.room⟩

theorem wrote8 (s : SvmState) {p : UInt64} {v : UInt8} : Wrote p.toNat 1 s (s.writeU8 p v) :=
  ⟨fun x k => by have : x ≠ p := fun z => by rw [z] at k; omega
                 simp [SvmState.writeU8, this], rfl, rfl⟩
theorem wrote32 (s : SvmState) {p : UInt64} {v : UInt32} (w : p.toNat + 4 < 2 ^ 64) : Wrote p.toNat 4 s (s.writeU32 p v) := by
  have e1 : (p + 1).toNat = p.toNat + 1 := plus (by simp; omega)
  have e2 : (p + 2).toNat = p.toNat + 2 := plus (by simp; omega)
  have e3 : (p + 2 + 1).toNat = p.toNat + 3 := by rw [plus (by rw [e2]; simp; omega), e2]; rfl
  refine ⟨fun x h => ?_, rfl, rfl⟩
  have n (q : UInt64) (k : q.toNat ≠ x.toNat) : (x == q) = false := beq_false_of_ne (fun z => k (by rw [z]))
  simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, n p (by omega), n (p + 1) (by omega), n (p + 2) (by omega),
    n (p + 2 + 1) (by omega), Bool.false_eq_true, ite_false]
theorem wrote64 (s : SvmState) {p v : UInt64} (hp : p.toNat + 8 < 2 ^ 64) : Wrote p.toNat 8 s (s.writeU64 p v) := by
  refine ⟨fun x h => SvmState.mem_writeU64_outside s p x v (UInt64.le_iff_toNat_le.mpr (by simp; omega)) ?_, rfl, rfl⟩
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr (UInt64.le_iff_toNat_le.mpr ?_); simp [UInt64.toNat_add]; omega

theorem alloc_ok {n p : UInt64} {s t : SvmState} (h : stackAlloc n s = .ok p t) (k : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n)
    (room : n.toNat ≤ s.stackSp.toNat) : p.toNat + n.toNat = s.stackSp.toNat ∧ t.stackSp = p ∧ Uses n.toNat s t := by
  simp only [stackAlloc, rawStackAlloc, k, SvmStep.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e : (s.stackSp - n).toNat = s.stackSp.toNat - n.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr room)
  refine ⟨by omega, rfl, fun _ _ => rfl, ?_, ?_, rfl⟩
  · show (s.stackSp - n).toNat ≤ _; omega
  · show _ ≤ (s.stackSp - n).toNat + _; omega

/-! ### Reads of memory that kept its bytes -/

theorem read32_same {s t : SvmState} {p : UInt64} (k : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ a : UInt64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 4 → t.mem a = s.mem a) : t.readU32 p = s.readU32 p := by
  have e1 : (p + 1).toNat = p.toNat + 1 := plus (by simp; omega)
  have e2 : (p + 2).toNat = p.toNat + 2 := plus (by simp; omega)
  have e3 : (p + 3).toNat = p.toNat + 3 := plus (by simp; omega)
  simp only [SvmState.readU32, h p (Nat.le_refl _) (by omega), h (p + 1) (by omega) (by omega), h (p + 2) (by omega) (by omega), h (p + 3) (by omega) (by omega)]
theorem read64_same {s t : SvmState} {p : UInt64} (k : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ a : UInt64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 8 → t.mem a = s.mem a) : t.readU64 p = s.readU64 p := by
  have e : (p + 4).toNat = p.toNat + 4 := plus (by simp; omega)
  simp only [SvmState.readU64, read32_same (p := p) (by omega) (fun a x y => h a x (by omega)),
    read32_same (p := p + 4) (by omega) (fun a x y => h a (by omega) (by omega))]
theorem key_same {s t : SvmState} {p : UInt64} (k : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ a : UInt64, p.toNat ≤ a.toNat → a.toNat < p.toNat + 32 → t.mem a = s.mem a) : readPubkey t p = readPubkey s p := by
  have e1 : (p + 8).toNat = p.toNat + 8 := plus (by simp; omega)
  have e2 : (p + 16).toNat = p.toNat + 16 := plus (by simp; omega)
  have e3 : (p + 24).toNat = p.toNat + 24 := plus (by simp; omega)
  simp only [readPubkey, read64_same (p := p) (by omega) (fun a x y => h a x (by omega)),
    read64_same (p := p + 8) (by omega) (fun a x y => h a (by omega) (by omega)),
    read64_same (p := p + 16) (by omega) (fun a x y => h a (by omega) (by omega)),
    read64_same (p := p + 24) (by omega) (fun a x y => h a (by omega) (by omega))]

theorem Uses.r8 {k : Nat} {s t : SvmState} (a : Uses k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat) : t.readU8 p = s.readU8 p := a.mem p h
theorem Uses.r32 {k : Nat} {s t : SvmState} (a : Uses k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 4 ≤ 2 ^ 64) :
    t.readU32 p = s.readU32 p := read32_same w (fun x hx _ => a.mem x (Nat.le_trans h hx))
theorem Uses.r64 {k : Nat} {s t : SvmState} (a : Uses k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p := read64_same w (fun x hx _ => a.mem x (Nat.le_trans h hx))
theorem Uses.key {k : Nat} {s t : SvmState} (a : Uses k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey t p = readPubkey s p := key_same w (fun x hx _ => a.mem x (Nat.le_trans h hx))
theorem Ran.r64 {k : Nat} {s t : SvmState} (a : Ran k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 8 ≤ ACC_MEM_LO.toNat) :
    t.readU64 p = s.readU64 p := read64_same (by have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega) (fun x hx _ => a.mem x (Nat.le_trans h hx) (by omega))
theorem Wrote.r64 {a n : Nat} {s t : SvmState} (w : Wrote a n s t) {p : UInt64} (h : p.toNat + 8 ≤ a ∨ a + n ≤ p.toNat) (k : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p := read64_same k (fun x _ _ => w.mem x (by omega))

/-! ### System calls -/

theorem writeBytes_rest (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64),
    (s.writeBytes p bs).stackSp = s.stackSp ∧ (s.writeBytes p bs).cpiTrace = s.cpiTrace := by
  induction bs with
  | nil => intro s p; exact ⟨rfl, rfl⟩
  | cons b bs ih => intro s p; exact ih (s.writeU8 p b) (p + 1)

theorem sha_wrote {v n o rc : UInt64} {s t : SvmState} (h : sysSha256 v n o s = .ok rc t) (w : o.toNat + 32 ≤ 2 ^ 64) : Wrote o.toNat 32 s t := by
  unfold sysSha256 at h
  split at h
  · cases h
  simp only [SvmStep.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have len : (Sha256.hash (s.readSliceVec v n.toNat)).length = 32 := Sha256.hash_length _
  obtain ⟨r1, r2⟩ := writeBytes_rest (Sha256.hash (s.readSliceVec v n.toNat)) s o
  exact ⟨fun x k => SvmState.writeBytes_mem_outside s o _ x (by omega) (by omega), r1, r2⟩

theorem result_wrote {p o b rc : UInt64} {m : Nat} {s t : SvmState} {r : Option (List UInt8 × UInt8)} (h : applyPdaResult (p + o) (p + b) s r = .ok rc t)
    (len : ∀ d y, r = some (d, y) → d.length = 32) (l : o.toNat + 32 ≤ m ∧ b.toNat + 1 ≤ m) (w : p.toNat + m < 2 ^ 64) : Wrote p.toNat m s t := by
  have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e2 : (p + b).toNat = p.toNat + b.toNat := plus (by omega)
  unfold applyPdaResult at h
  cases r with
  | none => simp only [SvmStep.ok.injEq] at h; rw [← h.2]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | some r =>
    obtain ⟨d, y⟩ := r
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq] at h
    rw [← h.2]
    have len := len d y rfl
    obtain ⟨r1, r2⟩ := writeBytes_rest d (s.writeU8 (p + b) y) (p + o)
    refine ⟨fun x k => ?_, r1, r2⟩
    exact (SvmState.writeBytes_mem_outside (s.writeU8 (p + b) y) (p + o) d x (by omega) (by omega)).trans ((wrote8 s).mem x (by omega))

/-- The search for an address writes the address and the bump, or nothing. -/
theorem find_wrote {v n g p o b rc : UInt64} {m : Nat} {s t : SvmState} (h : sysTryFindProgramAddress v n g (p + o) (p + b) s = .ok rc t)
    (l : o.toNat + 32 ≤ m ∧ b.toNat + 1 ≤ m) (w : p.toNat + m < 2 ^ 64) : Wrote p.toNat m s t := by
  unfold sysTryFindProgramAddress tryFindPdaDecoded at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [SvmStep.ok.injEq] at h; rw [← h.2]; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  · exact result_wrote h (fun d y f => (tryFindPda_some_spec _ _ f).2.2.2.1) l w

/-- The clock takes up forty bytes. -/
theorem clock_wrote {p rc : UInt64} {s t : SvmState} (h : sysGetClock p s = .ok rc t) (w : p.toNat + 40 < 2 ^ 64) : Wrote p.toNat 40 s t := by
  unfold sysGetClock at h
  split at h
  · cases h; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  split at h
  · cases h
  cases h
  have at' (o : UInt64) (l : o.toNat + 8 ≤ 40) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have a8 := at' 8 (by decide); have a16 := at' 16 (by decide); have a24 := at' 24 (by decide); have a32 := at' 32 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have st (u : SvmState) (q v : UInt64) (a : p.toNat ≤ q.toNat) (b : q.toNat + 8 ≤ p.toNat + 40) : Wrote p.toNat 40 u (u.writeU64 q v) := (wrote64 u (by omega)).wide a (by omega)
  exact ((((st _ _ _ (by omega) (by omega)).trans (st _ _ _ (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _)).trans (st _ _ _ (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _)).trans
    (st _ _ _ (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _)).trans (st _ _ _ (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _)

/-! ### Writes inside one block of `n` bytes at `p` -/

theorem in8 {p o : UInt64} {v : UInt8} {n : Nat} {s : SvmState} (l : o.toNat + 1 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s (s.writeU8 (p + o) v) := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact (wrote8 s).wide (by omega) (by omega)
theorem in32 {p o : UInt64} {v : UInt32} {n : Nat} {s : SvmState} (l : o.toNat + 4 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s (s.writeU32 (p + o) v) := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact (wrote32 s (by omega)).wide (by omega) (by omega)
theorem in64 {p o v : UInt64} {n : Nat} {s : SvmState} (l : o.toNat + 8 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s (s.writeU64 (p + o) v) := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact (wrote64 s (by omega)).wide (by omega) (by omega)
theorem in_sha {v p o k rc : UInt64} {n : Nat} {s t : SvmState} (h : sysSha256 v k (p + o) s = .ok rc t) (l : o.toNat + 32 ≤ n) (w : p.toNat + n < 2 ^ 64) :
    Wrote p.toNat n s t := by
  have e : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  exact (sha_wrote h (by omega)).wide (by omega) (by omega)
/-- Two steps inside the same bytes. -/
theorem Wrote.also {a n : Nat} {s t u : SvmState} (w : Wrote a n s t) (v : Wrote a n t u) : Wrote a n s u := w.trans v (Nat.le_refl _) (Nat.le_refl _)

/-! ### Calls -/

/-- The call that `sysInvokeSignedC` makes in the state `s`. -/
def callOf (s : SvmState) (ix infos n seeds k : UInt64) : CpiInvocation :=
  decodeCpiInvocation s.mem ix infos n seeds k s.callerProgramId s.txDataAllocated s.callerSlotPrivileges s.slot s.epochStartTimestamp
    s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens

/-- An accepted call is recorded once, whatever the called program does. -/
theorem call_recorded {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) (z : rc = 0) :
    t.cpiTrace = s.cpiTrace ++ [callOf s ix infos n seeds k] ∧ t.stackSp = s.stackSp :=
  ⟨(sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ h).1 z, (sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ h).1⟩

/-- No called program can write to the stack of the caller, except to the data length in the list of accounts it was given. -/
theorem call_keeps {ix infos n seeds k rc : UInt64} {s t : SvmState} {x : UInt64} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t)
    (hx : x.toNat < ACC_MEM_LO.toNat)
    (far : ∀ info ∈ (callOf s ix infos n seeds k).infos, ACC_MEM_LO.toNat + 32 ≤ info.lamportsPtr.toNat ∧ info.lamportsPtr.toNat < 2 ^ 63 ∧ info.infoPtr.toNat + 24 < 2 ^ 64 ∧
      (x.toNat < info.infoPtr.toNat + 16 ∨ info.infoPtr.toNat + 24 ≤ x.toNat)) :
    t.mem x = s.mem x := by
  have valid := sysInvokeSignedC_account_infos_valid _ _ _ _ _ _ _ _ h
  apply (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ h).2 x
  show cpiAddrWritable s.mem _ (callOf s ix infos n seeds k) x _ = false
  change cpiAccountInfosValid s.mem (callOf s ix infos n seeds k) = true at valid
  generalize callOf s ix infos n seeds k = inv at far valid ⊢
  rw [cpiAddrWritable, List.any_eq_false]
  intro info hi
  obtain ⟨b0, b1, b2, b3⟩ := far info (cpiActiveInfos_mem hi)
  rw [cpiAccountInfosValid, Bool.and_eq_true] at valid
  have pin := List.all_eq_true.mp valid.1 info hi
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pin
  obtain ⟨⟨⟨-, -⟩, p2⟩, p3⟩ := pin
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have o : info.ownerPtr.toNat + 32 = info.lamportsPtr.toNat := by
    rw [p2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have d : info.dataPtr.toNat = info.lamportsPtr.toNat + 16 := by rw [p3]; exact plus (by simp; omega)
  have l8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := plus (by simp; omega)
  have i16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := plus (by simp; omega)
  have off {q w : UInt64} (hq : x.toNat < q.toNat ∧ q.toNat + w.toNat ≤ 2 ^ 64 ∨ q.toNat + w.toNat ≤ x.toNat) : decide (x - q < w) = false :=
    decide_eq_false fun z => by have := UInt64.lt_iff_toNat_lt.mp z; rw [UInt64.toNat_sub] at this; have := x.toNat_lt; have := q.toNat_lt; omega
  have cap (a b : UInt64) : (cpiWritebackDataLen a b).toNat ≤ 10485760 := by
    unfold cpiWritebackDataLen; split
    · rename_i z; exact UInt64.le_iff_toNat_le.mp z
    · exact Nat.le_refl _
  unfold cpiAccountWritable cpiWriteWindowOf
  split
  · simp
  · rename_i w hw
    split at hw
    · cases hw
    · cases hw
      have last {c : Bool} {a b : UInt64} : decide (x - info.dataPtr < if c = true then cpiWritebackDataLen a b else 0) = false := by
        refine off (Or.inl ⟨by omega, ?_⟩)
        split
        · have := cap a b; omega
        · simp; omega
      have n8 : (8 : UInt64).toNat = 8 := rfl
      have n32 : (32 : UInt64).toNat = 32 := rfl
      have w1 : decide (x - info.lamportsPtr < 8) = false := off (Or.inl ⟨by omega, by omega⟩)
      have w2 : decide (x - info.ownerPtr < 32) = false := off (Or.inl ⟨by omega, by omega⟩)
      have w3 : decide (x - (info.lamportsPtr + 8) < 8) = false := off (Or.inl ⟨by omega, by omega⟩)
      have w4 : decide (x - (info.infoPtr + 16) < 8) = false := off (b3.elim (fun z => Or.inl ⟨by omega, by omega⟩) (fun z => Or.inr (by omega)))
      simp only [CpiWriteWindow.contains, last, w1, w2, w3, w4, Bool.and_false, Bool.or_false, not_false_eq_true, Bool.false_eq_true]

/-! ### What a call was given -/

/-- `t` came from `s` by writing to addresses in `A`, without a call. -/
structure Touched (A : Nat → Prop) (s t : SvmState) : Prop where
  mem : ∀ x : UInt64, ¬ A x.toNat → t.mem x = s.mem x
  sp : t.stackSp = s.stackSp
  calls : t.cpiTrace = s.cpiTrace

theorem Wrote.touched {a n : Nat} {s t : SvmState} (w : Wrote a n s t) : Touched (fun x => a ≤ x ∧ x < a + n) s t :=
  ⟨fun x h => w.mem x (by omega), w.sp, w.calls⟩
theorem Touched.trans {A C : Nat → Prop} {s t u : SvmState} (a : Touched A s t) (b : Touched C t u) : Touched (fun x => A x ∨ C x) s u :=
  ⟨fun x h => (b.mem x (fun z => h (Or.inr z))).trans (a.mem x (fun z => h (Or.inl z))), b.sp.trans a.sp, b.calls.trans a.calls⟩
theorem Touched.wrote {A : Nat → Prop} {a n : Nat} {s t : SvmState} (w : Touched A s t) (h : ∀ x, A x → a ≤ x ∧ x < a + n) : Wrote a n s t :=
  ⟨fun x k => w.mem x (fun z => by have := h _ z; omega), w.sp, w.calls⟩

/-- An entry of the list of accounts that a called program sees: the key it points to, writable, signer. -/
def Entry (s : SvmState) (p key : UInt64) (w g : UInt8) : Prop := s.readU64 p = key ∧ s.mem (p + 8) = w ∧ s.mem (p + 9) = g

theorem Entry.keep {A : Nat → Prop} {s t : SvmState} {p key : UInt64} {w g : UInt8} (e : Entry s p key w g) (c : Touched A s t) (k : p.toNat + 16 < 2 ^ 64)
    (h : ∀ x, A x → x < p.toNat ∨ p.toNat + 16 ≤ x) : Entry t p key w g := by
  have e8 : (p + 8).toNat = p.toNat + 8 := plus (by simp; omega)
  have e9 : (p + 9).toNat = p.toNat + 9 := plus (by simp; omega)
  exact ⟨(read64_same (by omega) (fun x a b => c.mem x (fun z => by have := h _ z; omega))).trans e.1,
    (c.mem _ (fun z => by have := h _ z; omega)).trans e.2.1, (c.mem _ (fun z => by have := h _ z; omega)).trans e.2.2⟩

theorem entry_ok {p a : UInt64} {w g : UInt8} {u : Unit} {s t : SvmState} (h : CPI.writeMeta p a w g s = .ok u t) (k : p.toNat + 16 < 2 ^ 64) :
    Entry t p (a + 8) w g ∧ Wrote p.toNat 16 s t := by
  steps [CPI.writeMeta] at h
  subst h
  have e8 : (p + 8).toNat = p.toNat + 8 := plus (by simp; omega)
  have e9 : (p + 9).toNat = p.toNat + 9 := plus (by simp; omega)
  refine ⟨⟨?_, ?_, by simp [SvmState.writeU8]⟩, ((wrote64 s (by omega)).wide (Nat.le_refl _) (by omega)).also ((in8 (by decide) (by omega)).also (in8 (by decide) (by omega)))⟩
  · rw [(wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]; rfl
  · rw [(wrote8 _).mem _ (by omega)]; simp [SvmState.writeU8]

/-- The description of an account that goes with the call: it names the account at `a`. -/
theorem info_ok {p a : UInt64} {u : Unit} {s t : SvmState} (h : CPI.writeAccountInfo p a s = .ok u t) (k : p.toNat + 56 < 2 ^ 64) :
    t.readU64 (p + 8) = a + 72 ∧ Wrote p.toNat 56 s t := by
  have r8' {q : UInt64} {v : UInt8} {x y : SvmState} : rawLoadU8 q x = .ok v y ↔ v = x.readU8 q ∧ y = x := by simp [rawLoadU8, eq_comm]
  steps [CPI.writeAccountInfo, r8'] at h
  subst h
  have e (o : UInt64) (l : o.toNat ≤ 56) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e8 : (p + 8).toNat = p.toNat + 8 := e 8 (by decide); have e16 : (p + 16).toNat = p.toNat + 16 := e 16 (by decide); have e24 : (p + 24).toNat = p.toNat + 24 := e 24 (by decide); have e32 : (p + 32).toNat = p.toNat + 32 := e 32 (by decide)
  have e40 : (p + 40).toNat = p.toNat + 40 := e 40 (by decide); have e48 : (p + 48).toNat = p.toNat + 48 := e 48 (by decide); have e49 : (p + 49).toNat = p.toNat + 49 := e 49 (by decide); have e50 : (p + 50).toNat = p.toNat + 50 := e 50 (by decide)
  refine ⟨?_, ?_⟩
  · rw [(wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · have f := (wrote64 s (p := p) (v := AccountView.keyPtr a) (by omega)).wide (Nat.le_refl _) (n := 56) (by omega)
    exact (((f.also (in64 (by decide) k)).also (in64 (by decide) k)).also ((in64 (by decide) k).also (in64 (by decide) k))).also
      (((in64 (by decide) k).also (in8 (by decide) k)).also ((in8 (by decide) k).also (in8 (by decide) k)))

/-- The head of a call at `p`: program, list of accounts, data. -/
def Head (s : SvmState) (p program list n data len : UInt64) : Prop :=
  s.readU64 p = program ∧ s.readU64 (p + 8) = list ∧ s.readU64 (p + 16) = n ∧ s.readU64 (p + 24) = data ∧ s.readU64 (p + 32) = len

theorem head_ok {p program list n data len : UInt64} {u : Unit} {s t : SvmState} (h : CPI.writeInstruction p program list n data len s = .ok u t)
    (k : p.toNat + 40 < 2 ^ 64) : Head t p program list n data len ∧ Wrote p.toNat 40 s t := by
  steps [CPI.writeInstruction] at h
  subst h
  have e (o : UInt64) (l : o.toNat ≤ 40) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e8 : (p + 8).toNat = p.toNat + 8 := e 8 (by decide); have e16 : (p + 16).toNat = p.toNat + 16 := e 16 (by decide); have e24 : (p + 24).toNat = p.toNat + 24 := e 24 (by decide); have e32 : (p + 32).toNat = p.toNat + 32 := e 32 (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same _ _ _⟩, ?_⟩
  · rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  · rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · have f := (wrote64 s (p := p) (v := program) (by omega)).wide (Nat.le_refl _) (n := 40) (by omega)
    exact ((f.also (in64 (by decide) k)).also (in64 (by decide) k)).also ((in64 (by decide) k).also (in64 (by decide) k))

theorem Head.keep {A : Nat → Prop} {s t : SvmState} {p program list n data len : UInt64} (e : Head s p program list n data len) (c : Touched A s t)
    (k : p.toNat + 40 < 2 ^ 64) (h : ∀ x, A x → x < p.toNat ∨ p.toNat + 40 ≤ x) : Head t p program list n data len := by
  have f (o : UInt64) (l : o.toNat ≤ 32) : t.readU64 (p + o) = s.readU64 (p + o) := by
    have eo : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    exact read64_same (by omega) (fun x a b => c.mem x (fun z => by have := h _ z; omega))
  have f0 := f 0 (by decide)
  rw [UInt64.add_zero] at f0
  exact ⟨f0.trans e.1, (f 8 (by decide)).trans e.2.1, (f 16 (by decide)).trans e.2.2.1, (f 24 (by decide)).trans e.2.2.2.1, (f 32 (by decide)).trans e.2.2.2.2⟩

/-- Both descriptions of one account in a block of `n` bytes at `p`: the entry at `i`, the account at `j`. -/
theorem seat_ok {p i j a : UInt64} {w g : UInt8} {n : Nat} {u v : Unit} {s s1 t : SvmState} (h1 : CPI.writeMeta (p + i) a w g s = .ok u s1)
    (h2 : CPI.writeAccountInfo (p + j) a s1 = .ok v t) (k : i.toNat + 16 ≤ j.toNat ∧ j.toNat + 56 ≤ n) (l : p.toNat + n < 2 ^ 64) :
    Entry t (p + i) (a + 8) w g ∧ t.readU64 (p + j + 8) = a + 72 ∧
      Touched (fun x => p.toNat + i.toNat ≤ x ∧ x < p.toNat + i.toNat + 16 ∨ p.toNat + j.toNat ≤ x ∧ x < p.toNat + j.toNat + 56) s t := by
  have ei : (p + i).toNat = p.toNat + i.toNat := plus (by omega)
  have ej : (p + j).toNat = p.toNat + j.toNat := plus (by omega)
  obtain ⟨e, w1⟩ := entry_ok h1 (by omega)
  obtain ⟨f, w2⟩ := info_ok h2 (by omega)
  have t1 := w1.touched; have t2 := w2.touched
  rw [ei] at t1; rw [ej] at t2
  exact ⟨e.keep t2 (by omega) (fun x h => by omega), f, t1.trans t2⟩

/-- A word that the later writes do not reach. -/
theorem Touched.word {A : Nat → Prop} {s t : SvmState} (c : Touched A s t) {p v : UInt64} (e : s.readU64 p = v) (k : p.toNat + 8 < 2 ^ 64)
    (h : ∀ x, A x → x < p.toNat ∨ p.toNat + 8 ≤ x) : t.readU64 p = v :=
  (read64_same (by omega) (fun x a b => c.mem x (fun z => by have := h _ z; omega))).trans e

/-- Where the fields of an account lie: above the stack and far from the end of the address space. -/
def Near (s : SvmState) (x : UInt64) : Prop := s.stackSp.toNat ≤ x.toNat ∧ x.toNat < 2 ^ 63
theorem Uses.word {k : Nat} {s t : SvmState} (u : Uses k s t) {x o : UInt64} (n : Near s x) (h : o.toNat ≤ 4096) : t.readU64 (x + o) = s.readU64 (x + o) := by
  have h1 := n.1; have h2 := n.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact u.r64 (by omega) (by omega)
theorem Uses.byte {k : Nat} {s t : SvmState} (u : Uses k s t) {x o : UInt64} (n : Near s x) (h : o.toNat ≤ 4096) : t.readU8 (x + o) = s.readU8 (x + o) := by
  have h1 := n.1; have h2 := n.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact u.r8 (by omega)
theorem Uses.name {k : Nat} {s t : SvmState} (u : Uses k s t) {x o : UInt64} (n : Near s x) (h : o.toNat ≤ 4096) : readPubkey t (x + o) = readPubkey s (x + o) := by
  have h1 := n.1; have h2 := n.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact u.key (by omega) (by omega)

/-! ### Every call a function makes

  `Only Q f s` says that `f`, started in `s`, makes no call outside `Q`: it ends in the same way when every other call
  is refused by the program it goes to. -/

/-- The calls as the called program finds them: the memory and the call. -/
abbrev Calls := (UInt64 → UInt8) → CpiInvocation → Prop

/-- Every account info of the call stands for one of `accounts`: its lamports lie where the loader serialized those of
    that account. -/
def InfosOf (accounts : List UInt64) (inv : CpiInvocation) : Prop := ∀ info ∈ inv.infos, ∃ a ∈ accounts, info.lamportsPtr = a + 72

/-- A call that was not refused passed the runtime's own checks: of the signer seeds and the privileges of the accounts
    it names, and of the places of the account infos it uses. -/
theorem call_valid {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) :
    cpiPrivilegesValid s.mem (callOf s ix infos n seeds k) = true ∧ cpiAccountInfosValid s.mem (callOf s ix infos n seeds k) = true := by
  unfold sysInvokeSignedC at h
  unfold callOf
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i no
      simpa only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] using no

/-- The call names its writable accounts, in its memory `m`, by the keys that stand in `s` at the same places. -/
def NamesInput (s : SvmState) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ meta' ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, meta'.isWritable = true →
    memReadPubkey m meta'.pubkeyPtr = readPubkey s meta'.pubkeyPtr

/-- The calls of `c` that name their writable accounts as `s` has them. -/
def OnInput (s : SvmState) (c : Calls) : Calls := fun m inv => c m inv ∧ NamesInput s m inv

/-- The state in which every call outside `Q` is refused. -/
noncomputable def guarded (Q : Calls) (s : SvmState) : SvmState :=
  { s with cpiHandler := fun m i => open Classical in if Q m i then s.cpiHandler m i else (1, m) }

/-- An outcome with its state changed by `g`. -/
def outcome {α : Type} (g : SvmState → SvmState) : SvmStep α → SvmStep α
  | .ok a t => .ok a (g t)
  | .err e t => .err e (g t)

def Only {α : Type} (Q : Calls) (f : SolanaM α) (s : SvmState) : Prop := f (guarded Q s) = outcome (guarded Q) (f s)

/-- A step that calls nobody: it does not depend on how other programs behave. -/
class Silent {α : Type} (f : SolanaM α) : Prop where
  blind : ∀ (s : SvmState) (h), f { s with cpiHandler := h } = outcome (fun t => { t with cpiHandler := h }) (f s)
  still : ∀ (s : SvmState) (a : α) (t : SvmState), f s = .ok a t → t.cpiTrace = s.cpiTrace := by intro _ _ _ h; cases h; rfl

/-- `f`, started in `s`, calls nobody. -/
def Quiet {α : Type} (f : SolanaM α) (s : SvmState) : Prop :=
  (∀ h, f { s with cpiHandler := h } = outcome (fun t => { t with cpiHandler := h }) (f s)) ∧ ∀ a t, f s = .ok a t → t.cpiTrace = s.cpiTrace

theorem quiet {α : Type} (f : SolanaM α) (s : SvmState) [i : Silent f] : Quiet f s := ⟨i.blind s, i.still s⟩

theorem Quiet.only {α : Type} {f : SolanaM α} {s : SvmState} (i : Quiet f s) (Q : Calls) : Only Q f s := by
  have b := i.1
  have k := b s.cpiHandler
  unfold Only guarded
  rw [b]
  change f s = _ at k
  cases r : f s with
  | ok a t => rw [r] at k; simp only [outcome, SvmStep.ok.injEq, true_and] at k ⊢; rw [k]
  | err e t => rw [r] at k; simp only [outcome, SvmStep.err.injEq, true_and] at k ⊢; rw [k]

theorem only_bind {α β : Type} {Q : Calls} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} (a : Only Q m s)
    (b : ∀ x t, m s = .ok x t → Only Q (f x) t) : Only Q (m >>= f) s := by
  show SolanaM.bind m f _ = outcome _ (SolanaM.bind m f s)
  unfold SolanaM.bind
  rw [show m (guarded Q s) = _ from a]
  cases r : m s with
  | ok x t => exact b x t r
  | err e t => rfl

theorem outcome_ite {α : Type} {g : SvmState → SvmState} {c : Prop} [Decidable c] {a b : SvmStep α} :
    outcome g (if c then a else b) = if c then outcome g a else outcome g b := by split <;> rfl

theorem only_call {Q : Calls} {ix infos n seeds k : UInt64} {s : SvmState} (h : Q s.mem (callOf s ix infos n seeds k)) :
    Only Q (sysInvokeSignedC ix infos n seeds k) s := by
  change Q s.mem (decodeCpiInvocation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) at h
  unfold Only sysInvokeSignedC
  simp only [outcome_ite]
  simp only [guarded, ite_eq_left h]
  repeat' refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  all_goals rfl

instance silent_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [i : Silent m] [j : ∀ a, Silent (f a)] : Silent (m >>= f) := ⟨fun s h => by
  show SolanaM.bind m f _ = outcome _ (SolanaM.bind m f s)
  unfold SolanaM.bind
  rw [i.blind]
  cases m s with
  | ok x t => exact (j x).blind t h
  | err e t => rfl, fun s a t h => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp h
  exact ((j x).still u a t h2).trans (i.still s x u h1)⟩
instance {α : Type} (a : α) : Silent (pure a) := { blind := fun _ _ => rfl }
instance {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [i : Silent f] [j : Silent g] : Silent (if c then f else g) := by
  split <;> assumption
instance (c : Bool) (e : UInt64) : Silent (SolanaM.require c e) := ⟨fun _ _ => by cases c <;> rfl, by intro _ _ _ h; rw [(require_ok.mp h).2]⟩
instance (p o : UInt64) : Silent (loadU8 p o) := { blind := fun _ _ => rfl }
instance (p o : UInt64) : Silent (loadU16 p o) := { blind := fun _ _ => rfl }
instance (p o : UInt64) : Silent (loadU32 p o) := { blind := fun _ _ => rfl }
instance (p o : UInt64) : Silent (loadU64 p o) := { blind := fun _ _ => rfl }
instance (p : UInt64) : Silent (rawLoadU8 p) := { blind := fun _ _ => rfl }
instance (p : UInt64) : Silent (rawLoadU64 p) := { blind := fun _ _ => rfl }
instance (p o : UInt64) (v : UInt8) : Silent (storeU8 p o v) := { blind := fun _ _ => rfl }
instance (p o : UInt64) (v : UInt32) : Silent (storeU32 p o v) := { blind := fun _ _ => by simp only [storeU32, rawStoreU32, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, outcome] }
instance (p o v : UInt64) : Silent (storeU64 p o v) := { blind := fun _ _ => by simp only [storeU64, rawStoreU64, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, outcome] }
instance (p v : UInt64) : Silent (rawStoreU64 p v) := { blind := fun _ _ => by simp only [rawStoreU64, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, outcome] }
instance (n : UInt64) : Silent (stackAlloc n) := { blind := fun _ _ => rfl }
/-- Shows that the functions named consist of silent steps. -/
macro "silent" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | refine @silent_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

instance (p q : UInt64) : Silent (pubkeyEq p q) := by silent [pubkeyEq]
theorem writeBytes_handler (h) (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64),
    ({ s with cpiHandler := h } : SvmState).writeBytes p bs = { s.writeBytes p bs with cpiHandler := h } := by
  induction bs with
  | nil => intro s p; rfl
  | cons b bs ih => intro s p; exact ih (s.writeU8 p b) (p + 1)
theorem readBytes_handler (h) (s : SvmState) : ∀ (n : Nat) (p : UInt64), ({ s with cpiHandler := h } : SvmState).readBytes p n = s.readBytes p n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, p => congrArg (s.readU8 p :: ·) (readBytes_handler h s (n + 1) (p + 1))
theorem slices_handler (h) (s : SvmState) : ∀ (n : Nat) (p : UInt64), ({ s with cpiHandler := h } : SvmState).readSliceVec p n = s.readSliceVec p n
  | 0, _ => rfl
  | n + 1, p => by
    rw [SvmState.readSliceVec, SvmState.readSliceVec, readBytes_handler, slices_handler h s n]; rfl
instance (v n o : UInt64) : Silent (sysSha256 v n o) := ⟨fun s h => by
  unfold sysSha256
  simp only [slices_handler, writeBytes_handler]
  split <;> rfl, fun s a t h => by
  unfold sysSha256 at h
  split at h
  · cases h
  · simp only [SvmStep.ok.injEq] at h
    rw [← h.2]; exact (writeBytes_rest _ s o).2⟩
theorem result_handler (h) {a b : UInt64} (s : SvmState) (r : Option (List UInt8 × UInt8)) :
    applyPdaResult a b { s with cpiHandler := h } r = outcome (fun t => { t with cpiHandler := h }) (applyPdaResult a b s r) := by
  unfold applyPdaResult
  cases r with
  | none => rfl
  | some r =>
    dsimp only
    split
    · rfl
    · exact congrArg (SvmStep.ok 0) (writeBytes_handler h r.1 (s.writeU8 b r.2) a)
theorem result_still {a b rc : UInt64} {s t : SvmState} {r : Option (List UInt8 × UInt8)} (h : applyPdaResult a b s r = .ok rc t) : t.cpiTrace = s.cpiTrace := by
  unfold applyPdaResult at h
  cases r with
  | none => simp only [SvmStep.ok.injEq] at h; rw [h.2]
  | some r =>
    dsimp only at h
    split at h
    · cases h
    · simp only [SvmStep.ok.injEq] at h
      rw [← h.2]; exact (writeBytes_rest _ _ _).2
instance (v n g p b : UInt64) : Silent (sysTryFindProgramAddress v n g p b) := ⟨fun s h => by
  unfold sysTryFindProgramAddress tryFindPdaDecoded
  generalize decodeSignerSeedGroup s.mem v n.toNat = d
  simp only [readBytes_handler, result_handler, outcome_ite]
  cases d <;> simp only [outcome_ite] <;> rfl, fun s a t h => by
  unfold sysTryFindProgramAddress tryFindPdaDecoded at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [SvmStep.ok.injEq] at h; rw [h.2]
  · exact result_still h⟩
instance (p : UInt64) : Silent (sysGetClock p) := ⟨fun s h => by
  unfold sysGetClock
  split
  · rfl
  split
  · rfl
  · simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, outcome], fun s a t h => by
  unfold sysGetClock at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  · cases h; rfl⟩
instance (a : UInt64) : Silent (AccountView.dataLen a) := by silent [AccountView.dataLen]
instance (a : UInt64) : Silent (AccountView.lamports a) := by silent [AccountView.lamports]
instance (a v : UInt64) : Silent (AccountView.setLamports a v) := by silent [AccountView.setLamports]
instance (a : UInt64) : Silent (AccountView.isSigner a) := by silent [AccountView.isSigner]
instance (a : UInt64) : Silent (AccountView.isWritable a) := by silent [AccountView.isWritable]
instance (p a : UInt64) (w g : UInt8) : Silent (CPI.writeMeta p a w g) := by silent [CPI.writeMeta]
instance (p a : UInt64) : Silent (CPI.writeAccountInfo p a) := by silent [CPI.writeAccountInfo]
instance (p a b c d e : UInt64) : Silent (CPI.writeInstruction p a b c d e) := by silent [CPI.writeInstruction]

/-! ### Functions that only read -/

/-- A step that changes nothing when it succeeds. -/
class Reads {α : Type} (f : SolanaM α) : Prop where
  same : ∀ (s : SvmState) (a : α) (t : SvmState), f s = .ok a t → t = s

theorem reads {α : Type} {f : SolanaM α} [i : Reads f] {s t : SvmState} {a : α} (h : f s = .ok a t) : t = s := i.same s a t h

instance reads_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [i : Reads m] [j : ∀ a, Reads (f a)] : Reads (m >>= f) := ⟨fun s a t h => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp h
  exact ((j x).same u a t h2).trans (i.same s x u h1)⟩

/-- Shows that the functions named only read. -/
macro "only_reads" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | refine @reads_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

instance {α : Type} (a : α) : Reads (pure a) := ⟨fun _ _ _ h => (pure_ok.mp h).2⟩
instance {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [i : Reads f] [j : Reads g] : Reads (if c then f else g) := by split <;> assumption
instance (c : Bool) (e : UInt64) : Reads (SolanaM.require c e) := ⟨fun _ _ _ h => (require_ok.mp h).2⟩
instance (p o : UInt64) : Reads (loadU8 p o) := ⟨fun _ _ _ h => (load8_ok.mp h).2⟩
instance (p o : UInt64) : Reads (loadU16 p o) := ⟨fun _ _ _ h => (load16_ok.mp h).2⟩
instance (p o : UInt64) : Reads (loadU32 p o) := ⟨fun _ _ _ h => (load32_ok.mp h).2⟩
instance (p o : UInt64) : Reads (loadU64 p o) := ⟨fun _ _ _ h => (load64_ok.mp h).2⟩
instance (p q : UInt64) : Reads (pubkeyEq p q) := ⟨fun _ _ _ h => ((pubkeyEq_ok_iff ..).mp h).2⟩
instance (a : UInt64) : Reads (AccountView.dataLen a) := ⟨fun _ _ _ h => (len_ok.mp h).2⟩
instance (a : UInt64) : Reads (AccountView.isSigner a) := ⟨fun _ _ _ h => (signer_ok.mp h).2⟩
instance (a : UInt64) : Reads (AccountView.isWritable a) := ⟨fun _ _ _ h => (writable_ok.mp h).2⟩

/-! ### The calls of a function, one after the other -/

/-- `f`, started in `s`, makes the calls described by `l`, in this order, and no other. A run that fails may stop early;
    the runtime then takes back everything. `Makes.only` and `Makes.count` say what this means for the machine. -/
inductive Makes : {α : Type} → List Calls → SolanaM α → SvmState → Prop
  | quiet {α : Type} {f : SolanaM α} {s : SvmState} (h : Quiet f s) : Makes [] f s
  | next {α β : Type} {l : List Calls} {m : SolanaM β} {f : β → SolanaM α} {s : SvmState} (q : Quiet m s)
      (h : ∀ x t, m s = .ok x t → Makes l (f x) t) : Makes l (m >>= f) s
  | call {α : Type} {c : Calls} {l : List Calls} {ix infos n seeds k : UInt64} {f : UInt64 → SolanaM α} {s : SvmState}
      (a : c s.mem (callOf s ix infos n seeds k)) (z : ∀ rc t, sysInvokeSignedC ix infos n seeds k s = .ok rc t → rc ≠ 0 → Quiet (f rc) t ∧ ∃ e u, f rc t = .err e u)
      (h : ∀ rc t, sysInvokeSignedC ix infos n seeds k s = .ok rc t → rc = 0 → Makes l (f rc) t) : Makes (c :: l) (sysInvokeSignedC ix infos n seeds k >>= f) s

theorem Makes.only {α : Type} {l : List Calls} {f : SolanaM α} {s : SvmState} (h : Makes l f s) (Q : Calls)
    (k : ∀ c ∈ l, ∀ m i, c m i → Q m i) : Only Q f s := by
  induction h with
  | quiet h => exact h.only Q
  | next q _ ih => exact only_bind (q.only Q) fun x t e => ih x t e k
  | call a z _ ih =>
    refine only_bind (only_call (k _ (List.mem_cons_self ..) _ _ a)) fun rc t e => ?_
    by_cases n : rc = 0
    · exact ih rc t e n fun c m => k c (List.mem_cons_of_mem _ m)
    · exact (z rc t e n).1.only Q

/-- A run to the end has made every one of the calls. -/
theorem Makes.count {α : Type} {l : List Calls} {f : SolanaM α} {s : SvmState} (h : Makes l f s) :
    ∀ {a : α} {t : SvmState}, f s = .ok a t → t.cpiTrace.length = s.cpiTrace.length + l.length := by
  induction h with
  | quiet h => intro a t e; rw [h.2 a t e]; rfl
  | next q _ ih =>
    intro a t e
    obtain ⟨x, u, e1, e2⟩ := bind_ok.mp e
    rw [ih x u e1 e2, q.2 x u e1]
  | call c z _ ih =>
    intro a t e
    obtain ⟨rc, u, e1, e2⟩ := bind_ok.mp e
    by_cases n : rc = 0
    · rw [ih rc u e1 n e2, (call_recorded e1 n).1]; simp; omega
    · obtain ⟨-, x, v, w⟩ := z rc u e1 n; rw [w] at e2; cases e2

theorem bind_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

theorem err_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {e : UInt64} (h : m s = .err e t) : (m >>= f) s = .err e t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

theorem bind_next {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) : (m >>= f) >>= g = m >>= fun x => f x >>= g := by
  funext s
  show SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun x => SolanaM.bind (f x) g) s
  unfold SolanaM.bind
  cases m s <;> rfl

/-- One part after the other. -/
theorem Makes.append {α β : Type} {k l : List Calls} {m : SolanaM β} {f : β → SolanaM α} {s : SvmState} (a : Makes k m s)
    (b : ∀ x t, m s = .ok x t → Makes l (f x) t) : Makes (k ++ l) (m >>= f) s := by
  induction a with
  | quiet h => exact .next h b
  | next q h ih =>
    rw [bind_next]
    exact .next q fun x t e => ih x t e fun y u e' => b y u ((bind_err e).trans e')
  | call a z h ih =>
    rw [bind_next]
    refine .call a (fun rc t e n => ?_) fun rc t e n => ih rc t e n fun y u e' => b y u ((bind_err e).trans e')
    obtain ⟨q, x, u, e'⟩ := z rc t e n
    refine ⟨⟨fun h => ?_, fun a v w => ?_⟩, x, u, err_bind e'⟩
    · have := q.1 h; rw [e'] at this
      rw [err_bind e']; exact err_bind this
    · rw [err_bind e'] at w; cases w

/-- `f`, started in `s`, makes the calls `l`, and `P` holds for the state in which it succeeds. -/
def Runs {α : Type} (l : List Calls) (P : SvmState → Prop) (f : SolanaM α) (s : SvmState) : Prop :=
  Makes l f s ∧ ∀ a t, f s = .ok a t → P t

theorem Runs.next {α β : Type} {l : List Calls} {P : SvmState → Prop} {m : SolanaM β} {f : β → SolanaM α} {s : SvmState} [Silent m]
    (h : ∀ x t, m s = .ok x t → Runs l P (f x) t) : Runs l P (m >>= f) s :=
  ⟨.next (quiet m s) fun x t e => (h x t e).1, fun a t e => by
    obtain ⟨x, u, e1, e2⟩ := bind_ok.mp e; exact (h x u e1).2 a t e2⟩

theorem Runs.part {α β : Type} {k l : List Calls} {P : SvmState → Prop} {m : SolanaM β} {f : β → SolanaM α} {s : SvmState} (a : Makes k m s)
    (h : ∀ x t, m s = .ok x t → Runs l P (f x) t) : Runs (k ++ l) P (m >>= f) s :=
  ⟨a.append fun x t e => (h x t e).1, fun a t e => by
    obtain ⟨x, u, e1, e2⟩ := bind_ok.mp e; exact (h x u e1).2 a t e2⟩

theorem Runs.done {α : Type} {P : SvmState → Prop} {f : SolanaM α} {s : SvmState} [Silent f] (h : ∀ a t, f s = .ok a t → P t) : Runs [] P f s :=
  ⟨.quiet (quiet f s), h⟩


/-! ### What no other program changes -/

/-- The bytes of the account at `x` that only its owner may change: the header without the lamports, and 4104 bytes of data. -/
def Inside (x a : UInt64) : Prop :=
  x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + 4192 ∧ ¬ (x.toNat + 72 ≤ a.toNat ∧ a.toNat < x.toNat + 80)

/-- ASSUMED RUNTIME RULE. A program other than the one with the id `key` changes no byte `Inside` an account that
    `key` owns, whenever `key` calls it. It is a hypothesis of the theorems that use it, never an axiom. -/
def Shields (s : SvmState) (key : Pubkey) (x : UInt64) : Prop :=
  ∀ (m : SvmState) (inv : CpiInvocation), readPubkey m (x + 40) = key → readPubkey m inv.progKeyPtr ≠ key →
    ∀ a : UInt64, Inside x a → (s.cpiHandler m.mem inv).2 a = m.mem a

/-- ASSUMED RUNTIME RULE. No called program changes the key, at offset 8, of any of the `accounts`: after a call the
    runtime writes back lamports, owner, data length and data, never a key. The model's writeback windows name no key
    either, but it does not bound a window by the space the account really has. -/
def KeysKept (s : SvmState) (accounts : UInt64 → Prop) : Prop :=
  ∀ (m : UInt64 → UInt8) (inv : CpiInvocation) (x : UInt64), accounts x →
    ∀ a : UInt64, x.toNat + 8 ≤ a.toNat → a.toNat < x.toNat + 40 → (s.cpiHandler m inv).2 a = m a

theorem KeysKept.of {s t : SvmState} {accounts : UInt64 → Prop} (h : KeysKept s accounts) (e : t.cpiHandler = s.cpiHandler) : KeysKept t accounts := by
  intro m inv; rw [e]; exact h m inv

/-- The rule can be met: it holds of any called programs that change bytes only from the owner field on (owner, lamports,
    length, data with its room to grow) of accounts that do not overlap. -/
theorem keysKept_of_writes {s : SvmState} {accounts : UInt64 → Prop}
    (apart : ∀ x y, accounts x → accounts y → x = y ∨ x.toNat + 10328 ≤ y.toNat ∨ y.toNat + 10328 ≤ x.toNat)
    (writes : ∀ m inv a, (s.cpiHandler m inv).2 a ≠ m a → ∃ y, accounts y ∧ y.toNat + 40 ≤ a.toNat ∧ a.toNat < y.toNat + 10328) :
    KeysKept s accounts := by
  intro m inv x hx a l h
  refine Classical.byContradiction fun c => ?_
  obtain ⟨y, hy, l', h'⟩ := writes m inv a c
  rcases apart x y hx hy with e | e | e
  · subst e; omega
  · omega
  · omega

/-- No other program changed the account at `x`, and the called programs are the same. -/
structure Kept (x : UInt64) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, Inside x a → t.mem a = s.mem a
  handler : t.cpiHandler = s.cpiHandler

theorem Quiet.handler {α : Type} {f : SolanaM α} {s t : SvmState} {a : α} (q : Quiet f s) (e : f s = .ok a t) : t.cpiHandler = s.cpiHandler := by
  have k := q.1 s.cpiHandler
  change f s = _ at k
  rw [e] at k
  simp only [outcome, SvmStep.ok.injEq, true_and] at k
  exact congrArg (·.cpiHandler) k

theorem handler_ok {α : Type} {m : SolanaM α} [Silent m] {s t : SvmState} {a : α} (e : m s = .ok a t) : t.cpiHandler = s.cpiHandler :=
  (quiet m s).handler e

theorem call_handler {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) :
    t.cpiHandler = s.cpiHandler :=
  (sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ h).2.2.2.2.2.2.2.2

theorem Makes.handler {α : Type} {l : List Calls} {f : SolanaM α} {s : SvmState} (h : Makes l f s) :
    ∀ {a : α} {t : SvmState}, f s = .ok a t → t.cpiHandler = s.cpiHandler := by
  induction h with
  | quiet h => intro a t e; exact h.handler e
  | next q _ ih =>
    intro a t e
    obtain ⟨x, u, e1, e2⟩ := bind_ok.mp e
    exact (ih x u e1 e2).trans (q.handler e1)
  | call c z _ ih =>
    intro a t e
    obtain ⟨rc, u, e1, e2⟩ := bind_ok.mp e
    by_cases n : rc = 0
    · exact (ih rc u e1 n e2).trans (call_handler e1)
    · obtain ⟨-, x, v, w⟩ := z rc u e1 n; rw [w] at e2; cases e2

theorem Shields.of {s t : SvmState} {key : Pubkey} {x : UInt64} (h : Shields s key x) (e : t.cpiHandler = s.cpiHandler) : Shields t key x := by
  intro m inv; rw [e]; exact h m inv

/-- A byte that the called program leaves as it found it is the same after the call. -/
theorem call_same {ix infos n seeds k rc a : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t)
    (kept : (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 a = s.mem a) : t.mem a = s.mem a := by
  unfold callOf at kept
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
                · exact kept
                · rfl

/-- A call by the owner of the account at `x`, to another program, keeps that account. -/
theorem call_shields {ix infos n seeds k rc x : UInt64} {key : Pubkey} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t)
    (sh : Shields s key x) (own : readPubkey s (x + 40) = key)
    (other : readPubkey s (callOf s ix infos n seeds k).progKeyPtr ≠ key) : Kept x s t :=
  ⟨fun a ha => call_same h (sh s (callOf s ix infos n seeds k) own other a ha), call_handler h⟩

theorem Kept.refl (x : UInt64) (s : SvmState) : Kept x s s := ⟨fun _ _ => rfl, rfl⟩

theorem Kept.trans {x : UInt64} {s t u : SvmState} (a : Kept x s t) (b : Kept x t u) : Kept x s u :=
  ⟨fun y h => (b.mem y h).trans (a.mem y h), b.handler.trans a.handler⟩

/-- A field of the data of a kept account. -/
theorem Kept.word {x o : UInt64} {s t : SvmState} (h : Kept x s t) (big : x.toNat < 2 ^ 62) (l : o.toNat ≤ 4096) :
    t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact read64_same (by omega) fun a y z => h.mem a ⟨by omega, by omega, by omega⟩

theorem Kept.byte {x o : UInt64} {s t : SvmState} (h : Kept x s t) (big : x.toNat < 2 ^ 62) (l : o.toNat ≤ 4096) :
    t.readU8 (x + 88 + o) = s.readU8 (x + 88 + o) := by
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact h.mem _ ⟨by omega, by omega, by omega⟩

theorem Kept.name {x o : UInt64} {s t : SvmState} (h : Kept x s t) (big : x.toNat < 2 ^ 62) (l : o.toNat ≤ 4072) :
    readPubkey t (x + 88 + o) = readPubkey s (x + 88 + o) := by
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact key_same (by omega) fun a y z => h.mem a ⟨by omega, by omega, by omega⟩

/-- The program that owns a kept account is the same. -/
theorem Kept.owner {x : UInt64} {s t : SvmState} (h : Kept x s t) (big : x.toNat < 2 ^ 62) :
    readPubkey t (x + 40) = readPubkey s (x + 40) := by
  have e : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  exact key_same (by omega) fun a y z => h.mem a ⟨by omega, by omega, by omega⟩

end PerpUpG0003.Steps
