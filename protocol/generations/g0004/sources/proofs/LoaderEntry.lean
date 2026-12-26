/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The steps by which an entry point gets from the loader's state to a function: reading the input, five words about it on the
  stack, the operation byte, and the list of accounts. The Wrapper and the Verifier share the text `opening`. The lemmas about
  the list are about one step of a walk over the accounts, so that each program's own loop follows by a short induction
  (LoaderWrapper.lean, LoaderVerifier.lean).
-/
import PerpUpG0004.LoaderInput

set_option autoImplicit false

namespace PerpUpG0004.Loader

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps

/-! ### Refused runs -/

/-- The run ends with an error. The runtime then keeps nothing of what it wrote. -/
def Refused (r : SvmStep Unit) : Prop := ∀ u t, r ≠ .ok u t

/-- A run is refused in its first step, or it goes on from an accepted one. -/
theorem refused_or {α : Type} (m : SolanaM α) (f : α → SolanaM Unit) (s : SvmState) :
    Refused ((m >>= f) s) ∨ ∃ a t, m s = .ok a t ∧ (m >>= f) s = f a t := by
  show Refused (SolanaM.bind m f s) ∨ ∃ a t, m s = .ok a t ∧ SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  cases m s with
  | ok a t => exact .inr ⟨a, t, rfl, rfl⟩
  | err e t => exact .inl fun _ _ h => by cases h

theorem load_then {p o : UInt64} {f : UInt64 → SolanaM Unit} {s : SvmState} : (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl

variable {x : Instr} {s : SvmState}

/-! ### Steps that change only the stack -/

theorem Keeps.write (k : Keeps x s) {p v : UInt64} (low : s.stackSp.toNat ≤ p.toNat) (l : p.toNat + 8 ≤ TOP) :
    Keeps x (s.writeU64 p v) := by
  refine ⟨?_, fun a h => ?_⟩
  · obtain ⟨r, -⟩ := k
    generalize s.mem = m at r
    generalize s.stackSp = q at r
    rw [r]; rfl
  · change a.toNat < s.stackSp.toNat ∨ _ at h
    exact ((wrote64 s (by unfold TOP at l; omega)).mem a (by omega)).trans (k.mem a h)

theorem Keeps.alloc (k : Keeps x s) {n p : UInt64} {t : SvmState} (h : stackAlloc n s = .ok p t)
    (down : t.stackSp.toNat ≤ s.stackSp.toNat) : Keeps x t := by
  simp only [stackAlloc, rawStackAlloc, SvmStep.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨by obtain ⟨r, -⟩ := k; generalize s.mem = m at r; generalize s.stackSp = q at r; rw [r],
    fun a l => k.mem a (l.imp_left fun l => Nat.lt_of_lt_of_le l down)⟩

/-! ### The five words about the input -/

/-- At `input` on the stack stand the number of accounts, the place of the first one, the place and the length of the
    instruction data and the place of the program's id. -/
structure Block (x : Instr) (s : SvmState) (input : UInt64) (used : Nat) : Prop where
  keeps : Keeps x s
  low : s.stackSp.toNat ≤ input.toNat
  high : input.toNat + 40 ≤ TOP
  deep : TOP ≤ s.stackSp.toNat + used
  count : s.readU64 (input + 0) = UInt64.ofNat x.metas.length
  first : s.readU64 (input + 8) = x.slot 0
  data : s.readU64 (input + 16) = x.dataAt
  size : s.readU64 (input + 24) = UInt64.ofNat x.data.size
  program : s.readU64 (input + 32) = x.programAt

/-- The five stores of an entry point. -/
def stores (input n a0 data len program : UInt64) (s : SvmState) : SvmState :=
  ((((s.writeU64 (input + 0) n).writeU64 (input + 8) a0).writeU64 (input + 16) data).writeU64
    (input + 24) len).writeU64 (input + 32) program

theorem stored (k : Keeps x s) {input : UInt64} {used : Nat} (low : s.stackSp.toNat ≤ input.toNat) (high : input.toNat + 40 ≤ TOP)
    (deep : TOP ≤ s.stackSp.toNat + used) :
    Block x (stores input (UInt64.ofNat x.metas.length) (x.slot 0) x.dataAt (UInt64.ofNat x.data.size) x.programAt s)
      input used := by
  have top : TOP = 0x300000000 := rfl
  have a0 : (input + 0).toNat = input.toNat + 0 := plus (by simp; omega)
  have a1 : (input + 8).toNat = input.toNat + 8 := plus (by simp; omega)
  have a2 : (input + 16).toNat = input.toNat + 16 := plus (by simp; omega)
  have a3 : (input + 24).toNat = input.toNat + 24 := plus (by simp; omega)
  have a4 : (input + 32).toNat = input.toNat + 32 := plus (by simp; omega)
  have other (s : SvmState) (w r v : UInt64) (hw : w.toNat + 8 ≤ TOP) (hr : r.toNat + 8 ≤ TOP)
      (d : r.toNat + 8 ≤ w.toNat ∨ w.toNat + 8 ≤ r.toNat) : (s.writeU64 w v).readU64 r = s.readU64 r :=
    MemBytes.readU64_writeU64_disj s w r v (by omega) (by omega) d
  have same (s : SvmState) (w v : UInt64) : (s.writeU64 w v).readU64 w = v := SvmState.readU64_writeU64_same s w v
  unfold stores
  have at_ {p : UInt64} (h : input.toNat ≤ p.toNat) : s.stackSp.toNat ≤ p.toNat := Nat.le_trans low h
  refine ⟨((((k.write (at_ ?_) ?_).write (at_ ?_) ?_).write (at_ ?_) ?_).write (at_ ?_) ?_).write (at_ ?_) ?_, low, high, deep,
    ?_, ?_, ?_, ?_, same ..⟩ <;> try omega
  · rw [other _ _ _ _ (by omega) (by omega) (by omega), other _ _ _ _ (by omega) (by omega) (by omega),
      other _ _ _ _ (by omega) (by omega) (by omega), other _ _ _ _ (by omega) (by omega) (by omega), same]
  · rw [other _ _ _ _ (by omega) (by omega) (by omega), other _ _ _ _ (by omega) (by omega) (by omega),
      other _ _ _ _ (by omega) (by omega) (by omega), same]
  · rw [other _ _ _ _ (by omega) (by omega) (by omega), other _ _ _ _ (by omega) (by omega) (by omega), same]
  · rw [other _ _ _ _ (by omega) (by omega) (by omega), same]

/-- The words stay through steps that write only below them. -/
theorem Block.keep {t : SvmState} {input : UInt64} {used more : Nat} (h : Block x s input used) (k : Keeps x t)
    (same : ∀ a : UInt64, input.toNat ≤ a.toNat → t.mem a = s.mem a) (low : t.stackSp.toNat ≤ input.toNat)
    (deep : TOP ≤ t.stackSp.toNat + more) : Block x t input more := by
  have top : TOP = 0x300000000 := rfl
  have high := h.high
  have w (o : UInt64) (l : o.toNat ≤ 32) : t.readU64 (input + o) = s.readU64 (input + o) := by
    have e : (input + o).toNat = input.toNat + o.toNat := plus (by omega)
    exact read64_same (by omega) fun a la _ => same a (by omega)
  exact ⟨k, low, high, deep, (w 0 (by decide)).trans h.count, (w 8 (by decide)).trans h.first, (w 16 (by decide)).trans h.data,
    (w 24 (by decide)).trans h.size, (w 32 (by decide)).trans h.program⟩

/-! ### The entry point's opening -/

/-- The text with which the entry points of the Wrapper and of the Verifier begin. `rest` gets the place of the five words
    and the first byte of the instruction data. -/
def opening (bad : UInt64) (raw : Ptr) (rest : UInt64 → UInt8 → SolanaM Unit) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) bad
  let input ← stackAlloc 40
  storeU64 input 0 n
  storeU64 input 8 a0
  storeU64 input 16 ix.ptr
  storeU64 input 24 ix.len
  storeU64 input 32 program
  let op ← loadU8 ix.ptr 0
  rest input op

/-- **From the loader's state to the operation.** The run is refused, or the instruction has at least one byte of data and the
    run is the one of `rest` with that byte, from a state that differs from the loader's only by the five words. -/
theorem opened (b : x.Small) (bad : UInt64) (rest : UInt64 → UInt8 → SolanaM Unit) :
    Refused (opening bad ACC_MEM_LO rest x.state) ∨ ∃ input s, Block x s input 40 ∧ 1 ≤ x.data.size ∧
      opening bad ACC_MEM_LO rest x.state = rest input (byteArrayRead x.data 0) s := by
  unfold opening
  rcases refused_or (Input.parseIxOnly ACC_MEM_LO) _ x.state with r | ⟨a, t, h, e⟩
  · exact .inl r
  rw [e]
  rw [(valid_start b).parseIxOnly_valid] at h
  cases h
  dsimp only
  rcases refused_or (SolanaM.require _ bad) _ x.state with r | ⟨a, t, h, e⟩
  · exact .inl r
  rw [e]
  obtain ⟨some, rfl⟩ := require_ok.mp h
  have size : 1 ≤ x.data.size := by
    have q : (1 : UInt64) ≤ UInt64.ofNat x.data.size := of_decide_eq_true some
    have q' := UInt64.le_iff_toNat_le.mp q
    rw [data_size b] at q'; exact q'
  rcases refused_or (stackAlloc 40) _ x.state with r | ⟨input, t, h, e⟩
  · exact .inl r
  rw [e]
  obtain ⟨place, sp, -⟩ := alloc_ok h (by decide) (by rw [start_sp]; decide)
  have k := keeps_start.alloc h (by rw [sp]; omega)
  rw [start_sp] at place
  change input.toNat + 40 = TOP at place
  have block := stored k (input := input) (used := 40) (by rw [sp]; exact Nat.le_refl _) (Nat.le_of_eq place)
    (by rw [sp, place]; exact Nat.le_refl _)
  refine .inr ⟨input, _, block, size, ?_⟩
  rw [← block.keeps.data_byte b (Nat.lt_of_lt_of_le (Nat.zero_lt_one) size), show UInt64.ofNat 0 = 0 from rfl]
  rw [← specs_length]
  rfl

/-! ### The account count and the data length -/

theorem word_is {n : Nat} {v : UInt64} (few : n < 2 ^ 64) (h : (UInt64.ofNat n == v) = true) : n = v.toNat := by
  have := congrArg UInt64.toNat (eq_of_beq h)
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt few] at this

/-! ### The walk over the accounts -/

/-- Room for the list, below the five words. -/
theorem Block.list {t : SvmState} {input arr n : UInt64} {used : Nat} (h : Block x s input used) (al : stackAlloc n s = .ok arr t)
    (whole : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) (room : used + n.toNat ≤ TOP) :
    Block x t input (used + n.toNat) ∧ t.stackSp = arr ∧ arr.toNat + n.toNat ≤ input.toNat := by
  have deep := h.deep
  have low := h.low
  obtain ⟨place, sp, u⟩ := alloc_ok al whole (by omega)
  refine ⟨h.keep (h.keeps.alloc al (by rw [sp]; omega)) (fun a l => u.mem a (by omega)) (by rw [sp]; omega)
    (by rw [sp]; omega), sp, by omega⟩

/-- An empty list. -/
theorem Block.none {input arr : UInt64} {used : Nat} (h : Block x s input used) (sp : s.stackSp = arr) : Handed x s arr 0 used :=
  ⟨h.keeps, Nat.zero_le _, by rw [sp]; exact Nat.le_refl _, h.deep, by have := h.low; have := h.high; rw [← sp]; omega,
    fun _ l => absurd l (Nat.not_lt_zero _)⟩

/-- **One step of a walk:** the next position gets the entry in which the loader wrote the account named there. -/
theorem Handed.push {arr p v : UInt64} {i used : Nat} (h : Handed x s arr i used) (room : arr.toNat + 8 * (i + 1) ≤ TOP)
    (few : i < x.metas.length) (at_ : p.toNat = arr.toNat + 8 * i) (entry : ∃ j ≤ i, v = x.slot j ∧ x.First j ∧ x.key j = x.key i) :
    Handed x (s.writeU64 p v) arr (i + 1) used ∧ Wrote p.toNat 8 s (s.writeU64 p v) := by
  have top : TOP = 0x300000000 := rfl
  refine ⟨⟨h.keeps.write (by have := h.low; omega) (by omega), few, h.low, h.deep, room, fun q l => ?_⟩, wrote64 s (by omega)⟩
  have eight : (8 : UInt64).toNat = 8 := rfl
  have w : (8 * q).toNat = 8 * q.toNat := by rw [UInt64.toNat_mul, eight]; omega
  have a : (arr + 8 * q).toNat = arr.toNat + 8 * q.toNat := by rw [plus (by omega), w]
  rcases Nat.lt_or_ge q.toNat i with lt | ge
  · rw [MemBytes.readU64_writeU64_disj s p _ v (by omega) (by omega) (by omega)]
    exact h.list q lt
  · have e : q.toNat = i := by omega
    have pe : arr + 8 * q = p := UInt64.toNat_inj.mp (by omega)
    rw [pe, SvmState.readU64_writeU64_same, e]
    exact entry

/-- The first step of every walk: position 0. -/
theorem Handed.start {arr : UInt64} {used : Nat} (h : Handed x s arr 0 used) (room : arr.toNat + 8 ≤ TOP)
    (some : 0 < x.metas.length) :
    Handed x (s.writeU64 (arr + 0) (x.slot 0)) arr (1 : UInt64).toNat used ∧
      Wrote arr.toNat (8 * 1) s (s.writeU64 (arr + 0) (x.slot 0)) := by
  obtain ⟨a, w⟩ := h.push (p := arr + 0) (v := x.slot 0) room some (by rw [UInt64.add_zero]; rfl)
    ⟨0, Nat.le_refl _, rfl, fun _ l => absurd l (Nat.not_lt_zero _), rfl⟩
  exact ⟨a, by rw [UInt64.add_zero] at w ⊢; exact w⟩

theorem before_one : x.slot 0 = x.slot ((1 : UInt64).toNat - 1) := congrArg x.slot (show 0 = (1 : UInt64).toNat - 1 from rfl)

theorem different_one : Different x (1 : UInt64).toNat := fun q l => by
  have z : q = 0 := Nat.lt_one_iff.mp l
  rw [z]; exact fun _ l => absurd l (Nat.not_lt_zero _)

/-- Where a loop writes position `i` of the list. -/
theorem place {arr i : UInt64} {n : Nat} (l : i.toNat < n) (room : arr.toNat + 8 * n ≤ TOP) :
    (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
  have top : TOP = 0x300000000 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have w : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul, eight]; omega
  rw [plus (by omega), w]

theorem step_index {i : UInt64} {n : Nat} (l : i.toNat < n) (few : n ≤ 255) : (i + 1).toNat = i.toNat + 1 := plus (by
  have : (1 : UInt64).toNat = 1 := rfl
  omega)

/-- The five words lie above the list, so they stay through the walk. -/
theorem Block.walked {t : SvmState} {input arr : UInt64} {used n : Nat} (h : Block x s input used)
    (w : Wrote arr.toNat (8 * n) s t) (k : Keeps x t) (below : arr.toNat + 8 * n ≤ input.toNat) : Block x t input used :=
  h.keep k (fun a l => w.mem a (.inr (by omega))) (by rw [w.sp]; exact h.low) (by rw [w.sp]; exact h.deep)

theorem Different.next {i : Nat} (d : Different x i) (f : x.First i) : Different x (i + 1) := fun q l => by
  rcases Nat.lt_or_ge q i with lt | ge
  · exact d q lt
  · rw [show q = i by omega]; exact f

end PerpUpG0004.Loader
