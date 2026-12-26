/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Verifier from the loader's state, whole: for each of its five operations, a run of the entry point is refused or it is
  the run of the operation's function, with the instruction's accounts, data and program id in the places that the function
  reads them from.
-/
import PerpUpG0004.LoaderEntry
import PerpUpG0004.Verifier.Program

set_option autoImplicit false

namespace PerpUpG0004.Loader.Verifier

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Verifier

variable {x : Instr} {s : SvmState}

/-! ### The dispatch -/

/-- What the Verifier runs for each first byte of the instruction data. -/
def dispatch (input : UInt64) (op : UInt8) : SolanaM Unit :=
  if op == 0 then runGraduation input
  else if op == 1 then runRelease input
  else if op == 2 then runOperating input
  else if op == 3 then runResolved input
  else if op == 4 then runEmptied input
  else SolanaM.fail Err.invalidInstructionData

/-- **The Verifier's dispatch**, as `Wrapper.dispatched` for the Wrapper. -/
theorem dispatched (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ ∃ input s, Block x s input 40 ∧ 1 ≤ x.data.size ∧
    entrypoint ACC_MEM_LO x.state = dispatch input (byteArrayRead x.data 0) s := opened b errMalformed dispatch

/-! ### The walk over the accounts -/

/-- The instruction asks for none of its first `n` accounts to sign or to be writable. -/
def ReadOnly (x : Instr) (n : Nat) : Prop := ∀ i < n, x.key i ∉ x.signers ∧ metaIsWritable x.metas (x.key i) = false

theorem read_only (b : x.Small) (k : Keeps x s) {i : Nat} (l : i < x.metas.length) (f : x.First i) {u : Unit} {t : SvmState}
    (h : requireReadOnly (x.slot i) s = .ok u t) : t = s ∧ x.key i ∉ x.signers ∧ metaIsWritable x.metas (x.key i) = false := by
  unfold requireReadOnly at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := writable_ok.mp h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨c2, x2⟩ := require_ok.mp h2
  rw [x2] at h
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨e3, x3⟩ := signer_ok.mp h3
  rw [x3] at h
  obtain ⟨c4, x4⟩ := require_ok.mp h
  have sh := k.shows b l f
  rw [e1] at c2
  rw [e3] at c4
  refine ⟨x4, fun m => ?_, ?_⟩
  · exact sh.signer.mpr m (by simpa using c4)
  · cases w : metaIsWritable x.metas (x.key i) with
    | false => rfl
    | true => exact absurd (by simpa using c2) (sh.writable.mpr w)

theorem ReadOnly.next {i : Nat} (r : ReadOnly x i) (f : x.key i ∉ x.signers ∧ metaIsWritable x.metas (x.key i) = false) :
    ReadOnly x (i + 1) := fun q l => by
  rcases Nat.lt_or_ge q i with lt | ge
  · exact r q lt
  · rw [show q = i by omega]; exact f

theorem collect_loop (b : x.Small) {cur arr i count : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collectLoop cur arr i count s = .ok u t) (one : 1 ≤ i.toNat) (le : i.toNat ≤ count.toNat)
    (at_ : cur = x.slot (i.toNat - 1)) (few : count.toNat ≤ x.metas.length) (room : arr.toNat + 8 * count.toNat ≤ TOP)
    (H : Handed x s arr i.toNat used) (d : Different x i.toNat) (r : ReadOnly x i.toNat) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧
      Different x count.toNat ∧ ReadOnly x count.toNat := by
  rw [collectLoop] at h
  split at h
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    obtain ⟨next, _, h1, h⟩ := bind_ok.mp h
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [at_, step, Nat.sub_add_cancel one] at h1
    cases h1
    obtain ⟨m, _, h2, h⟩ := bind_ok.mp h
    cases h2
    obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
    obtain ⟨c, e3⟩ := require_ok.mp h3
    rw [e3] at h
    have f : x.First i.toNat := by
      rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨-, f⟩ | ⟨n, -⟩
      · exact f
      · exact absurd (eq_of_beq c) n
    obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
    obtain ⟨e5, ro⟩ := read_only b H.keeps (by omega) f h5
    rw [e5] at h
    obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
    rw [store64_ok.mp h4] at h
    have p := place l' room
    have ix := step_index l' (Nat.le_trans few b.few)
    obtain ⟨H', w⟩ := H.push (v := x.slot i.toNat) (by omega) (by omega) p ⟨_, Nat.le_refl _, rfl, f, rfl⟩
    obtain ⟨w', z⟩ := collect_loop b h (by omega) (by omega) (by rw [ix]; rfl) few room (ix ▸ H') (ix ▸ d.next f) (ix ▸ r.next ro)
    exact ⟨(w.wide (by omega) (by omega)).trans w' (Nat.le_refl _) (Nat.le_refl _), z⟩
  · rename_i l
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    have e : i.toNat = count.toNat := by have : ¬ i.toNat < count.toNat := fun q => l (UInt64.lt_iff_toNat_lt.mpr q); omega
    exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, e ▸ H, e ▸ d, e ▸ r⟩
termination_by (count - i).toNat
decreasing_by exact loop_step (by assumption)

/-- **The Verifier's `collect`.** An accepted walk over `count` accounts leaves the list of them at `arr`, writes nothing else,
    and has found `count` different accounts, none of them writable or signing. -/
theorem collected (b : x.Small) {arr count : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collect (x.slot 0) arr count s = .ok u t) (one : 1 ≤ count.toNat) (few : count.toNat ≤ x.metas.length)
    (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr 0 used) : Wrote arr.toNat (8 * count.toNat) s t ∧
      Handed x t arr count.toNat used ∧ Different x count.toNat ∧ ReadOnly x count.toNat := by
  unfold collect at h
  obtain ⟨_, _, h0, h⟩ := bind_ok.mp h
  obtain ⟨e0, ro⟩ := read_only b H.keeps (Nat.lt_of_lt_of_le one few) (fun _ l => absurd l (Nat.not_lt_zero _)) h0
  rw [e0] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [store64_ok.mp h1] at h
  obtain ⟨H1, w⟩ := H.start (by omega) (by omega)
  obtain ⟨w', r⟩ := collect_loop b h (Nat.le_refl _) one before_one few room H1 different_one
    (ReadOnly.next (i := 0) (fun _ l => absurd l (Nat.not_lt_zero _)) ro)
  exact ⟨(w.wide (Nat.le_refl _) (Nat.add_le_add_left (Nat.mul_le_mul_left 8 one) _)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩

/-! ### The functions of the five operations -/

/-- What every function of the Verifier gets: the `n` accounts of the instruction, listed at `arr`, all different, none
    writable or signing, and `size` bytes of data. At most 152 bytes of the stack are in use. -/
structure Given (x : Instr) (s : SvmState) (arr : UInt64) (n size : Nat) : Prop where
  handed : Handed x s arr n 152
  all : x.metas.length = n
  size : x.data.size = size
  different : Different x n
  readOnly : ReadOnly x n

/-- **The five operations.** `Served x r`: `r` is the run of the function that belongs to the first byte of the instruction
    data, with the list of accounts, the place of the data and the place of the program's id as arguments. -/
inductive Served (x : Instr) : SvmStep Unit → Prop
  | graduation {s arr} : byteArrayRead x.data 0 = 0 → Given x s arr 14 Dat.size.toNat →
      Served x (assertGraduation arr x.dataAt x.programAt s)
  | release {s arr} : byteArrayRead x.data 0 = 1 → byteArrayRead x.data 11 = COMPONENTS → Given x s arr 8 12 →
      Served x (assertRelease arr x.dataAt s)
  | operating {s arr} : byteArrayRead x.data 0 = 2 → Given x s arr 8 1 → Served x (assertOperating arr x.programAt s)
  | resolved {s arr} : byteArrayRead x.data 0 = 3 → Given x s arr 3 1 → Served x (assertResolved arr x.programAt s)
  | emptied {s arr} : byteArrayRead x.data 0 = 4 → Given x s arr 4 1 → Served x (assertEmptied arr x.programAt s)

theorem shaped (b : x.Small) {input count len : UInt64} {used : Nat} {u : Unit} {t : SvmState} (B : Block x s input used)
    (h : shape input count len s = .ok u t) : t = s ∧ x.metas.length = count.toNat ∧ x.data.size = len.toNat := by
  unfold shape at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, x1⟩ := load64_ok.mp h1
  rw [x1] at h
  obtain ⟨_, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2] at h
  obtain ⟨c, x3⟩ := require_ok.mp h
  rw [e1, e2, B.count, B.size, Bool.and_eq_true] at c
  have := b.few
  have := b.ends
  exact ⟨x3, word_is (by omega) c.1, word_is (by omega) c.2⟩

/-- The part that all five share: room for the list, the place of the first account, the walk, then `rest`. -/
theorem listed (b : x.Small) {input count bytes : UInt64} {size : Nat} (B : Block x s input 40) (all : x.metas.length = count.toNat)
    (data : x.data.size = size) (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (fit : bytes.toNat = 8 * count.toNat)
    (small : bytes.toNat ≤ 112) (one : 1 ≤ count.toNat) (rest : UInt64 → SolanaM Unit) :
    let run := (do let arr ← stackAlloc bytes; collect (← loadU64 input 8) arr count; rest arr) s
    Refused run ∨ ∃ arr t, Given x t arr count.toNat size ∧ Block x t input 152 ∧ run = rest arr t := by
  dsimp only
  have top : TOP = 0x300000000 := rfl
  rcases refused_or (stackAlloc bytes) _ s with r | ⟨arr, s1, h1, e⟩
  · exact .inl r
  rw [e]
  obtain ⟨B1, sp, below⟩ := B.list h1 whole (by omega)
  rcases refused_or (loadU64 input 8) _ s1 with r | ⟨a0, s2, h2, e⟩
  · exact .inl r
  rw [e]
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [B1.first] at e2
  rw [e2, x2]
  rcases refused_or (collect (x.slot 0) arr count) _ s1 with r | ⟨u, t, h3, e⟩
  · exact .inl r
  rw [e]
  have high := B1.high
  obtain ⟨w, H, d, ro⟩ := collected b h3 one (Nat.le_of_eq all.symm) (by omega) (B1.none sp)
  have B2 := B1.walked w H.keeps (by omega)
  exact .inr ⟨arr, t, ⟨{ H with deep := by have := H.deep; omega }, all, data, d, ro⟩,
    { B2 with deep := by have := B2.deep; omega }, rfl⟩

theorem graduation (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 0) :
    Refused (runGraduation input s) ∨ Served x (runGraduation input s) := by
  unfold runGraduation
  rcases refused_or (shape input 14 Dat.size) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b B h
  rw [e, e1]
  rcases listed b (bytes := 112) B all size (by decide) (by decide) (by decide) (by decide)
    (fun arr => do assertGraduation arr (← loadU64 input 16) (← loadU64 input 32)) with r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · refine .inr ?_
    rw [e, load_then, load_then, B'.data, B'.program]
    exact .graduation op G

theorem operating (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 2) :
    Refused (runOperating input s) ∨ Served x (runOperating input s) := by
  unfold runOperating
  rcases refused_or (shape input 8 1) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b B h
  rw [e, e1]
  rcases listed b (bytes := 64) B all size (by decide) (by decide) (by decide) (by decide)
    (fun arr => do assertOperating arr (← loadU64 input 32)) with r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · refine .inr ?_
    rw [e, load_then, B'.program]
    exact .operating op G

theorem resolved (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 3) :
    Refused (runResolved input s) ∨ Served x (runResolved input s) := by
  unfold runResolved
  rcases refused_or (shape input 3 1) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b B h
  rw [e, e1]
  rcases listed b (bytes := 24) B all size (by decide) (by decide) (by decide) (by decide)
    (fun arr => do assertResolved arr (← loadU64 input 32)) with r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · refine .inr ?_
    rw [e, load_then, B'.program]
    exact .resolved op G

theorem emptied (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 4) :
    Refused (runEmptied input s) ∨ Served x (runEmptied input s) := by
  unfold runEmptied
  rcases refused_or (shape input 4 1) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b B h
  rw [e, e1]
  rcases listed b (bytes := 32) B all size (by decide) (by decide) (by decide) (by decide)
    (fun arr => do assertEmptied arr (← loadU64 input 32)) with r | ⟨arr, t, G, B', e⟩
  · exact .inl r
  · refine .inr ?_
    rw [e, load_then, B'.program]
    exact .emptied op G

theorem release (b : x.Small) {input : UInt64} (B : Block x s input 40) (op : byteArrayRead x.data 0 = 1) :
    Refused (runRelease input s) ∨ Served x (runRelease input s) := by
  unfold runRelease
  rcases refused_or (loadU64 input 24) _ s with r | ⟨len, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, x1⟩ := load64_ok.mp h
  rw [e, x1]
  rcases refused_or (SolanaM.require (len == 12) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c, x2⟩ := require_ok.mp h
  rw [e, x2]
  rw [e1, B.size] at c
  have size : x.data.size = 12 := word_is (by have := b.ends; omega) c
  rcases refused_or (loadU64 input 16) _ s with r | ⟨data, _, h, e⟩
  · exact .inl r
  obtain ⟨e3, x3⟩ := load64_ok.mp h
  rw [B.data] at e3
  rw [e, x3, e3]
  rcases refused_or (loadU8 x.dataAt 11) _ s with r | ⟨parts, _, h, e⟩
  · exact .inl r
  obtain ⟨e4, x4⟩ := load8_ok.mp h
  rw [e, x4]
  rcases refused_or (SolanaM.require (parts == COMPONENTS) errComponentCount) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c5, x5⟩ := require_ok.mp h
  rw [e, x5]
  have parts_ : byteArrayRead x.data 11 = COMPONENTS :=
    ((B.keeps.data_byte b (o := 11) (by omega)).symm.trans e4.symm).trans (eq_of_beq c5)
  rcases refused_or (shape input 8 12) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e6, all, -⟩ := shaped b B h
  rw [e, e6]
  rcases listed b (bytes := 64) B all size (by decide) (by decide) (by decide) (by decide)
    (fun arr => assertRelease arr x.dataAt) with r | ⟨arr, t, G, -, e⟩
  · exact .inl r
  · rw [e]; exact .inr (.release op parts_ G)

/-- **The Verifier from the loader's state.** Take the state that the runtime model's loader makes of any instruction whose
    input is `Small`. The run of the entry point is refused, or it is the run of one of the five functions (`Served`): the
    instruction has exactly the accounts and the data length of that operation, all accounts are different, none is writable or
    signs, and the function finds each account as the chain stores it (`Handed.shows`). -/
theorem from_loader (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ Served x (entrypoint ACC_MEM_LO x.state) := by
  rcases dispatched b with r | ⟨input, s, B, -, e⟩
  · exact .inl r
  rw [e]
  unfold dispatch
  split
  · rename_i c; exact graduation b B (eq_of_beq c)
  split
  · rename_i c; exact release b B (eq_of_beq c)
  split
  · rename_i c; exact operating b B (eq_of_beq c)
  split
  · rename_i c; exact resolved b B (eq_of_beq c)
  split
  · rename_i c; exact emptied b B (eq_of_beq c)
  · exact .inl fun _ _ h => by cases h

end PerpUpG0004.Loader.Verifier
