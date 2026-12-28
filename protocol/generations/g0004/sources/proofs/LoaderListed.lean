/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The opening of the entry points that make room for the list of accounts together with the five words about the input, and the
  walk with one permitted pair. The Register and the Curve begin like this. Then the layout of a list as the statements about
  functions ask for it, for every program.
-/
import PerpUpG0004.LoaderEntry
import PerpUpG0004.CallRules

set_option autoImplicit false

namespace PerpUpG0004.Loader

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.CallFrame

variable {x : Instr} {s : SvmState}

/-! ### The opening -/

/-- The text of such an opening. `rest` gets the place of the five words, the place for the list and the first byte of the
    instruction data. -/
def openingListed (bad bytes : UInt64) (raw : Ptr) (rest : UInt64 → UInt64 → UInt8 → SolanaM Unit) : SolanaM Unit := do
  let (n, a0, ix, program) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) bad
  let input ← stackAlloc 40
  let arr ← stackAlloc bytes
  storeU64 input 0 n
  storeU64 input 8 a0
  storeU64 input 16 ix.ptr
  storeU64 input 24 ix.len
  storeU64 input 32 program
  let op ← loadU8 ix.ptr 0
  rest input arr op

/-- **From the loader's state to the operation**, as `opened`: here the state differs from the loader's by the five words and by
    `bytes` bytes of stack below them, which begin at `arr`. -/
theorem opened_listed (b : x.Small) (bad bytes : UInt64) (rest : UInt64 → UInt64 → UInt8 → SolanaM Unit)
    (whole : (bytes + 7) &&& 0xFFFFFFFFFFFFFFF8 = bytes) (small : bytes.toNat ≤ 4096) :
    Refused (openingListed bad bytes ACC_MEM_LO rest x.state) ∨ ∃ input arr s, Block x s input (40 + bytes.toNat) ∧
      s.stackSp = arr ∧ arr.toNat + bytes.toNat = input.toNat ∧ 1 ≤ x.data.size ∧
      openingListed bad bytes ACC_MEM_LO rest x.state = rest input arr (byteArrayRead x.data 0) s := by
  have top : TOP = 0x300000000 := rfl
  unfold openingListed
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
  rcases refused_or (stackAlloc bytes) _ t with r | ⟨arr, t', h', e⟩
  · exact .inl r
  rw [e]
  obtain ⟨place', sp', -⟩ := alloc_ok h' whole (by rw [sp]; omega)
  have k' := k.alloc h' (by rw [sp']; omega)
  rw [sp] at place'
  have block := stored k' (input := input) (used := 40 + bytes.toNat) (by rw [sp']; omega) (Nat.le_of_eq place) (by rw [sp']; omega)
  refine .inr ⟨input, arr, _, block, sp', place', size, ?_⟩
  rw [← block.keeps.data_byte b (Nat.lt_of_lt_of_le (Nat.zero_lt_one) size), show UInt64.ofNat 0 = 0 from rfl]
  rw [← specs_length]
  rfl

/-! ### One permitted pair -/

/-- Each of the first `n` positions names an account that no earlier one names, or it is the position `i` with
    `alias = i * 256 + j` and names the key of the earlier position `j`. -/
def Permitted (x : Instr) (alias : UInt64) (n : Nat) : Prop :=
  ∀ i < n, x.First i ∨ ∃ j < i, i * 256 + j = alias.toNat ∧ x.First j ∧ x.key j = x.key i

/-- With 0 no account is repeated. -/
theorem Permitted.different {n : Nat} (p : Permitted x 0 n) : Different x n := fun i l => by
  rcases p i l with f | ⟨j, lj, e, -⟩
  · exact f
  · rw [show (0 : UInt64).toNat = 0 from rfl] at e; omega

/-- Two positions that are not the pair name different keys. -/
theorem Permitted.keys {alias : UInt64} {n i j : Nat} (p : Permitted x alias n) (l : j < i) (li : i < n)
    (ne : i * 256 + j ≠ alias.toNat) (small : i < 256) : x.key i ≠ x.key j := fun e => by
  have back : ∃ q ≤ j, x.First q ∧ x.key q = x.key j := by
    rcases p j (Nat.lt_trans l li) with f | ⟨q, lq, -, f, k⟩
    · exact ⟨j, Nat.le_refl _, f, rfl⟩
    · exact ⟨q, Nat.le_of_lt lq, f, k⟩
  rcases p i li with f | ⟨q, lq, eq, f, k⟩
  · exact f j l e.symm
  · rcases p j (Nat.lt_trans l li) with g | ⟨r, lr, er, -, -⟩
    · exact ne (by rw [← eq, first_same f g (k.trans e)])
    · omega

/-! ### The walk with one permitted pair -/

theorem loop_step {i count : UInt64} (h : i < count) : (count - (i + 1)).toNat < (count - i).toNat := by
  have l : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have big := count.toNat_lt
  have one : (1 : UInt64).toNat = 1 := rfl
  have e : (i + 1).toNat = i.toNat + 1 := plus (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
  omega

/-- The text of the loop with which the Register and the Curve walk over the accounts, as an equation about the loop. -/
def PairLoop (loop : UInt64 → UInt64 → SolanaM Unit) (arr count alias bad : UInt64) : Prop := ∀ cur i, loop cur i =
  if _h : i < count then do
    let next ← AccountView.nextCursor cur
    let marker ← rawLoadU8 next
    if marker == ABI.nonDupMarker then
      storeU64 arr (8 * i) next
    else
      SolanaM.require (i * 256 + marker.toUInt64 == alias) bad
      storeU64 arr (8 * i) (← loadU64 arr (8 * (alias &&& 15)))
    loop next (i + 1)
  else return ()

theorem pair_loop (b : x.Small) {loop : UInt64 → UInt64 → SolanaM Unit} {cur arr i count alias bad : UInt64} {used : Nat} {u : Unit}
    {s t : SvmState} (text : PairLoop loop arr count alias bad)
    (h : loop cur i s = .ok u t) (low : alias.toNat % 256 < 16) (one : 1 ≤ i.toNat)
    (le : i.toNat ≤ count.toNat) (at_ : cur = x.slot (i.toNat - 1)) (few : count.toNat ≤ x.metas.length)
    (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr i.toNat used) (d : Permitted x alias i.toNat) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧ Permitted x alias count.toNat := by
  rw [text] at h
  split at h
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    obtain ⟨next, _, h1, h⟩ := bind_ok.mp h
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [at_, step, Nat.sub_add_cancel one] at h1
    cases h1
    obtain ⟨m, _, h2, h⟩ := bind_ok.mp h
    cases h2
    have p := place l' room
    have ix := step_index l' (Nat.le_trans few b.few)
    have few' := b.few
    have grow (q : x.First i.toNat ∨ ∃ j < i.toNat, i.toNat * 256 + j = alias.toNat ∧ x.First j ∧ x.key j = x.key i.toNat) :
        Permitted x alias (i + 1).toNat := fun j lj => by
      rcases Nat.lt_or_ge j i.toNat with lt | ge
      · exact d j lt
      · rw [show j = i.toNat by omega]; exact q
    split at h
    · rename_i c
      obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h4] at h
      have f : x.First i.toNat := by
        rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨-, f⟩ | ⟨n, -⟩
        · exact f
        · exact absurd (eq_of_beq c) n
      obtain ⟨H', w⟩ := H.push (v := x.slot i.toNat) (by omega) (by omega) p ⟨_, Nat.le_refl _, rfl, f, rfl⟩
      obtain ⟨w', r⟩ := pair_loop b text h low (by omega) (by omega) (by rw [ix]; rfl) few room (ix ▸ H') (grow (.inl f))
      exact ⟨(w.wide (by omega) (by omega)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩
    · rename_i c
      obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
      obtain ⟨e, e3⟩ := require_ok.mp h3
      rw [e3] at h
      obtain ⟨v, _, h4, h⟩ := bind_ok.mp h
      obtain ⟨ev, e4⟩ := load64_ok.mp h4
      rw [e4] at h
      obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h5] at h
      obtain ⟨j, lj, mj, fj, kj⟩ : ∃ j < i.toNat, _ := by
        rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨m, -⟩ | ⟨-, q⟩
        · exact absurd (beq_iff_eq.mpr m) c
        · exact q
      have pair : i.toNat * 256 + j = alias.toNat := by
        have c256 : (256 : UInt64).toNat = 256 := rfl
        rw [← eq_of_beq e, mj, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt8.toNat_ofNat', c256,
          Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (a := i.toNat * 256) (by omega), Nat.mod_eq_of_lt (by omega)]
      have tw : (alias &&& 15).toNat = j := by
        rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      obtain ⟨j', -, ej, fj', kj'⟩ := H.list (alias &&& 15) (by omega)
      rw [tw] at kj'
      have entry : ∃ q ≤ i.toNat, v = x.slot q ∧ x.First q ∧ x.key q = x.key i.toNat :=
        ⟨j, Nat.le_of_lt lj, by rw [ev, ej, first_same fj' fj kj'], fj, kj⟩
      obtain ⟨H', w⟩ := H.push (by omega) (by omega) p entry
      obtain ⟨w', r⟩ := pair_loop b text h low (by omega) (by omega) (by rw [ix]; rfl) few room (ix ▸ H')
        (grow (.inr ⟨j, lj, pair, fj, kj⟩))
      exact ⟨(w.wide (by omega) (by omega)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩
  · rename_i l
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    have e : i.toNat = count.toNat := by have : ¬ i.toNat < count.toNat := fun q => l (UInt64.lt_iff_toNat_lt.mpr q); omega
    exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, e ▸ H, e ▸ d⟩
termination_by (count - i).toNat
decreasing_by all_goals exact loop_step (by assumption)

/-- **The walk with one permitted pair.** An accepted walk over `count` accounts leaves the list of them at `arr`, writes nothing
    else, and has found no account repeated but the one pair that `alias` names, if it names one. -/
theorem pair_listed (b : x.Small) {loop : UInt64 → UInt64 → SolanaM Unit} {arr count alias bad : UInt64} {used : Nat} {u : Unit}
    {s t : SvmState} (text : PairLoop loop arr count alias bad) (h : loop (x.slot 0) 1 (s.writeU64 (arr + 0) (x.slot 0)) = .ok u t)
    (low : alias.toNat % 256 < 16) (one : 1 ≤ count.toNat) (few : count.toNat ≤ x.metas.length)
    (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr 0 used) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧ Permitted x alias count.toNat := by
  obtain ⟨H1, w⟩ := H.start (by omega) (by omega)
  obtain ⟨w', r⟩ := pair_loop b text h low (Nat.le_refl _) one before_one few room H1 fun q l => .inl (different_one q l)
  exact ⟨(w.wide (Nat.le_refl _) (Nat.add_le_add_left (Nat.mul_le_mul_left 8 one) _)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩

/-- The instruction has this first byte of data, so many accounts, and so many bytes of data. -/
structure Sent (x : Instr) (op : UInt8) (accounts bytes : Nat) : Prop where
  op : byteArrayRead x.data 0 = op
  accounts : x.metas.length = accounts
  bytes : x.data.size = bytes

theorem Sent.other {op op' : UInt8} {accounts bytes : Nat} (h : Sent x op accounts bytes) (e : byteArrayRead x.data 0 = op')
    (ne : op' ≠ op) : False := ne (e.symm.trans h.op)

/-! ### The layout of the list -/

/-- **What an entry point hands over, as the statements about functions ask for it:** `n` accounts at `arr`, laid out by the
    loader (`Input`, `Spaced` with the loader's room, `Recorded` lengths), the data and the program's id above the stack, a stack
    pointer of at least 120,000, nothing changed outside the stack in use since the loader (`Keeps`: by `Keeps.data_byte`,
    `data_half`, `data_word` and `data_key` the data in memory are those of the instruction), and at each position that the
    instruction names the account of that key as the chain stores it, with the marks for signing and writing as the instruction
    asks (`Shows`). -/
structure Laid (x : Instr) (s : SvmState) (arr : UInt64) (n : Nat) : Prop where
  keeps : Keeps x s
  input : Input s arr n
  spaced : Spaced (roomOf s) s arr n
  recorded : Recorded s arr n
  program : Near s x.programAt
  data : Near s x.dataAt
  room : 120000 ≤ s.stackSp.toNat
  top : s.stackSp.toNat < ACC_MEM_LO.toNat
  id : readPubkey s x.programAt = x.program
  shows : ∀ i : UInt64, i.toNat < x.metas.length → Shows x s (s.readU64 (arr + 8 * i)) i.toNat
  /-- Every position holds the loader's entry for the first position that names the same key. -/
  place : ∀ i : UInt64, i.toNat < x.metas.length → ∃ j ≤ i.toNat, s.readU64 (arr + 8 * i) = x.slot j ∧ x.First j ∧ x.key j = x.key i.toNat
  /-- Position 0 holds the loader's first entry. -/
  first : 0 < n → s.readU64 (arr + 8 * 0) = x.slot 0
  /-- The data and the program's id lie beside every account, and are none of them. -/
  outside : ∀ p : UInt64, x.dataAt.toNat ≤ p.toNat → p.toNat < 2 ^ 62 → Account p ∧ ∀ i : UInt64, i.toNat < n →
    Beside (roomOf s) (s.readU64 (arr + 8 * i)) p ∧ p ≠ s.readU64 (arr + 8 * i)

theorem Laid.lengths {s : SvmState} {arr : UInt64} {n : Nat} (p : Laid x s arr n) : Lengths (roomOf s) s arr n :=
  p.recorded.lengths

theorem Handed.laid {s : SvmState} {arr : UInt64} {n used : Nat} (H : Handed x s arr n used) (b : x.Small) (small : used ≤ 4096)
    (all : x.metas.length = n) : Laid x s arr n := by
  have deep := H.deep
  have low := H.low
  have high := H.high
  have top : TOP = 0x300000000 := rfl
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨d1, d2, d3⟩ := data_place b
  exact {
    keeps := H.keeps
    input := H.input b
    spaced := H.spaced b
    recorded := H.recorded b
    program := ⟨by omega, by omega⟩
    data := ⟨by omega, by omega⟩
    room := by omega
    top := by omega
    id := H.keeps.program_key b
    shows := fun i l => H.shows b i (all ▸ l)
    place := fun i l => H.list i (all ▸ l)
    first := fun l => by
      obtain ⟨j, lj, e, -⟩ := H.list 0 l
      rwa [Nat.le_zero.mp lj] at e
    outside := fun p above fin => ⟨⟨by omega, by omega⟩, fun i l => by
      have q := H.before_data b i l
      have big : 10240 ≤ roomOf s (s.readU64 (arr + 8 * i)) := Nat.le_add_left _ _
      have lt : (s.readU64 (arr + 8 * i)).toNat + 88 + roomOf s (s.readU64 (arr + 8 * i)) ≤ p.toNat := Nat.le_trans q above
      exact ⟨⟨.inr (.inl (by omega)), fun _ => lt⟩, fun e => by rw [← e] at lt; omega⟩⟩ }

/-- Where all accounts are different, one position has another key than any list of other positions. -/
theorem Handed.apart {s : SvmState} {arr : UInt64} {n used : Nat} (H : Handed x s arr n used) (b : x.Small) (d : Different x n)
    {i : UInt64} {js : List UInt64} (l : i.toNat < n) (h : js.all (fun j => decide (j.toNat < n) && j != i) = true) :
    CallRules.KeyApart s arr i js := fun j m => by
  have q := List.all_eq_true.mp h j m
  rw [Bool.and_eq_true] at q
  exact H.keys_apart b d i j l (of_decide_eq_true q.1) fun e => bne_iff_ne.mp q.2 e.symm

end PerpUpG0004.Loader
