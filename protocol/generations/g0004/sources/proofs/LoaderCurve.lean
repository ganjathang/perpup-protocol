/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Curve from the loader's state, whole: for each of its eight operations, a run of the entry point is refused or it is the run
  of the operation's function, with the instruction's accounts, data and program id in the places that the function reads them
  from.
-/
import PerpUpG0004.LoaderListed
import PerpUpG0004.Curve.Program

set_option autoImplicit false

namespace PerpUpG0004.Loader.Curve

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Curve

variable {x : Instr} {s : SvmState}

/-! ### The dispatch -/

/-- What the Curve runs for each first byte of the instruction data. -/
def dispatch (input arr : UInt64) (op : UInt8) : SolanaM Unit :=
  if op == 0 || op == 2 || op == 3 || op == 5 then runTrade input arr op
  else if op == 12 || op == 13 then runReset input arr op
  else if op == 30 then runHandover input arr
  else if op == 31 then runFinalize input
  else SolanaM.fail Err.invalidInstructionData

/-- The state in which the function of an operation family starts: the five words at `input`, and below them, where the stack
    now ends, 128 bytes for the list. -/
structure Opened (x : Instr) (s : SvmState) (input arr : UInt64) : Prop where
  block : Block x s input 168
  sp : s.stackSp = arr
  below : arr.toNat + 128 = input.toNat

/-- **The Curve's dispatch**, as `Wrapper.dispatched` for the Wrapper. -/
theorem dispatched (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ ∃ input arr s, Opened x s input arr ∧
    1 ≤ x.data.size ∧ entrypoint ACC_MEM_LO x.state = dispatch input arr (byteArrayRead x.data 0) s := by
  rcases opened_listed b errMalformed 128 dispatch (by decide) (by decide) with r | ⟨input, arr, s, B, sp, below, size, e⟩
  · exact .inl r
  · exact .inr ⟨input, arr, s, ⟨B, sp, below⟩, size, e⟩

/-! ### The walks -/

/-- **The Curve's `collect`**, as `Register.collected` for the Register. -/
theorem collected (b : x.Small) {arr count alias : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collect (x.slot 0) arr count alias s = .ok u t) (low : alias.toNat % 256 < 16) (one : 1 ≤ count.toNat)
    (few : count.toNat ≤ x.metas.length) (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr 0 used) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧ Permitted x alias count.toNat := by
  unfold collect at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [store64_ok.mp h1] at h
  refine pair_listed b (bad := errMalformed) (loop := fun cur i => collectLoop cur arr i count alias) (fun cur i => ?_) h low one
    few room H
  show collectLoop cur arr i count alias = _
  rw [collectLoop]

/-- The second list of a finalization, 264 bytes behind the first: for each account behind the first seventeen its own entry, or,
    where the instruction repeats an account, the entry of account 0. -/
def Copies (x : Instr) (s : SvmState) (arr : UInt64) (n : Nat) : Prop := ∀ i : UInt64, 17 ≤ i.toNat → i.toNat < n →
  (x.First i.toNat → s.readU64 (arr + (264 + 8 * i)) = x.slot i.toNat) ∧
    (¬ x.First i.toNat → s.readU64 (arr + (264 + 8 * i)) = x.slot 0)

theorem masked {i : UInt64} (l : i.toNat < 64) : i &&& 63 = i := UInt64.toNat_inj.mp (by
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt l])

/-- One step of the second walk: an entry `v` in the first list and one, `w`, in the second. -/
theorem push_both {arr i count v w : UInt64} {used : Nat} {s t : SvmState} (l : i.toNat < count.toNat)
    (tail : 17 ≤ i.toNat) (max : count.toNat ≤ 33) (few : count.toNat ≤ x.metas.length) (room : arr.toNat + 528 ≤ TOP)
    (H : Handed x s arr i.toNat used) (C : Copies x s arr i.toNat)
    (entry : ∃ j ≤ i.toNat, v = x.slot j ∧ x.First j ∧ x.key j = x.key i.toNat)
    (copy : (x.First i.toNat → w = x.slot i.toNat) ∧ (¬ x.First i.toNat → w = x.slot 0))
    (et : t = (s.writeU64 (arr + 8 * i) v).writeU64 (arr + (264 + 8 * i)) w) :
    Wrote arr.toNat 528 s t ∧ Handed x t arr (i.toNat + 1) used ∧ Copies x t arr (i.toNat + 1) := by
  have top : TOP = 0x300000000 := rfl
  have p := place l (by omega : arr.toNat + 8 * count.toNat ≤ TOP)
  have eight : (8 : UInt64).toNat = 8 := rfl
  have far (q : UInt64) (lq : q.toNat < 33) : (arr + (264 + 8 * q)).toNat = arr.toNat + 264 + 8 * q.toNat := by
    have a : (8 * q).toNat = 8 * q.toNat := by rw [UInt64.toNat_mul, eight]; omega
    have c : (264 : UInt64).toNat = 264 := rfl
    have d : (264 + 8 * q).toNat = 264 + 8 * q.toNat := by rw [plus (by omega), c, a]
    rw [plus (by omega), d]; omega
  have fi := far i (by omega)
  obtain ⟨H1, w1⟩ := H.push (v := v) (by omega) (by omega) p entry
  have w2 : Wrote (arr + (264 + 8 * i)).toNat 8 (s.writeU64 (arr + 8 * i) v) t := et ▸ wrote64 _ (by omega)
  have low := H1.low
  have k2 : Keeps x t := et ▸ H1.keeps.write (by omega) (by omega)
  have sp : t.stackSp = s.stackSp := w2.sp.trans w1.sp
  refine ⟨(w1.wide (by omega) (by omega)).trans (w2.wide (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _),
    ⟨k2, H1.few, by rw [sp]; exact H.low, by rw [sp]; exact H.deep, H1.high, fun q lq => ?_⟩, fun q lo lq => ?_⟩
  · obtain ⟨j, lj, e, r⟩ := H1.list q lq
    have pq := place (arr := arr) lq (by omega)
    exact ⟨j, lj, (w2.r64 (by omega) (by omega)).trans e, r⟩
  · have fq := far q (by omega)
    rcases Nat.lt_or_ge q.toNat i.toNat with lt | ge
    · have same : t.readU64 (arr + (264 + 8 * q)) = s.readU64 (arr + (264 + 8 * q)) :=
        (w2.r64 (by omega) (by omega)).trans (w1.r64 (by omega) (by omega))
      rw [same]
      exact C q lo lt
    · have e : q = i := UInt64.toNat_inj.mp (by omega)
      rw [e, show t.readU64 (arr + (264 + 8 * i)) = w by rw [et]; exact SvmState.readU64_writeU64_same _ _ _]
      exact copy

/-- The walk over the accounts of the release's sources, which may repeat any earlier account. -/
theorem collect_tail (b : x.Small) {cur arr i count : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collectTail cur arr i count s = .ok u t) (tail : 17 ≤ i.toNat) (le : i.toNat ≤ count.toNat)
    (at_ : cur = x.slot (i.toNat - 1)) (few : count.toNat ≤ x.metas.length) (max : count.toNat ≤ 33)
    (room : arr.toNat + 528 ≤ TOP) (H : Handed x s arr i.toNat used) (C : Copies x s arr i.toNat) :
    Wrote arr.toNat 528 s t ∧ Handed x t arr count.toNat used ∧ Copies x t arr count.toNat := by
  rw [collectTail] at h
  split at h
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    obtain ⟨next, _, h1, h⟩ := bind_ok.mp h
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [at_, step, Nat.sub_add_cancel (by omega)] at h1
    cases h1
    obtain ⟨m, _, h2, h⟩ := bind_ok.mp h
    cases h2
    have ix := step_index l' (Nat.le_trans few b.few)
    rw [masked (by omega)] at h
    dsimp only at h
    split at h
    · rename_i c
      obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h3] at h
      obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h4] at h
      have f : x.First i.toNat := by
        rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨-, f⟩ | ⟨n, -⟩
        · exact f
        · exact absurd (eq_of_beq c) n
      obtain ⟨w, H', C'⟩ := push_both (v := x.slot i.toNat) (w := x.slot i.toNat) l' tail max few room H C
        ⟨_, Nat.le_refl _, rfl, f, rfl⟩ ⟨fun _ => rfl, fun n => absurd f n⟩ rfl
      obtain ⟨w', r⟩ := collect_tail b h (by omega) (by omega) (by rw [ix]; rfl) few max room (ix ▸ H') (ix ▸ C')
      exact ⟨w.trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩
    · rename_i c
      obtain ⟨j, lj, mj, fj, kj⟩ : ∃ j < i.toNat, _ := by
        rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨m, -⟩ | ⟨-, q⟩
        · exact absurd (beq_iff_eq.mpr m) c
        · exact q
      obtain ⟨v, _, h3, h⟩ := bind_ok.mp h
      obtain ⟨ev, e3⟩ := load64_ok.mp h3
      rw [e3] at h
      obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h4] at h
      obtain ⟨z, _, h5, h⟩ := bind_ok.mp h
      obtain ⟨ez, e5⟩ := load64_ok.mp h5
      rw [e5] at h
      obtain ⟨_, _, h6, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h6] at h
      have mark : ((s.readU8 (x.slot i.toNat)).toUInt64 &&& 63).toNat = j := by
        have q : (s.readU8 (x.slot i.toNat)).toUInt64.toNat = j := by
          rw [mj, UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [masked (by omega), q]
      obtain ⟨j', -, ej, fj', kj'⟩ := H.list _ (mark ▸ lj)
      rw [mark] at kj'
      have entry : ∃ q ≤ i.toNat, v = x.slot q ∧ x.First q ∧ x.key q = x.key i.toNat :=
        ⟨j, Nat.le_of_lt lj, ev.trans (by rw [← first_same fj' fj kj']; exact ej), fj, kj⟩
      have p := place l' (by omega : arr.toNat + 8 * count.toNat ≤ TOP)
      obtain ⟨H1, -⟩ := H.push (by omega) (by omega) p entry
      have ez' : z = x.slot 0 := by
        obtain ⟨q, lq, e, -⟩ := H1.list 0 (Nat.succ_pos _)
        rw [show q = 0 from Nat.le_zero.mp lq] at e
        exact ez.trans e
      have repeats : ¬ x.First i.toNat := fun f => f j lj kj
      obtain ⟨w, H', C'⟩ := push_both (w := z) l' tail max few room H C entry ⟨fun f => absurd f repeats, fun _ => ez'⟩ rfl
      obtain ⟨w', r⟩ := collect_tail b h (by omega) (by omega) (by rw [ix]; rfl) few max room (ix ▸ H') (ix ▸ C')
      exact ⟨w.trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩
  · rename_i l
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    have e : i.toNat = count.toNat := by have : ¬ i.toNat < count.toNat := fun q => l (UInt64.lt_iff_toNat_lt.mpr q); omega
    exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, e ▸ H, e ▸ C⟩
termination_by (count - i).toNat
decreasing_by all_goals exact Loader.loop_step (by assumption)

/-! ### The functions of the eight operations -/

/-- What the functions of the Curve get: the `n` accounts of the instruction, listed at `arr`, no account repeated but the pair of
    `alias`, and `size` bytes of data. At most 168 bytes of the stack are in use. -/
structure Given (x : Instr) (s : SvmState) (arr : UInt64) (n size : Nat) (alias : UInt64) : Prop where
  handed : Handed x s arr n 168
  all : x.metas.length = n
  size : x.data.size = size
  permitted : Permitted x alias n

/-- What the finalization gets: 19 to 33 accounts, of which the first seventeen are different, the second list, and 18 bytes of data
    and as many more as byte 17 says. -/
structure Tailed (x : Instr) (s : SvmState) (arr : UInt64) (n : Nat) : Prop where
  handed : Handed x s arr n 944
  all : x.metas.length = n
  least : 19 ≤ n
  most : n ≤ 33
  size : x.data.size = 18 + (byteArrayRead x.data 17).toNat
  different : Different x 17
  copies : Copies x s arr n

/-- **The eight operations.** `Served x r`: `r` is the run of the function that belongs to the first byte of the instruction data,
    with the list of accounts, the place of the data and the place of the program's id as arguments. Account 12 of `openCurve` may
    be account 7. -/
inductive Served (x : Instr) : SvmStep Unit → Prop
  | openCurve {s arr} : byteArrayRead x.data 0 = 0 → Given x s arr 14 105 aliasNoLastMarket →
      Served x (openCurve arr x.dataAt x.programAt s)
  | buy {s arr} : byteArrayRead x.data 0 = 2 → Given x s arr 10 35 noAlias → Served x (buy arr x.dataAt x.programAt s)
  | sell {s arr} : byteArrayRead x.data 0 = 3 → Given x s arr 9 18 noAlias → Served x (sell arr x.dataAt x.programAt s)
  | reopen {s arr} : byteArrayRead x.data 0 = 5 → Given x s arr 1 1 noAlias → Served x (reopen arr x.programAt s)
  | sweep {s arr} : byteArrayRead x.data 0 = 12 → Given x s arr 7 1 noAlias → Served x (sweep arr x.programAt s)
  | recoveryReset {s arr} : byteArrayRead x.data 0 = 13 → Given x s arr 6 1 noAlias → Served x (recoveryReset arr x.programAt s)
  | handover {s arr} : byteArrayRead x.data 0 = 30 → Given x s arr 15 10 noAlias →
      Served x (handover arr x.dataAt x.programAt s)
  | finalize {s arr} {count : UInt64} : byteArrayRead x.data 0 = 31 → Tailed x s arr count.toNat →
      Served x (finalize arr x.dataAt x.programAt count s)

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

/-- The part that seven of them share: the counts and the walk, and then the rest of the run. -/
theorem listed (b : x.Small) {input arr count len alias : UInt64} (o : Opened x s input arr)
    (low : alias.toNat % 256 < 16) (one : 1 ≤ count.toNat) (small : count.toNat ≤ 16) (rest : SolanaM Unit) :
    let run := (withAccounts input arr count len alias >>= fun _ => rest) s
    Refused run ∨ ∃ t, Given x t arr count.toNat len.toNat alias ∧ Block x t input 168 ∧ run = rest t := by
  dsimp only
  rcases refused_or (withAccounts input arr count len alias) (fun _ => rest) s with r | ⟨_, t, h, e⟩
  · exact .inl r
  refine .inr ⟨t, ?_⟩
  unfold withAccounts at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, all, size⟩ := shaped b o.block h1
  rw [e1] at h
  obtain ⟨a, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2, e2, o.block.first] at h
  have high := o.block.high
  have below := o.below
  obtain ⟨w, H, p⟩ := collected b h low one (Nat.le_of_eq all.symm) (by omega) (o.block.none o.sp)
  exact ⟨⟨H, all, size, p⟩, o.block.walked w H.keeps (by omega), e⟩

theorem trading (b : x.Small) {input arr : UInt64} {op : UInt8} (o : Opened x s input arr) (e0 : op = byteArrayRead x.data 0)
    (one : op = 0 ∨ op = 2 ∨ op = 3 ∨ op = 5) :
    Refused (runTrade input arr op s) ∨ Served x (runTrade input arr op s) := by
  unfold runTrade
  rw [load_then, load_then, o.block.data, o.block.program]
  split
  · rename_i c
    rcases listed b (count := 14) (len := 105) (alias := aliasNoLastMarket) o (by decide) (by decide) (by decide)
      (openCurve arr x.dataAt x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.openCurve (e0.symm.trans (eq_of_beq c)) G)
  split
  · rename_i c
    rcases listed b (count := 10) (len := 35) (alias := noAlias) o (by decide) (by decide) (by decide)
      (buy arr x.dataAt x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.buy (e0.symm.trans (eq_of_beq c)) G)
  split
  · rename_i c
    rcases listed b (count := 9) (len := 18) (alias := noAlias) o (by decide) (by decide) (by decide)
      (sell arr x.dataAt x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.sell (e0.symm.trans (eq_of_beq c)) G)
  · rename_i c0 c1 c3
    have op_ : op = 5 := by
      rcases one with q | q | q | q
      · exact absurd (beq_iff_eq.mpr q) c0
      · exact absurd (beq_iff_eq.mpr q) c1
      · exact absurd (beq_iff_eq.mpr q) c3
      · exact q
    rcases listed b (count := 1) (len := 1) (alias := noAlias) o (by decide) (by decide) (by decide)
      (reopen arr x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.reopen (e0.symm.trans op_) G)

theorem resetting (b : x.Small) {input arr : UInt64} {op : UInt8} (o : Opened x s input arr) (e0 : op = byteArrayRead x.data 0)
    (one : op = 12 ∨ op = 13) : Refused (runReset input arr op s) ∨ Served x (runReset input arr op s) := by
  unfold runReset
  rw [load_then, o.block.program]
  split
  · rename_i c
    rcases listed b (count := 7) (len := 1) (alias := noAlias) o (by decide) (by decide) (by decide)
      (sweep arr x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.sweep (e0.symm.trans (eq_of_beq c)) G)
  · rename_i c
    rcases listed b (count := 6) (len := 1) (alias := noAlias) o (by decide) (by decide) (by decide)
      (recoveryReset arr x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.recoveryReset (e0.symm.trans (one.resolve_left fun q => c (beq_iff_eq.mpr q))) G)

theorem handing (b : x.Small) {input arr : UInt64} (o : Opened x s input arr) (op : byteArrayRead x.data 0 = 30) :
    Refused (runHandover input arr s) ∨ Served x (runHandover input arr s) := by
  unfold runHandover
  rcases listed b (count := 15) (len := 10) (alias := noAlias) o (by decide) (by decide) (by decide)
    (loadU64 input 16 >>= fun data => loadU64 input 32 >>= fun program => handover arr data program) with r | ⟨t, G, B, e⟩
  · exact .inl r
  · rw [e, load_then, load_then, B.data, B.program]; exact .inr (.handover op G)

theorem finalizing (b : x.Small) {input arr : UInt64} (o : Opened x s input arr) (op : byteArrayRead x.data 0 = 31) :
    Refused (runFinalize input s) ∨ Served x (runFinalize input s) := by
  have top : TOP = 0x300000000 := rfl
  have fin := b.ends
  have few := b.few
  unfold runFinalize
  rw [load_then, load_then, load_then, o.block.data, o.block.size, o.block.count]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.data.size >= 18) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c1, x1⟩ := require_ok.mp h
  have long : 18 ≤ x.data.size := by
    have q := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c1)
    rw [data_size b] at q; exact q
  rw [e, x1]
  rcases refused_or (loadU8 x.dataAt 17) _ s with r | ⟨parts, _, h, e⟩
  · exact .inl r
  obtain ⟨e2, x2⟩ := load8_ok.mp h
  have parts_ : parts = byteArrayRead x.data 17 := by
    rw [e2, ← o.block.keeps.data_byte b (o := 17) long]
    rfl
  rw [e, x2, parts_]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.data.size == 18 + (byteArrayRead x.data 17).toUInt64) errMalformed) _ s
    with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c3, x3⟩ := require_ok.mp h
  have size : x.data.size = 18 + (byteArrayRead x.data 17).toNat := by
    have q := word_is (by omega) c3
    have small := (byteArrayRead x.data 17).toNat_lt
    have n : (18 : UInt64).toNat = 18 := rfl
    rw [q, plus (by rw [n, UInt8.toNat_toUInt64]; omega), n, UInt8.toNat_toUInt64]
  rw [e, x3]
  generalize kc : UInt64.ofNat x.metas.length = count
  have all : x.metas.length = count.toNat := by rw [← kc, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rcases refused_or (SolanaM.require (count >= 17 && count <= finalizeAccountsMax) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c4, x4⟩ := require_ok.mp h
  rw [Bool.and_eq_true] at c4
  have most : count.toNat ≤ 33 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c4.2)
  rw [e, x4]
  rcases refused_or (SolanaM.require (count >= 19) errTail) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c5, x5⟩ := require_ok.mp h
  have least : 19 ≤ count.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c5)
  rw [e, x5]
  rcases refused_or (stackAlloc finalizeList) _ s with r | ⟨list, s1, h1, e⟩
  · exact .inl r
  obtain ⟨B1, sp, below⟩ := o.block.list h1 (by decide) (by rw [top]; decide)
  have n776 : finalizeList.toNat = 776 := rfl
  rw [n776] at below
  have high := B1.high
  rw [e, load_then, B1.first]
  rcases refused_or (collect (x.slot 0) list 17 noAlias) _ s1 with r | ⟨_, s2, h, e⟩
  · exact .inl r
  have n17 : (17 : UInt64).toNat = 17 := rfl
  obtain ⟨w, H, p⟩ := collected b h (by decide) (by decide) (by omega) (by omega) (B1.none sp)
  have different : Different x 17 := p.different
  have B2 := B1.walked w H.keeps (by omega)
  rw [e]
  unfold acc
  rw [load_then, show s2.readU64 (list + 8 * 16) = x.slot 16 from H.own different 16 (by decide)]
  rcases refused_or (collectTail (x.slot 16) list 17 count) _ s2 with r | ⟨_, s3, h, e⟩
  · exact .inl r
  obtain ⟨w', H', C'⟩ := collect_tail b h (Nat.le_refl _) (by omega) rfl (by omega) most (by omega) H
    fun q lo l => absurd l (Nat.not_lt.mpr lo)
  have B3 := B2.walked (n := 66) w' H'.keeps (by omega)
  rw [e, load_then, B3.program]
  exact .inr (.finalize op ⟨H', all, least, most, size, different, C'⟩)

/-- **The Curve from the loader's state.** Take the state that the runtime model's loader makes of any instruction whose input is
    `Small`. The run of the entry point is refused, or it is the run of one of the eight functions (`Served`): the instruction has
    exactly the accounts and the data length of that operation, for a finalization the numbers that it permits; no account is
    repeated but the pair that `openCurve` permits and the sources behind the first seventeen accounts of a finalization; and the
    function finds each account as the chain stores it (`Handed.shows`). -/
theorem from_loader (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ Served x (entrypoint ACC_MEM_LO x.state) := by
  rcases dispatched b with r | ⟨input, arr, s, o, -, e⟩
  · exact .inl r
  rw [e]
  generalize op_ : byteArrayRead x.data 0 = op
  unfold dispatch
  split
  · rename_i c
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq] at c
    exact trading b o op_.symm (by rcases c with ((q | q) | q) | q <;> simp [q])
  split
  · rename_i c
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at c
    exact resetting b o op_.symm c
  split
  · rename_i c; exact handing b o (op_.trans (eq_of_beq c))
  split
  · rename_i c; exact finalizing b o (op_.trans (eq_of_beq c))
  · exact .inl fun _ _ h => by cases h

end PerpUpG0004.Loader.Curve
