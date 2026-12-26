/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Register from the loader's state, whole: for each of its fourteen operations, a run of the entry point is refused or it is
  the run of the operation's function, with the instruction's accounts, data and program id in the places that the function
  reads them from.
-/
import PerpUpG0004.LoaderListed
import PerpUpG0004.Register.Program

set_option autoImplicit false

namespace PerpUpG0004.Loader.Register

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Register

variable {x : Instr} {s : SvmState}

/-! ### The dispatch -/

/-- What the Register runs for each first byte of the instruction data. -/
def dispatch (input arr : UInt64) (op : UInt8) : SolanaM Unit :=
  if op == 0 then runInitialize input arr
  else if op == 5 then runProposeRelease input arr
  else if op >= 8 && op <= 11 then runMarket input arr op
  else if op <= 12 then runGovernance input arr op
  else if op == 13 then runEmptied input arr
  else SolanaM.fail Err.invalidInstructionData

/-- The state in which the function of an operation family starts: the five words at `input`, and below them, where the stack
    now ends, 184 bytes for the list. -/
structure Opened (x : Instr) (s : SvmState) (input arr : UInt64) : Prop where
  block : Block x s input 224
  sp : s.stackSp = arr
  below : arr.toNat + 184 = input.toNat

/-- **The Register's dispatch**, as `Wrapper.dispatched` for the Wrapper. -/
theorem dispatched (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ ∃ input arr s, Opened x s input arr ∧
    1 ≤ x.data.size ∧ entrypoint ACC_MEM_LO x.state = dispatch input arr (byteArrayRead x.data 0) s := by
  rcases opened_listed b errMalformed 184 dispatch (by decide) (by decide) with r | ⟨input, arr, s, B, sp, below, size, e⟩
  · exact .inl r
  · exact .inr ⟨input, arr, s, ⟨B, sp, below⟩, size, e⟩

/-! ### The walk over the accounts -/

/-- **The Register's `collect`.** An accepted walk over `count` accounts leaves the list of them at `arr`, writes nothing else,
    and has found no account repeated but the one pair that `alias` names, if it names one. -/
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

/-! ### The functions of the fourteen operations -/

/-- What every function of the Register gets: the `n` accounts of the instruction, listed at `arr`, no account repeated but the
    pair of `alias`, and `size` bytes of data. At most 224 bytes of the stack are in use. -/
structure Given (x : Instr) (s : SvmState) (arr : UInt64) (n size : Nat) (alias : UInt64) : Prop where
  handed : Handed x s arr n 224
  all : x.metas.length = n
  size : x.data.size = size
  permitted : Permitted x alias n

/-- **The fourteen operations.** `Served x r`: `r` is the run of the function that belongs to the first byte of the instruction
    data, with the list of accounts, the place of the data and the place of the program's id as arguments. Two of them permit one
    repeated account: account 1 of `ProposeRelease` may be account 0, and account 5 of `ReserveCurve` may be account 4. -/
inductive Served (x : Instr) : SvmStep Unit → Prop
  | initializeConfig {s arr} : byteArrayRead x.data 0 = 0 → Given x s arr 3 65 noAlias →
      Served x (initializeConfig arr x.dataAt x.programAt s)
  | setParams {s arr} : byteArrayRead x.data 0 = 1 → Given x s arr 2 25 noAlias → Served x (setParams arr x.dataAt x.programAt s)
  | proposeOperator {s arr} : byteArrayRead x.data 0 = 2 → Given x s arr 2 41 noAlias →
      Served x (proposeOperator arr x.dataAt x.programAt s)
  | acceptOperator {s arr} : byteArrayRead x.data 0 = 3 → Given x s arr 3 1 noAlias → Served x (acceptOperator arr x.programAt s)
  | cancelOperator {s arr} : byteArrayRead x.data 0 = 4 → Given x s arr 2 1 noAlias → Served x (cancelOperator arr x.programAt s)
  /-- The byte at `Prop5.count` is the number of components, at most four, and there are two accounts for each. -/
  | proposeRelease {s arr} {c : UInt64} : byteArrayRead x.data 0 = 5 → c = (byteArrayRead x.data Prop5.count.toNat).toUInt64 →
      c.toNat ≤ 4 → Given x s arr (15 + 2 * c.toNat) Prop5.length.toNat aliasOperatorPays →
      Served x (proposeRelease arr x.dataAt x.programAt c s)
  | activateRelease {s arr} : byteArrayRead x.data 0 = 6 → Given x s arr 3 1 noAlias → Served x (activateRelease arr x.programAt s)
  | cancelRelease {s arr} : byteArrayRead x.data 0 = 7 → Given x s arr 3 1 noAlias → Served x (cancelRelease arr x.programAt s)
  | reserveCurve {s arr} : byteArrayRead x.data 0 = 8 → Given x s arr 6 44 aliasNoLastMarket →
      Served x (reserveCurve arr x.dataAt x.programAt s)
  | commitGraduation {s arr} : byteArrayRead x.data 0 = 9 → Given x s arr 7 220 noAlias →
      Served x (commitGraduation arr x.dataAt x.programAt s)
  | markResolved {s arr} : byteArrayRead x.data 0 = 10 → Given x s arr 6 1 noAlias → Served x (markResolved arr x.programAt s)
  | recommendMarket {s arr} : byteArrayRead x.data 0 = 11 → Given x s arr 13 1 noAlias →
      Served x (recommendMarket arr x.programAt s)
  | clearRecommendation {s arr} : byteArrayRead x.data 0 = 12 → Given x s arr 3 1 noAlias →
      Served x (clearRecommendation arr x.programAt s)
  | markEmptied {s arr} : byteArrayRead x.data 0 = 13 → Given x s arr 7 1 noAlias → Served x (markEmptied arr x.programAt s)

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

/-- An accepted walk from the state in which a family starts. -/
theorem walked (b : x.Small) {input arr count alias : UInt64} {size : Nat} {u : Unit} {t : SvmState} (o : Opened x s input arr)
    (h : collect (x.slot 0) arr count alias s = .ok u t) (all : x.metas.length = count.toNat) (data : x.data.size = size)
    (low : alias.toNat % 256 < 16) (one : 1 ≤ count.toNat) (small : count.toNat ≤ 23) :
    Given x t arr count.toNat size alias ∧ Block x t input 224 := by
  have high := o.block.high
  have below := o.below
  obtain ⟨w, H, p⟩ := collected b h low one (Nat.le_of_eq all.symm) (by omega) (o.block.none o.sp)
  exact ⟨⟨H, all, data, p⟩, o.block.walked w H.keeps (by omega)⟩

/-- The part that most of them share: the counts, then the walk, which begins with a load of the first account. -/
theorem taken (b : x.Small) {input arr count len alias : UInt64} {u : Unit} {t : SvmState} (o : Opened x s input arr)
    (h : (shape input count len >>= fun _ => loadU64 input 8 >>= fun a => collect a arr count alias) s = .ok u t)
    (low : alias.toNat % 256 < 16) (one : 1 ≤ count.toNat) (small : count.toNat ≤ 23) :
    Given x t arr count.toNat len.toNat alias ∧ Block x t input 224 := by
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨e1, all, size⟩ := shaped b o.block h1
  rw [e1] at h
  obtain ⟨a, _, h2, h⟩ := bind_ok.mp h
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2, e2, o.block.first] at h
  exact walked b o h all size low one small

/-- The same with the rest of the run. -/
theorem listed (b : x.Small) {input arr count len alias : UInt64} (o : Opened x s input arr)
    (low : alias.toNat % 256 < 16) (one : 1 ≤ count.toNat) (small : count.toNat ≤ 23) (rest : SolanaM Unit) :
    let run := (shape input count len >>= fun _ => collect (x.slot 0) arr count alias >>= fun _ => rest) s
    Refused run ∨ ∃ t, Given x t arr count.toNat len.toNat alias ∧ Block x t input 224 ∧ run = rest t := by
  dsimp only
  rcases refused_or (shape input count len) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b o.block h
  rw [e, e1]
  rcases refused_or (collect (x.slot 0) arr count alias) _ s with r | ⟨_, t, h, e⟩
  · exact .inl r
  rw [e]
  obtain ⟨G, B⟩ := walked b o h all size low one small
  exact .inr ⟨t, G, B, rfl⟩

theorem starting (b : x.Small) {input arr : UInt64} (o : Opened x s input arr) (op : byteArrayRead x.data 0 = 0) :
    Refused (runInitialize input arr s) ∨ Served x (runInitialize input arr s) := by
  unfold runInitialize
  rcases refused_or (shape input 3 65) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b o.block h
  rw [e, e1, load_then, o.block.first]
  rcases refused_or (collect (x.slot 0) arr 3 noAlias) _ s with r | ⟨_, t, h, e⟩
  · exact .inl r
  obtain ⟨G, B⟩ := walked b o h all size (by decide) (by decide) (by decide)
  rw [e, load_then, load_then, B.data, B.program]
  exact .inr (.initializeConfig op G)

theorem emptied (b : x.Small) {input arr : UInt64} (o : Opened x s input arr) (op : byteArrayRead x.data 0 = 13) :
    Refused (runEmptied input arr s) ∨ Served x (runEmptied input arr s) := by
  unfold runEmptied
  rcases refused_or (shape input 7 1) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨e1, all, size⟩ := shaped b o.block h
  rw [e, e1, load_then, o.block.first]
  rcases refused_or (collect (x.slot 0) arr 7 noAlias) _ s with r | ⟨_, t, h, e⟩
  · exact .inl r
  obtain ⟨G, B⟩ := walked b o h all size (by decide) (by decide) (by decide)
  rw [e, load_then, B.program]
  exact .inr (.markEmptied op G)

theorem market (b : x.Small) {input arr : UInt64} {op : UInt8} (o : Opened x s input arr) (e0 : op = byteArrayRead x.data 0)
    (lo : 8 ≤ op.toNat) (hi : op.toNat ≤ 11) :
    Refused (runMarket input arr op s) ∨ Served x (runMarket input arr op s) := by
  unfold runMarket
  rw [load_then, load_then, load_then, o.block.first, o.block.data, o.block.program]
  split
  · rename_i c
    rcases listed b (count := 6) (len := 44) (alias := aliasNoLastMarket) o (by decide) (by decide) (by decide)
      (reserveCurve arr x.dataAt x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.reserveCurve (e0.symm.trans (eq_of_beq c)) G)
  split
  · rename_i c
    rcases listed b (count := 7) (len := 220) (alias := noAlias) o (by decide) (by decide) (by decide)
      (commitGraduation arr x.dataAt x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.commitGraduation (e0.symm.trans (eq_of_beq c)) G)
  split
  · rename_i c
    rcases listed b (count := 6) (len := 1) (alias := noAlias) o (by decide) (by decide) (by decide)
      (markResolved arr x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.markResolved (e0.symm.trans (eq_of_beq c)) G)
  · rename_i c8 c9 c10
    have op_ : op = 11 := UInt8.toNat_inj.mp (by
      have n (k : UInt8) (h : ¬ (op == k) = true) : op.toNat ≠ k.toNat := fun q => h (beq_iff_eq.mpr (UInt8.toNat_inj.mp q))
      have a := n _ c8; have b := n _ c9; have c := n _ c10
      have a' : (8 : UInt8).toNat = 8 := rfl
      have b' : (9 : UInt8).toNat = 9 := rfl
      have c' : (10 : UInt8).toNat = 10 := rfl
      have d' : (11 : UInt8).toNat = 11 := rfl
      omega)
    rcases listed b (count := 13) (len := 1) (alias := noAlias) o (by decide) (by decide) (by decide)
      (recommendMarket arr x.programAt) with r | ⟨t, G, -, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.recommendMarket (e0.symm.trans op_) G)

theorem two (b : x.Small) {input arr len : UInt64} (o : Opened x s input arr) (rest : SolanaM Unit) :
    Refused ((runTwoAccounts input arr len >>= fun _ => rest) s) ∨ ∃ t, Given x t arr 2 len.toNat noAlias ∧
      (runTwoAccounts input arr len >>= fun _ => rest) s = rest t := by
  rcases refused_or (runTwoAccounts input arr len) (fun _ => rest) s with r | ⟨_, t, h, e⟩
  · exact .inl r
  · exact .inr ⟨t, (taken b o h (by decide) (by decide) (by decide)).1, e⟩

theorem three (b : x.Small) {input arr : UInt64} (o : Opened x s input arr) (rest : SolanaM Unit) :
    Refused ((runThreeAccounts input arr >>= fun _ => rest) s) ∨ ∃ t, Given x t arr 3 1 noAlias ∧
      (runThreeAccounts input arr >>= fun _ => rest) s = rest t := by
  rcases refused_or (runThreeAccounts input arr) (fun _ => rest) s with r | ⟨_, t, h, e⟩
  · exact .inl r
  · exact .inr ⟨t, (taken b o h (by decide) (by decide) (by decide)).1, e⟩

theorem governance (b : x.Small) {input arr : UInt64} {op : UInt8} (o : Opened x s input arr) (e0 : op = byteArrayRead x.data 0)
    (last : op ≠ 1 → op ≠ 2 → op ≠ 3 → op ≠ 4 → op ≠ 6 → op ≠ 7 → op = 12) :
    Refused (runGovernance input arr op s) ∨ Served x (runGovernance input arr op s) := by
  unfold runGovernance
  rw [load_then, load_then, o.block.data, o.block.program]
  have is (k : UInt8) (c : (op == k) = true) : byteArrayRead x.data 0 = k := e0.symm.trans (eq_of_beq c)
  have no (k : UInt8) (c : ¬ (op == k) = true) : op ≠ k := fun q => c (beq_iff_eq.mpr q)
  split
  · rename_i c
    rcases two b (len := 25) o (setParams arr x.dataAt x.programAt) with r | ⟨t, G, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.setParams (is _ c) G)
  split
  · rename_i c
    rcases two b (len := 41) o (proposeOperator arr x.dataAt x.programAt) with r | ⟨t, G, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.proposeOperator (is _ c) G)
  split
  · rename_i c
    rcases three b o (acceptOperator arr x.programAt) with r | ⟨t, G, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.acceptOperator (is _ c) G)
  split
  · rename_i c
    rcases two b (len := 1) o (cancelOperator arr x.programAt) with r | ⟨t, G, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.cancelOperator (is _ c) G)
  split
  · rename_i c
    rcases three b o (activateRelease arr x.programAt) with r | ⟨t, G, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.activateRelease (is _ c) G)
  split
  · rename_i c
    rcases three b o (cancelRelease arr x.programAt) with r | ⟨t, G, e⟩
    · exact .inl r
    · rw [e]; exact .inr (.cancelRelease (is _ c) G)
  · rename_i c1 c2 c3 c4 c6 c7
    rcases three b o (clearRecommendation arr x.programAt) with r | ⟨t, G, e⟩
    · exact .inl r
    · rw [e]
      exact .inr (.clearRecommendation (e0.symm.trans (last (no _ c1) (no _ c2) (no _ c3) (no _ c4) (no _ c6) (no _ c7))) G)

/-- One path of `ProposeRelease`: `accounts` accounts for `c` components. -/
theorem propose_with (b : x.Small) {input arr accounts c : UInt64} (o : Opened x s input arr) (op : byteArrayRead x.data 0 = 5)
    (size : x.data.size = Prop5.length.toNat) (all : x.metas.length = accounts.toNat) (fit : accounts.toNat = 15 + 2 * c.toNat)
    (few : c.toNat ≤ 4) (known : c = (byteArrayRead x.data Prop5.count.toNat).toUInt64) :
    Refused (proposeWith input arr accounts c s) ∨ Served x (proposeWith input arr accounts c s) := by
  unfold proposeWith
  rw [load_then, o.block.first]
  rcases refused_or (collect (x.slot 0) arr accounts aliasOperatorPays) _ s with r | ⟨_, t, h, e⟩
  · exact .inl r
  obtain ⟨G, B⟩ := walked b o h all size (by decide) (by omega) (by omega)
  rw [e, load_then, load_then, B.data, B.program]
  exact .inr (.proposeRelease op known few (fit ▸ G))

theorem propose (b : x.Small) {input arr : UInt64} (o : Opened x s input arr) (op : byteArrayRead x.data 0 = 5) :
    Refused (runProposeRelease input arr s) ∨ Served x (runProposeRelease input arr s) := by
  unfold runProposeRelease
  rw [load_then, o.block.size]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.data.size == Prop5.length) errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c, x2⟩ := require_ok.mp h
  have size : x.data.size = Prop5.length.toNat := word_is (by have := b.ends; omega) c
  rw [e, x2, load_then, o.block.data]
  rcases refused_or (loadU8 x.dataAt Prop5.count) _ s with r | ⟨parts, _, h, e⟩
  · exact .inl r
  obtain ⟨e3, x3⟩ := load8_ok.mp h
  have parts_ : parts = byteArrayRead x.data Prop5.count.toNat := by
    rw [e3, ← o.block.keeps.data_byte b (o := Prop5.count.toNat) (by rw [size]; decide)]
    rfl
  rw [e, x3, load_then, o.block.count]
  generalize kc : parts.toUInt64 = c'
  have known : c' = (byteArrayRead x.data Prop5.count.toNat).toUInt64 := by rw [← kc, parts_]
  rcases refused_or (SolanaM.require (UInt64.ofNat x.metas.length == 15 + 2 * c') errMalformed) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c4, x4⟩ := require_ok.mp h
  have all := word_is (by have := b.few; omega) c4
  rw [e, x4]
  rcases refused_or (SolanaM.require (c' <= MAX_COMPONENTS) errComponentCount) _ s with r | ⟨_, _, h, e⟩
  · exact .inl r
  obtain ⟨c5, x5⟩ := require_ok.mp h
  rw [e, x5]
  have few : c'.toNat ≤ 4 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c5)
  have go (k accounts : UInt64) (e : c' = k) (m : 15 + 2 * k = accounts) (fit : accounts.toNat = 15 + 2 * k.toNat) :
      Refused (proposeWith input arr accounts k s) ∨ Served x (proposeWith input arr accounts k s) :=
    propose_with b o op size (by rw [all, e, m]) fit (by rw [← e]; exact few) (by rw [← e]; exact known)
  split
  · rename_i q; exact go 0 15 (eq_of_beq q) rfl rfl
  split
  · rename_i q; exact go 1 17 (eq_of_beq q) rfl rfl
  split
  · rename_i q; exact go 2 19 (eq_of_beq q) rfl rfl
  split
  · rename_i q; exact go 3 21 (eq_of_beq q) rfl rfl
  · rename_i q0 q1 q2 q3
    refine go 4 23 (UInt64.toNat_inj.mp ?_) rfl rfl
    have n (k : UInt64) (h : ¬ (c' == k) = true) : c'.toNat ≠ k.toNat := fun q => h (beq_iff_eq.mpr (UInt64.toNat_inj.mp q))
    have a0 := n _ q0; have a1 := n _ q1; have a2 := n _ q2; have a3 := n _ q3
    simp at a0 a1 a2 a3 ⊢
    omega

/-- **The Register from the loader's state.** Take the state that the runtime model's loader makes of any instruction whose
    input is `Small`. The run of the entry point is refused, or it is the run of one of the fourteen functions (`Served`): the
    instruction has exactly the accounts and the data length of that operation, no account is repeated but the one pair that two
    of them permit, and the function finds each account as the chain stores it (`Handed.shows`). -/
theorem from_loader (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ Served x (entrypoint ACC_MEM_LO x.state) := by
  rcases dispatched b with r | ⟨input, arr, s, o, -, e⟩
  · exact .inl r
  rw [e]
  generalize op_ : byteArrayRead x.data 0 = op
  have no (k : UInt8) (c : ¬ (op == k) = true) : op.toNat ≠ k.toNat := fun q => c (beq_iff_eq.mpr (UInt8.toNat_inj.mp q))
  unfold dispatch
  split
  · rename_i c; exact starting b o (op_.trans (eq_of_beq c))
  split
  · rename_i c; exact propose b o (op_.trans (eq_of_beq c))
  split
  · rename_i c
    rw [Bool.and_eq_true] at c
    exact market b o op_.symm (UInt8.le_iff_toNat_le.mp (of_decide_eq_true c.1)) (UInt8.le_iff_toNat_le.mp (of_decide_eq_true c.2))
  split
  · rename_i c0 c5 c8 c
    refine governance b o op_.symm fun n1 n2 n3 n4 n6 n7 => UInt8.toNat_inj.mp ?_
    have a0 := no _ c0; have a5 := no _ c5
    have le := UInt8.le_iff_toNat_le.mp c
    have out : ¬ (8 ≤ op.toNat ∧ op.toNat ≤ 11) := fun q => c8 (by
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (UInt8.le_iff_toNat_le.mpr q.1), decide_eq_true (UInt8.le_iff_toNat_le.mpr q.2)⟩)
    have f {k : UInt8} (h : op ≠ k) : op.toNat ≠ k.toNat := fun q => h (UInt8.toNat_inj.mp q)
    have a1 := f n1; have a2 := f n2; have a3 := f n3; have a4 := f n4; have a6 := f n6; have a7 := f n7
    simp at a0 a1 a2 a3 a4 a5 a6 a7 le ⊢
    omega
  split
  · rename_i c; exact emptied b o (op_.trans (eq_of_beq c))
  · exact .inl fun _ _ h => by cases h

end PerpUpG0004.Loader.Register
