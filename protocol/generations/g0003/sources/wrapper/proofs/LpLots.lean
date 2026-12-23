/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Whom CollectLocked pays, and how much. Every theorem is about the function that the program
  calls, for every state of the memory and for every behaviour of the called programs.
-/
import PerpUpG0003.Wrapper.LpExecute
import PerpUpG0003.LpHandlers

namespace PerpUpG0003.LpLots

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.LpHandlers PerpUpG0003.Wrapper

/-! ### Lots and settled epochs -/

/-- `lot` is a lot of this program that records shares of `holder` in `pool`. -/
def IsLot (s : SvmState) (lot pool holder program : UInt64) : Prop :=
  readPubkey s (lot + 40) = readPubkey s program ∧ s.readU64 (lot + 80) = lotSize ∧ s.readU64 (lot + 88) = lotMagic ∧ s.readU64 (lot + 88 + Lot.lock) ≠ 0 ∧
    readPubkey s (pool + 8) = readPubkey s (lot + 88 + Lot.pool) ∧ readPubkey s (holder + 8) = readPubkey s (lot + 88 + Lot.holder)

/-- `e` is the record of an epoch that this program settled. -/
def IsEnd (s : SvmState) (e program epoch : UInt64) : Prop :=
  readPubkey s (e + 40) = readPubkey s program ∧ s.readU64 (e + 80) = epochEndSize ∧ s.readU64 (e + 88) = epochEndMagic ∧ s.readU64 (e + 88 + End.epoch) = epoch

instance (a b c : UInt64) (n : UInt32) : Silent (lotSeeds a b c n) := by silent [lotSeeds]
instance (a b e : UInt64) : Silent (epochEndSeeds a b e) := by silent [epochEndSeeds]
instance (s n g t e : UInt64) : Silent (canonicalBump s n g t e) := by silent [canonicalBump]
instance (a b c d : UInt64) : Silent (recordedLot a b c d) := by silent [recordedLot]
instance (a b c d : UInt64) : Silent (settledEpoch a b c d) := by silent [settledEpoch]
instance (a b : UInt64) : Silent (Wrapper.lotDue a b) := by silent [Wrapper.lotDue]

theorem lot_ok {lot pool holder program d : UInt64} {s t : SvmState} (h : recordedLot lot pool holder program s = .ok d t) (room : 232 ≤ s.stackSp.toNat) :
    d = lot + 88 ∧ Uses 232 s t ∧ IsLot s lot pool holder program := by
  steps [recordedLot, lotSeeds, key_ok] at h
  obtain ⟨a, b, c, d1, e, f, m, _, al, _, _, ⟨_, _, h1, _, _, h2, h3⟩, _, _, h4, rfl, rfl⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  exact ⟨rfl, us.wrote ((((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))).also
    ((stored_wrote h4 (by decide) (by omega)).wide (Nat.le_refl _) (by omega))) (by omega),
    of_decide_eq_true a, eq_of_beq b, eq_of_beq c, bne_iff_ne.mp d1, e, f⟩

theorem end_ok {e pool program epoch d : UInt64} {s t : SvmState} (h : settledEpoch e pool program epoch s = .ok d t) (room : 232 ≤ s.stackSp.toNat) :
    d = e + 88 ∧ Uses 232 s t ∧ IsEnd t e program epoch := by
  steps [settledEpoch, epochEndSeeds, canonicalBump] at h
  obtain ⟨m, _, al, _, _, ⟨_, _, h1, h2⟩, _, _, ⟨_, _, h3, -, -, -, rfl⟩, a, b, c, rfl, rfl⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  simp only [Bool.and_eq_true] at c
  exact ⟨rfl, us.wrote (((in64 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (find_wrote h3 (by decide) w))) (by omega),
    of_decide_eq_true a, eq_of_beq b, eq_of_beq c.1, eq_of_beq c.2⟩

theorem IsLot.same {k : Nat} {s t : SvmState} {l p h g : UInt64} (i : IsLot t l p h g) (u : Uses k s t) (n : Near s l ∧ Near s (l + 88)) (m : Near s p) (o : Near s h)
    (q : Near s g) : IsLot s l p h g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := i
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at z y
  exact ⟨(u.name n.1 (by decide)).symm.trans (h1.trans y), (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3, by rw [← u.word n.2 (by decide)]; exact h4,
    (u.name m (by decide)).symm.trans (h5.trans (u.name n.2 (by decide))), (u.name o (by decide)).symm.trans (h6.trans (u.name n.2 (by decide)))⟩

theorem IsEnd.same {k : Nat} {s t : SvmState} {e g x : UInt64} (i : IsEnd t e g x) (u : Uses k s t) (n : Near s e ∧ Near s (e + 88)) (q : Near s g) : IsEnd s e g x := by
  obtain ⟨h1, h2, h3, h4⟩ := i
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at z y
  exact ⟨(u.name n.1 (by decide)).symm.trans (h1.trans y), (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3, (u.word n.2 (by decide)).symm.trans h4⟩

theorem due_ok {d e v : UInt64} {s t : SvmState} (h : Wrapper.lotDue d e s = .ok v t) :
    v = lotPayment (s.readU64 (d + Lot.start)) (s.readU64 (d + Lot.lock)) (s.readU64 (e + End.shares)) (s.readU64 (e + End.payment)) ∧ t = s := by
  steps [Wrapper.lotDue] at h; exact h.2

/-! ### The address of the record of an epoch -/

/-- The four bytes of a 32-bit word, lowest first. -/
def bytes32 (v : UInt32) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

theorem bytes_length (s : SvmState) : ∀ (n : Nat) (p : UInt64), (s.readBytes p n).length = n
  | 0, _ => rfl
  | n + 1, p => congrArg (· + 1) (bytes_length s n (p + 1))

/-- Equal bytes at the two places, one by one, are equal lists. -/
theorem bytes_congr {s t : SvmState} : ∀ (n : Nat) (p q : UInt64),
    (∀ i : Nat, i < n → s.mem (p + UInt64.ofNat i) = t.mem (q + UInt64.ofNat i)) → s.readBytes p n = t.readBytes q n
  | 0, _, _, _ => rfl
  | n + 1, p, q, h => by
    have head : s.mem p = t.mem q := by simpa using h 0 (by omega)
    have rest := bytes_congr n (p + 1) (q + 1) fun i l => by
      have e : ∀ x : UInt64, x + 1 + UInt64.ofNat i = x + UInt64.ofNat (i + 1) := fun x => by
        rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
      rw [e, e]; exact h (i + 1) (by omega)
    simp only [SvmState.readBytes, SvmState.readU8, head, rest]

/-- The bytes of a 32-bit word follow from the word that is read there. -/
theorem word32_bytes {s : SvmState} {p : UInt64} {v : UInt32} (h : s.readU32 p = v) : s.readBytes p 4 = bytes32 v := by
  have a2 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  have a3 : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
  subst h
  simp only [SvmState.readBytes, bytes32, a3, a2, SvmState.readU8, SvmState.readU32, List.cons.injEq, and_true]
  have out (x : BitVec 8) (k : Nat) (l : 8 ≤ k) : x.getLsbD k = false := BitVec.getLsbD_of_ge x k l
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i l
  · simp [l]
  · simp [l, show i < 32 by omega, show 8 + i < 32 by omega, show 8 + i < 16 by omega, show 8 + i < 24 by omega]
  · simp [l, out _ (16 + i) (by omega), out _ (16 + i - 8) (by omega), show i < 32 by omega, show 16 + i < 32 by omega, show 16 + i < 24 by omega]
  · simp [l, out _ (24 + i) (by omega), out _ (24 + i - 8) (by omega), out _ (24 + i - 16) (by omega), show i < 32 by omega, show 24 + i < 32 by omega]

/-- Two places that read the same 32-bit word hold the same four bytes. -/
theorem bytes_of_word32 {s t : SvmState} {p q : UInt64} (h : s.readU32 p = t.readU32 q) : s.readBytes p 4 = t.readBytes q 4 :=
  (word32_bytes h).trans (word32_bytes rfl).symm

theorem bytes_split {s : SvmState} (p : UInt64) : ∀ (n m : Nat), s.readBytes p (n + m) = s.readBytes p n ++ s.readBytes (p + UInt64.ofNat n) m := by
  intro n
  induction n generalizing p with
  | zero => intro m; simp [SvmState.readBytes]
  | succ n ih =>
    intro m
    have e : p + 1 + UInt64.ofNat n = p + UInt64.ofNat (n + 1) := by
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
    rw [Nat.add_right_comm]
    simp only [SvmState.readBytes, List.cons_append, ih, e]

/-- Two places that read the same 64-bit word hold the same eight bytes. -/
theorem bytes_of_word {s t : SvmState} {p q : UInt64} (h : s.readU64 p = t.readU64 q) : s.readBytes p 8 = t.readBytes q 8 := by
  have low := congrArg UInt64.toUInt32 h
  have high := congrArg (fun x : UInt64 => (x >>> 32).toUInt32) h
  have lo (a b : UInt32) : (a.toUInt64 ||| (b.toUInt64 <<< 32)).toUInt32 = a := SvmState.u32_or_shl32_toUInt32 a b
  have hi (a b : UInt32) : ((a.toUInt64 ||| (b.toUInt64 <<< 32)) >>> 32).toUInt32 = b := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i l
    simp [l, show 32 + i < 64 by omega]
  simp only [SvmState.readU64, lo, hi] at low high
  rw [show (8 : Nat) = 4 + 4 from rfl, bytes_split, bytes_split]
  exact congr (congrArg List.append (bytes_of_word32 low)) (bytes_of_word32 high)

/-- Two places that read the same key hold the same 32 bytes. -/
theorem bytes_of_key {s t : SvmState} {p q : UInt64} (h : readPubkey s p = readPubkey t q) : s.readBytes p 32 = t.readBytes q 32 := by
  have w := Pubkey.mk.injEq .. ▸ h
  obtain ⟨a, b, c, d⟩ := w
  have split (u : SvmState) (x : UInt64) : u.readBytes x 32 =
      u.readBytes x 8 ++ (u.readBytes (x + 8) 8 ++ (u.readBytes (x + 16) 8 ++ u.readBytes (x + 24) 8)) := by
    have e1 : x + 8 + 8 = x + 16 := by rw [UInt64.add_assoc]; rfl
    have e2 : x + 16 + 8 = x + 24 := by rw [UInt64.add_assoc]; rfl
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, bytes_split, bytes_split, bytes_split]
    change u.readBytes x 8 ++ (u.readBytes (x + 8) 8 ++ (u.readBytes (x + 8 + 8) 8 ++ u.readBytes (x + 8 + 8 + 8) 8)) = _
    rw [e1, e2]
  rw [split, split, bytes_of_word a, bytes_of_word b, bytes_of_word c, bytes_of_word d]

/-- A search that reports success has found the canonical address of the decoded seeds, and written it. -/
theorem search_found {v n g a b : UInt64} {s t : SvmState} (h : sysTryFindProgramAddress v n g a b s = .ok 0 t) :
    ∃ seeds address bump, decodeSignerSeedGroup s.mem v n.toNat = some seeds ∧ tryFindPda seeds (s.readBytes g 32) = some (address, bump) ∧
      t = (s.writeU8 b bump).writeBytes a address := by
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
    unfold applyPdaResult at h
    dsimp only at h
    split at h
    · cases h
    simp only [SvmStep.ok.injEq, true_and] at h
    exact ⟨seeds, d, y, decoded, f, h.symm⟩

/-- The account at `e` stands at the canonical program address, under `program`, of three seeds: the mark of an epoch
    record, the key of the account at `pool`, and the epoch number that the account at `e` itself holds. -/
def AtEpochAddress (s : SvmState) (e pool program : UInt64) : Prop :=
  ∃ bump, tryFindPda (bytes32 epochEndTag ++ s.readBytes (pool + 8) 32 ++ s.readBytes (e + 88 + End.epoch) 8) (s.readBytes program 32)
    = some (s.readBytes (e + 8) 32, bump)

/-- The block of seeds as `epochEndSeeds` leaves it: tag, pool key and epoch number, and the three entries that name them.
    Only the block is written. -/
theorem epoch_seeds (u : SvmState) (m pool epoch : UInt64) (w : m.toNat + 232 < 2 ^ 64) :
    let v := (((((((((u.writeU64 (m + 208) epoch).writeU32 m epochEndTag).writeU8 (m + 4) 0).writeU64 (m + 32) m).writeU64 (m + 40) 4).writeU64
      (m + 48) pool).writeU64 (m + 56) 32).writeU64 (m + 64) (m + 208)).writeU64 (m + 72) 8)
    Wrote m.toNat 232 u v ∧ v.readU64 (m + 32) = m ∧ v.readU64 (m + 40) = 4 ∧ v.readU64 (m + 48) = pool ∧ v.readU64 (m + 56) = 32 ∧
      v.readU64 (m + 64) = m + 208 ∧ v.readU64 (m + 72) = 8 ∧ v.readBytes m 4 = bytes32 epochEndTag ∧ v.readU64 (m + 208) = epoch := by
  intro v
  have at' (o : UInt64) (l : o.toNat ≤ 232) : (m + o).toNat = m.toNat + o.toNat := plus (by omega)
  have o4 : (m + 4).toNat = m.toNat + 4 := at' 4 (by decide)
  have o32 : (m + 32).toNat = m.toNat + 32 := at' 32 (by decide)
  have o40 : (m + 40).toNat = m.toNat + 40 := at' 40 (by decide)
  have o48 : (m + 48).toNat = m.toNat + 48 := at' 48 (by decide)
  have o56 : (m + 56).toNat = m.toNat + 56 := at' 56 (by decide)
  have o64 : (m + 64).toNat = m.toNat + 64 := at' 64 (by decide)
  have o72 : (m + 72).toNat = m.toNat + 72 := at' 72 (by decide)
  have o208 : (m + 208).toNat = m.toNat + 208 := at' 208 (by decide)
  obtain ⟨v1, h1⟩ : ∃ x, x = u.writeU64 (m + 208) epoch := ⟨_, rfl⟩
  have w1 : Wrote (m + 208).toNat 8 u v1 := by rw [h1]; exact wrote64 u (by omega)
  obtain ⟨v2, h2⟩ : ∃ x, x = v1.writeU32 m epochEndTag := ⟨_, rfl⟩
  have w2 : Wrote m.toNat 4 v1 v2 := by rw [h2]; exact wrote32 v1 (by omega)
  obtain ⟨v3, h3⟩ : ∃ x, x = v2.writeU8 (m + 4) 0 := ⟨_, rfl⟩
  have w3 : Wrote (m + 4).toNat 1 v2 v3 := by rw [h3]; exact wrote8 v2
  obtain ⟨v4, h4⟩ : ∃ x, x = v3.writeU64 (m + 32) m := ⟨_, rfl⟩
  have w4 : Wrote (m + 32).toNat 8 v3 v4 := by rw [h4]; exact wrote64 v3 (by omega)
  obtain ⟨v5, h5⟩ : ∃ x, x = v4.writeU64 (m + 40) 4 := ⟨_, rfl⟩
  have w5 : Wrote (m + 40).toNat 8 v4 v5 := by rw [h5]; exact wrote64 v4 (by omega)
  obtain ⟨v6, h6⟩ : ∃ x, x = v5.writeU64 (m + 48) pool := ⟨_, rfl⟩
  have w6 : Wrote (m + 48).toNat 8 v5 v6 := by rw [h6]; exact wrote64 v5 (by omega)
  obtain ⟨v7, h7⟩ : ∃ x, x = v6.writeU64 (m + 56) 32 := ⟨_, rfl⟩
  have w7 : Wrote (m + 56).toNat 8 v6 v7 := by rw [h7]; exact wrote64 v6 (by omega)
  obtain ⟨v8, h8⟩ : ∃ x, x = v7.writeU64 (m + 64) (m + 208) := ⟨_, rfl⟩
  have w8 : Wrote (m + 64).toNat 8 v7 v8 := by rw [h8]; exact wrote64 v7 (by omega)
  obtain ⟨v9, h9⟩ : ∃ x, x = v8.writeU64 (m + 72) 8 := ⟨_, rfl⟩
  have w9 : Wrote (m + 72).toNat 8 v8 v9 := by rw [h9]; exact wrote64 v8 (by omega)
  have value : v = v9 := by simp only [v, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  rw [value]
  have inside {a k : Nat} {x y : SvmState} (w : Wrote a k x y) (lo : m.toNat ≤ a) (hi : a + k ≤ m.toNat + 232) : Wrote m.toNat 232 x y :=
    w.wide lo hi
  have keep {a k : Nat} {x y : SvmState} (w : Wrote a k x y) (o : UInt64) (ho : (m + o).toNat = m.toNat + o.toNat) (ok : o.toNat ≤ 224)
      (away : m.toNat + o.toNat + 8 ≤ a ∨ a + k ≤ m.toNat + o.toNat) : y.readU64 (m + o) = x.readU64 (m + o) :=
    w.r64 (by omega) (by omega)
  have p1 : v9.readU64 (m + 32) = m := by
    rw [keep w9 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w8 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w7 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w6 32 o32 (by decide) (by simp <;> omega)]
    rw [keep w5 32 o32 (by decide) (by simp <;> omega)]
    rw [h4]; exact SvmState.readU64_writeU64_same ..
  have l1 : v9.readU64 (m + 40) = 4 := by
    rw [keep w9 40 o40 (by decide) (by simp <;> omega)]
    rw [keep w8 40 o40 (by decide) (by simp <;> omega)]
    rw [keep w7 40 o40 (by decide) (by simp <;> omega)]
    rw [keep w6 40 o40 (by decide) (by simp <;> omega)]
    rw [h5]; exact SvmState.readU64_writeU64_same ..
  have p2 : v9.readU64 (m + 48) = pool := by
    rw [keep w9 48 o48 (by decide) (by simp <;> omega)]
    rw [keep w8 48 o48 (by decide) (by simp <;> omega)]
    rw [keep w7 48 o48 (by decide) (by simp <;> omega)]
    rw [h6]; exact SvmState.readU64_writeU64_same ..
  have l2 : v9.readU64 (m + 56) = 32 := by
    rw [keep w9 56 o56 (by decide) (by simp <;> omega)]
    rw [keep w8 56 o56 (by decide) (by simp <;> omega)]
    rw [h7]; exact SvmState.readU64_writeU64_same ..
  have p3 : v9.readU64 (m + 64) = m + 208 := by
    rw [keep w9 64 o64 (by decide) (by simp <;> omega)]
    rw [h8]; exact SvmState.readU64_writeU64_same ..
  have l3 : v9.readU64 (m + 72) = 8 := by
    rw [h9]; exact SvmState.readU64_writeU64_same ..
  have q : v9.readU64 (m + 208) = epoch := by
    rw [keep w9 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w8 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w7 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w6 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w5 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w4 208 o208 (by decide) (by simp <;> omega)]
    rw [keep w3 208 o208 (by decide) (by simp <;> omega)]
    exact (keep w2 208 o208 (by decide) (by simp <;> omega)).trans (by have r := SvmState.readU64_writeU64_same u (m + 208) epoch; rw [← h1] at r; exact r)
  have tag : v9.readBytes m 4 = bytes32 epochEndTag := by
    have first : v9.readBytes m 4 = v2.readBytes m 4 := bytes_congr 4 m m fun i l => by
      have : (m + UInt64.ofNat i).toNat = m.toNat + i := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [w9.mem _ (.inl (by omega)), w8.mem _ (.inl (by omega)), w7.mem _ (.inl (by omega)), w6.mem _ (.inl (by omega)),
        w5.mem _ (.inl (by omega)), w4.mem _ (.inl (by omega)), w3.mem _ (.inl (by omega))]
    rw [first]
    refine word32_bytes ?_
    rw [h2]; exact readU32_writeU32_same ..
  refine ⟨?_, p1, l1, p2, l2, p3, l3, tag, q⟩
  exact (inside w1 (by omega) (by omega)).also ((inside w2 (by omega) (by omega)).also ((inside w3 (by omega) (by omega)).also
    ((inside w4 (by omega) (by omega)).also ((inside w5 (by omega) (by omega)).also ((inside w6 (by omega) (by omega)).also
    ((inside w7 (by omega) (by omega)).also ((inside w8 (by omega) (by omega)).also (inside w9 (by omega) (by omega)))))))))

theorem end_address {e pool program epoch d : UInt64} {s t : SvmState} (h : settledEpoch e pool program epoch s = .ok d t) (room : 232 ≤ s.stackSp.toNat)
    (ne : Near s e) (np : Near s pool) (ng : Near s program) : AtEpochAddress s e pool program := by
  steps [settledEpoch, epochEndSeeds, canonicalBump, seedStart, part, AccountView.keyPtr] at h
  obtain ⟨m, u, al, _, _, ⟨rc, _, search, zero, address, -, rfl⟩, -, -, held, -, rfl⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  have at' (o : UInt64) (l : o.toNat ≤ 232) : (m + o).toNat = m.toNat + o.toNat := plus (by omega)
  have off (k o : UInt64) (j : UInt64) (q : k + o = j) : m + k + o = m + j := by rw [UInt64.add_assoc, q]
  rw [off 32 (16 * 0) 32 rfl, off 32 (16 * 0 + 8) 40 rfl, off 32 (16 * 1) 48 rfl, off 32 (16 * 1 + 8) 56 rfl,
    off 32 (16 * 2) 64 rfl, off 32 (16 * 2 + 8) 72 rfl, show ABI.accKeyOffset = 8 from rfl] at search
  have o4 := at' 4 (by decide); have o32 := at' 32 (by decide); have o40 := at' 40 (by decide); have o48 := at' 48 (by decide)
  have o56 := at' 56 (by decide); have o64 := at' 64 (by decide); have o72 := at' 72 (by decide)
  have o208 := at' 208 (by decide); have o176 := at' 176 (by decide); have o224 := at' 224 (by decide)
  have c4 : (4 : UInt64).toNat = 4 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have c40 : (40 : UInt64).toNat = 40 := rfl
  have c48 : (48 : UInt64).toNat = 48 := rfl
  have c56 : (56 : UInt64).toNat = 56 := rfl
  have c64 : (64 : UInt64).toNat = 64 := rfl
  have c72 : (72 : UInt64).toNat = 72 := rfl
  have c208 : (208 : UInt64).toNat = 208 := rfl
  have c176 : (176 : UInt64).toNat = 176 := rfl
  have c224 : (224 : UInt64).toNat = 224 := rfl
  obtain ⟨written, p1, l1, p2, l2, p3, l3, tag, epoch_word⟩ := epoch_seeds u m (pool + 8) epoch (by omega)
  generalize (((((((((u.writeU64 (m + 208) epoch).writeU32 m epochEndTag).writeU8 (m + 4) 0).writeU64 (m + 32) m).writeU64 (m + 40) 4).writeU64
    (m + 48) (pool + 8)).writeU64 (m + 56) 32).writeU64 (m + 64) (m + 208)).writeU64 (m + 72) 8) = v9
    at search written p1 l1 p2 l2 p3 l3 tag epoch_word
  have rc0 : rc = 0 := eq_of_beq zero
  subst rc0
  have found := find_wrote (p := m) (o := 176) (b := 224) (m := 232) search (by decide) (by omega)
  have same (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : v9.mem x = s.mem x :=
    (written.mem x (.inr (by omega))).trans (us.mem x l)
  have same' (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) {w : SvmState} (f : Wrote m.toNat 232 v9 w) : w.mem x = s.mem x :=
    (f.mem x (.inr (by omega))).trans (same x l)
  have above (k : Nat) (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) (hx : x.toNat + k < 2 ^ 64) (i : Nat) (hi : i < k) :
      s.stackSp.toNat ≤ (x + UInt64.ofNat i).toNat := by
    have : (x + UInt64.ofNat i).toNat = x.toNat + i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have e1 := ne.1; have e2 := ne.2; have q1 := np.1; have q2 := np.2; have g1 := ng.1; have g2 := ng.2
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by omega)
  have ek : (e + 8).toNat = e.toNat + 8 := plus (by omega)
  have ed : (e + 88).toNat = e.toNat + 88 := plus (show e.toNat + 88 < 2 ^ 64 by omega)
  have ee : (e + 88 + End.epoch).toNat = e.toNat + 88 + End.epoch.toNat := by
    have : End.epoch.toNat ≤ 64 := by decide
    rw [plus (by omega), ed]
  obtain ⟨seeds, found_at, bump, dec, pda, result⟩ := search_found search
  have decoded : seeds = v9.readBytes m 4 ++ (v9.readBytes (pool + 8) 32 ++ v9.readBytes (m + 208) 8) := by
    have e1 : m + 32 + 8 = m + 40 := off 32 8 40 rfl
    have e2 : m + 32 + 16 = m + 48 := off 32 16 48 rfl
    have e3 : m + 48 + 8 = m + 56 := off 48 8 56 rfl
    have e4 : m + 48 + 16 = m + 64 := off 48 16 64 rfl
    have e5 : m + 64 + 8 = m + 72 := off 64 8 72 rfl
    have word (x : UInt64) : memReadU64 v9.mem x = v9.readU64 x := rfl
    have bytes (x : UInt64) (k : Nat) : memReadBytes v9.mem x k = v9.readBytes x k := (SvmState.readBytes_eq_memReadBytes ..).symm
    have n4 : (4 : UInt64).toNat = 4 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have l4 : ¬ (4 : UInt64) > MAX_PDA_SEED_LEN := by decide
    have l32 : ¬ (32 : UInt64) > MAX_PDA_SEED_LEN := by decide
    have l8 : ¬ (8 : UInt64) > MAX_PDA_SEED_LEN := by decide
    rw [show (3 : UInt64).toNat = 3 from rfl] at dec
    simp only [decodeSignerSeedGroup, word, bytes, e1, e2, e3, e4, e5, p1, l1, p2, l2, p3, l3, l4, l32, l8, n4, n32, n8, decide_false, Bool.false_or] at dec
    split at dec
    · cases dec
    split at dec
    · cases dec
    rename_i r1
    split at r1
    · cases r1
    split at r1
    · cases r1
    rename_i r2
    split at r2
    · cases r2
    simp only [Option.some.injEq, List.append_nil] at r1 r2 dec
    subst r2 r1 dec
    rfl
  have key : v9.readBytes (pool + 8) 32 = s.readBytes (pool + 8) 32 :=
    bytes_congr 32 _ _ fun i l => same _ (above 32 _ (by omega) (by omega) i l)
  have prog : v9.readBytes program 32 = s.readBytes program 32 :=
    bytes_congr 32 _ _ fun i l => same _ (above 32 _ g1 (by omega) i l)
  have recorded : t.readU64 (e + 88 + End.epoch) = epoch := by
    simp only [Bool.and_eq_true] at held
    exact eq_of_beq held.2
  have epoch_bytes : v9.readBytes (m + 208) 8 = s.readBytes (e + 88 + End.epoch) 8 := by
    rw [bytes_of_word (t := t) (q := e + 88 + End.epoch) (epoch_word.trans recorded.symm)]
    have : End.epoch.toNat ≤ 64 := by decide
    exact bytes_congr 8 _ _ fun i l => same' _ (above 8 _ (by omega) (by omega) i l) found
  have own : s.readBytes (e + 8) 32 = found_at := by
    have len : found_at.length = 32 := (tryFindPda_some_spec _ _ pda).2.2.2.1
    have written_at : t.readBytes (m + 176) 32 = found_at := by
      rw [result, ← len]
      exact SvmState.readBytes_writeBytes_same _ _ _ (by omega)
    rw [← written_at, ← bytes_of_key (of_decide_eq_true address)]
    exact (bytes_congr 32 _ _ fun i l => same' _ (above 32 _ (by omega) (by omega) i l) found).symm
  refine ⟨bump, ?_⟩
  rw [← tag, ← key, ← epoch_bytes, ← prog, own, List.append_assoc, ← decoded]
  exact pda

/-- The address condition reads account bytes and the program id only, so a stretch of stack use does not change it. -/
theorem AtEpochAddress.same {k : Nat} {s t : SvmState} {e pool program : UInt64} (i : AtEpochAddress t e pool program) (u : Uses k s t)
    (ne : Near s e) (np : Near s pool) (ng : Near s program) : AtEpochAddress s e pool program := by
  have e1 := ne.1; have e2 := ne.2; have p1 := np.1; have p2 := np.2; have g1 := ng.1; have g2 := ng.2
  have bytes (x : UInt64) (n : Nat) (l : s.stackSp.toNat ≤ x.toNat) (h : x.toNat + n < 2 ^ 64) : t.readBytes x n = s.readBytes x n :=
    bytes_congr n x x fun j lj => u.mem _ (by
      have : (x + UInt64.ofNat j).toNat = x.toNat + j := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have c : End.epoch.toNat ≤ 64 := by decide
  have pk : (pool + 8).toNat = pool.toNat + 8 := plus (by omega)
  have ek : (e + 8).toNat = e.toNat + 8 := plus (by omega)
  have ed : (e + 88).toNat = e.toNat + 88 := plus (by omega)
  have ee : (e + 88 + End.epoch).toNat = e.toNat + 88 + End.epoch.toNat := by rw [plus (by omega), ed]
  unfold AtEpochAddress at i ⊢
  rw [bytes (pool + 8) 32 (by omega) (by omega), bytes (e + 88 + End.epoch) 8 (by omega) (by omega), bytes program 32 g1 (by omega),
    bytes (e + 8) 32 (by omega) (by omega)] at i
  exact i

/-! ### CollectLocked -/

/-- What holds when `collectLocked` succeeds: `a i` is the account at position `i`, `s` the state before, `t` after. -/
structure Drawn (s t : SvmState) (program : UInt64) (a : UInt64 → UInt64) (due : UInt64) : Prop where
  /-- The holder of the lot signed. -/
  signed : s.readU8 (a 0 + 1) ≠ 0
  /-- Pool and lot belong to this program, to each other and to the signer, and the epoch of the lot is settled. -/
  bound : IsPool s (a 1) program ∧ IsLot s (a 2) (a 1) (a 0) program ∧ IsEnd s (a 3) program (s.readU64 (a 2 + 88 + Lot.epoch))
  /-- The Token program pays, out of the release escrow of the pool, in the quote mint. -/
  source : readPubkey s (a 7 + 8) = tokenProgram ∧ readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.releaseEscrow) ∧ readPubkey s (a 6 + 8) = quoteMint
  /-- The money goes to an account that the holder controls. -/
  dest : Holds s (a 5) quoteMint (readPubkey s (a 0 + 8))
  /-- The pool has at least this much settled and not yet paid out; the program refuses to pay more. -/
  reserved : due ≤ s.readU64 (a 1 + 88 + Pool.settledUnpaid)
  /-- The lot is gone afterwards: nobody can collect it again. -/
  gone : t.readU64 (a 2 + 80) = 0

theorem next_lot {α : Type} {l : List Calls} {P : SvmState → Prop} {s : SvmState} {d e : UInt64} {f : UInt64 → SolanaM α}
    (h : Runs l P (f (lotPayment (s.readU64 (d + Lot.start)) (s.readU64 (d + Lot.lock)) (s.readU64 (e + End.shares)) (s.readU64 (e + End.payment)))) s) :
    Runs l P (Wrapper.lotDue d e >>= f) s := .next fun x t k => by obtain ⟨rfl, rfl⟩ := due_ok k; exact h

theorem lot_closed {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeLot a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : a = dest ∨ a.toNat + extent ≤ dest.toNat ∨ dest.toNat + extent ≤ a.toNat) : t.readU64 (a + 80) = 0 := by
  steps [closeLot] at h
  obtain ⟨_, _, -, _, _, -, _, _, -, g⟩ := h
  exact give_ok g w1 w2 d

/-- **CollectLocked.** It makes at most one call: the lot's exact part of the payment recorded for its epoch, out of the
    release escrow. It succeeds only for the holder of the lot and only towards an account of that holder. At the order, the
    destination's token owner is the holder stored in the lot. -/
theorem collect_locked {arr program : UInt64} {s : SvmState} (i : Input s arr 8) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let due := lotPayment (s.readU64 (a 2 + 88 + Lot.start)) (s.readU64 (a 2 + 88 + Lot.lock)) (s.readU64 (a 3 + 88 + End.shares)) (s.readU64 (a 3 + 88 + End.payment))
    Runs (paidTo ⟨a 7, a 4, a 6, a 5, a 1, due⟩ (readPubkey s (a 2 + 88 + Lot.holder))) (fun t => Drawn s t program a due) (collectLocked arr program) s := by
  intro a due
  dsimp only [paidTo]
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 8) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n0 := near (in' 0 (by decide)) top; have n1 := near (in' 1 (by decide)) top; have n2 := near (in' 2 (by decide)) top; have n3 := near (in' 3 (by decide)) top
  have n4 := near (in' 4 (by decide)) top; have n5 := near (in' 5 (by decide)) top; have n6 := near (in' 6 (by decide)) top; have n7 := near (in' 7 (by decide)) top
  unfold collectLocked
  refine next_acc <| next_acc <| next_acc <| next_acc <| next_acc <| next_acc <| next_signed fun c1 => next_writes <| next_writes <| next_writes <| next_writes <|
    next_writes <| .next fun _ t1 pl => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  refine next_key fun e4 => next_quote fun e6 => next_acc ?_
  rw [i.same u1.ran 7 (by decide)]
  refine next_token fun e7 => .next fun _ t2 lt => ?_
  obtain ⟨rfl, u2, isLot⟩ := lot_ok lt (by have := u1.room; omega)
  have u12 := u1.trans u2
  refine next_load8 <| next_require fun _ => .next fun ok t3 us => ?_
  obtain ⟨rfl, held⟩ := usable_ok us
  refine next_require fun yes => next_acc <| next_load64 ?_
  rw [i.same u12.ran 3 (by decide), u12.word n2.2 (by decide)]
  refine .next fun _ t4 en => ?_
  obtain ⟨rfl, u3, isEnd⟩ := end_ok en (by have := u12.room; omega)
  have u := u12.trans u3
  refine next_lot ?_
  rw [u.word n2.2 (by decide), u.word n2.2 (by decide), u.word n3.2 (by decide), u.word n3.2 (by decide)]
  refine .next fun _ t5 l5 => next_balance <| .next fun args s0 al => .next fun _ s1 st1 => .next fun _ t6 st2 => ?_
  obtain ⟨least, l5⟩ := lower_ok l5
  have least' : due ≤ s.readU64 (a 1 + 88 + Pool.settledUnpaid) := by
    rw [u.word n1.2 (by decide)] at least
    exact least
  have r5 : Ran 648 s t5 := by rw [l5]; exact ran_field u.ran (in' 1 (by decide)) (by decide)
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  have q1 := r5.room; have q2 := r5.low
  obtain ⟨us', sp, e, m1, m2⟩ := prepared (mint := a 6) (amount := due) al (by omega)
  have r6 := r5.trans us'.ran
  refine next_acc ?_
  rw [i.same r6 7 (by decide)]
  have q := (u1.name n6.1 (by decide)).symm.trans e6
  have to : Holds s (a 5) quoteMint (readPubkey s (a 0 + 8)) := by
    have k := (held yes).same u12 n5
    rw [u12.name n6.1 (by decide), q, show readPubkey _ (AccountView.keyPtr (a 0)) = _ from u12.name n0.1 (by decide)] at k
    exact k
  have pay := escrow_as (c := fun m j => Asks ⟨a 7, a 4, a 6, a 5, a 1, due⟩ m j ∧ ownerIn m (a 5) = readPubkey s (a 2 + 88 + Lot.holder))
    (token := a 7) (source := a 4) (dest := a 5) (pool := a 1) (args := args) (s := (s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due)
    (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) (in' 4 (by decide)) (by rw [m1]; exact in' 6 (by decide)) (in' 5 (by decide)) (in' 1 (by decide))
    (fun _ m j k p => by
      rw [m1, m2] at p
      refine ⟨p, (ownerIn_unwritten k (by rw [sp]; omega) (in' 5 (by decide))).trans ?_⟩
      have poolSized : s.readU64 (a 1 + 80) ≠ tokenSize := by rw [isPool.2.1]; decide
      have far := holds_apart to poolSized (i.apart 5 1 (by decide) (by decide))
      have big := (in' 5 (by decide)).2
      have pb := (in' 1 (by decide)).2
      have x : extent = 10328 := rfl
      have field : (s.readU64 (arr + 8 * 1) + 88 + Pool.settledUnpaid).toNat = (a 1).toNat + 88 + Pool.settledUnpaid.toNat := by
        have e : (a 1 + 88).toNat = (a 1).toNat + 88 := plus (by simp; omega)
        have o : Pool.settledUnpaid.toNat ≤ 1000 := by decide
        exact (plus (p := a 1 + 88) (by omega)).trans (by rw [e])
      have o : Pool.settledUnpaid.toNat ≤ 1000 := by decide
      have e1 : readPubkey ((s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due) (a 5 + 88 + Tok.owner) = readPubkey t5 (a 5 + 88 + Tok.owner) := by
        have k := above_key (s := t5) (t := (s0.writeU64 (args + 0) (a 6)).writeU64 (args + 8) due) (fun x l => us'.mem x (by omega))
          (in' 5 (by decide)) (o := 88 + Tok.owner) (by decide)
        rw [← UInt64.add_assoc] at k
        exact k
      have e2 : readPubkey t5 (a 5 + 88 + Tok.owner) = readPubkey s (a 5 + 88 + Tok.owner) := by
        have k := above_key (fun x l => u.mem x (by omega)) (in' 5 (by decide)) (o := 88 + Tok.owner) (by decide)
        rw [← UInt64.add_assoc] at k
        rw [l5, owner_past (by omega) (by omega) (in' 5 (by decide))]
        exact k
      rw [e1, e2]
      exact to.2.2.2.1.trans (isLot.same u1 n2 n1.1 n0.1 own).2.2.2.2.2)
  rw [m2] at pay
  rw [← List.append_nil (ite (due = 0) _ _)]
  refine .part pay.1 fun _ t7 _ => next_balance <| next_require fun _ => .done fun _ t e => ?_
  refine ⟨c1, ⟨isPool, isLot.same u1 n2 n1.1 n0.1 own, isEnd.same u n3 own⟩, ⟨(u1.name n7.1 (by decide)).symm.trans e7,
    (u1.name n4.1 (by decide)).symm.trans (e4.trans (u1.name n1.2 (by decide))), q⟩, to, least', lot_closed e (in' 2 (by decide)) (in' 0 (by decide)) (i.apart 2 0 (by decide) (by decide))⟩

end PerpUpG0003.LpLots
