/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Which calls each calling function of the Wrapper needs (`Only`): it runs the same, whatever the called programs do, if every call
  is refused but those to the program meant, with data that are not empty and begin with the byte meant. This is told from the words
  that the function writes before its call: the instruction names the program, the place of the data and a length that is not zero,
  the byte at that place is the order, and nothing written later touches any of them. Two proofs use this: that no share is minted
  (`MintProofs`, `LpNoShare`), and that a run needs only calls of the programs whose identity it has checked (`LpTargets`).
-/
import PerpUpG0004.LpSteps
import PerpUpG0004.Wrapper.LpDispatch
import PerpUpG0004.Wrapper.Program

set_option autoImplicit false

namespace PerpUpG0004.CallSends

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004 PerpUpG0004.Wrapper

/-! ### Bytes of a block that a step leaves alone -/

/-- The bytes at the places `D` behind `b` are as they were. -/
def Held (b : UInt64) (D : UInt64 → Prop) (s t : SvmState) : Prop := ∀ k, D k → t.mem (b + k) = s.mem (b + k)

/-- A step that leaves these bytes alone, wherever it is started. -/
structure Off {α : Type} (b : UInt64) (D : UInt64 → Prop) (f : SolanaM α) : Prop where
  keeps : ∀ s a t, f s = .ok a t → Held b D s t

section
variable {b o v p q : UInt64} {D : UInt64 → Prop}

theorem Off.read {α : Type} (f : SolanaM α) [Reads f] : Off b D f := ⟨fun _ _ _ h _ _ => by rw [reads h]⟩

theorem Off.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (x : Off b D m) (y : ∀ a, Off b D (f a)) : Off b D (m >>= f) :=
  ⟨fun s c t h k d => by
    obtain ⟨a, u, h1, h2⟩ := bind_ok.mp h
    exact ((y a).keeps u c t h2 k d).trans (x.keeps s a u h1 k d)⟩

theorem beside {k j : UInt64} {n : Nat} (far : k.toNat < o.toNat ∨ o.toNat + n ≤ k.toNat) (w : o.toNat + n ≤ 2 ^ 64) (l : j.toNat < n) :
    b + k ≠ b + o + j := fun e => by
  rw [UInt64.add_assoc] at e
  have z := congrArg UInt64.toNat ((UInt64.add_right_inj b).mp e)
  rw [UInt64.toNat_add] at z
  omega

theorem beside_raw {k : UInt64} {n : Nat} (far : k.toNat < o.toNat ∨ o.toNat + n ≤ k.toNat) (w : o.toNat + n ≤ 2 ^ 64) (l : 0 < n) :
    b + k ≠ b + o := fun e => beside (j := 0) far w l (by rw [UInt64.add_zero]; exact e)

theorem put8 {r : SvmState} {a x : UInt64} {v : UInt8} (h : x ≠ a) : (r.writeU8 a v).mem x = r.mem x := by
  simp [SvmState.writeU8, h]

theorem put32 {r : SvmState} {a x : UInt64} {v : UInt32} (h : ∀ j : UInt64, j.toNat < 4 → x ≠ a + j) (h0 : x ≠ a) :
    (r.writeU32 a v).mem x = r.mem x := by
  have h3 := h 3 (by decide)
  rw [show (3 : UInt64) = 2 + 1 from rfl, ← UInt64.add_assoc] at h3
  unfold SvmState.writeU32 SvmState.writeU16
  rw [put8 h3, put8 (h 2 (by decide)), put8 (h 1 (by decide)), put8 h0]

theorem put64 {r : SvmState} {a x v : UInt64} (h : ∀ j : UInt64, j.toNat < 8 → x ≠ a + j) (h0 : x ≠ a) :
    (r.writeU64 a v).mem x = r.mem x := by
  unfold SvmState.writeU64
  rw [put32 (fun j l => by rw [UInt64.add_assoc]; exact h _ (by rw [UInt64.toNat_add]; simp; omega)) (h 4 (by decide)),
    put32 (fun j l => h j (by omega)) h0]

theorem away {a j : UInt64} (l : 0 < j.toNat) : a ≠ a + j := fun e => by
  have z : (0 : UInt64) = j := (UInt64.add_right_inj a).mp ((UInt64.add_zero a).trans e)
  rw [← z] at l
  exact absurd l (by decide)

theorem low32 {r : SvmState} {a : UInt64} {v : UInt32} : (r.writeU32 a v).mem a = v.toUInt16.toUInt8 := by
  change (((r.writeU16 a v.toUInt16).writeU8 (a + 2) _).writeU8 (a + 2 + 1) _).mem a = _
  rw [UInt64.add_assoc, put8 (away (by decide)), put8 (away (by decide))]
  change ((r.writeU8 a v.toUInt16.toUInt8).writeU8 (a + 1) _).mem a = _
  rw [put8 (away (by decide))]
  simp [SvmState.writeU8]

theorem low64 {r : SvmState} {a v : UInt64} : (r.writeU64 a v).mem a = v.toUInt32.toUInt16.toUInt8 := by
  change ((r.writeU32 a v.toUInt32).writeU32 (a + 4) _).mem a = _
  rw [put32 (fun j l => by rw [UInt64.add_assoc]; exact away (by rw [UInt64.toNat_add]; simp; omega)) (away (by decide)), low32]

theorem get_same {s t : SvmState} {a : UInt64} (h : ∀ j : UInt64, j.toNat < 8 → t.mem (a + j) = s.mem (a + j)) :
    t.readU64 a = s.readU64 a := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero] at h0
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h (4 + 1) (by decide); have h6 := h (4 + 2) (by decide); have h7 := h (4 + 3) (by decide)
  rw [← UInt64.add_assoc] at h5 h6 h7
  simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7]

theorem get_other {r : SvmState} {i : UInt64} (far : i.toNat + 8 ≤ o.toNat) (z : o.toNat + 8 ≤ 2 ^ 64) :
    (r.writeU64 (b + o) v).readU64 (b + i) = r.readU64 (b + i) := by
  refine get_same fun j l => ?_
  have e : (i + j).toNat = i.toNat + j.toNat := plus (by omega)
  have ne {x : UInt64} (g : (i + j).toNat < o.toNat + x.toNat) (z : o.toNat + x.toNat < 2 ^ 64) : b + i + j ≠ b + o + x := fun q => by
    rw [UInt64.add_assoc, UInt64.add_assoc] at q
    have q := congrArg UInt64.toNat ((UInt64.add_right_inj b).mp q)
    rw [UInt64.toNat_add o, e] at q
    omega
  exact put64 (fun x g => ne (by omega) (by omega)) (by
    have q := ne (x := 0) (by simp; omega) (by simp; omega)
    rwa [UInt64.add_zero] at q)

theorem off8 {v : UInt8} (e : p + q = b + o) (w : o.toNat + 1 ≤ 2 ^ 64) (far : ∀ k, D k → k.toNat < o.toNat ∨ o.toNat + 1 ≤ k.toNat) :
    Off b D (storeU8 p q v) := ⟨fun s _ t h k d => by
  rw [store8_ok.mp h, e]; exact put8 (beside_raw (far k d) w (by decide))⟩

theorem off32 {v : UInt32} (e : p + q = b + o) (w : o.toNat + 4 ≤ 2 ^ 64) (far : ∀ k, D k → k.toNat < o.toNat ∨ o.toNat + 4 ≤ k.toNat) :
    Off b D (storeU32 p q v) := ⟨fun s _ t h k d => by
  simp only [storeU32, rawStoreU32, SvmStep.ok.injEq, true_and] at h
  rw [← h, e]; exact put32 (fun j l => beside (far k d) w l) (beside_raw (far k d) w (by decide))⟩

theorem off64 (e : p + q = b + o) (w : o.toNat + 8 ≤ 2 ^ 64) (far : ∀ k, D k → k.toNat < o.toNat ∨ o.toNat + 8 ≤ k.toNat) :
    Off b D (storeU64 p q v) := ⟨fun s _ t h k d => by
  rw [store64_ok.mp h, e]; exact put64 (fun j l => beside (far k d) w l) (beside_raw (far k d) w (by decide))⟩

theorem offRaw (e : p = b + o) (w : o.toNat + 8 ≤ 2 ^ 64) (far : ∀ k, D k → k.toNat < o.toNat ∨ o.toNat + 8 ≤ k.toNat) :
    Off b D (rawStoreU64 p v) := ⟨fun s _ t h k d => by
  simp only [rawStoreU64, SvmStep.ok.injEq, true_and] at h
  rw [← h, e]; exact put64 (fun j l => beside (far k d) w l) (beside_raw (far k d) w (by decide))⟩

end

instance (p w0 w1 w2 w3 : UInt64) : Silent (storeKey p w0 w1 w2 w3) := by silent [storeKey]
instance (a b : UInt64) : Silent (pubkeyCopy a b) := by silent [pubkeyCopy]
instance (v i p l : UInt64) : Silent (part v i p l) := by silent [part]
instance (s : UInt64) (tag : UInt32) (b : UInt8) (k : UInt64) : Silent (seedStart s tag b k) := by silent [seedStart]
instance (s n : UInt64) : Silent (signerFor s n) := by silent [signerFor]
instance (arr i : UInt64) : Silent (acc arr i) := by silent [acc]
instance (a i : UInt64) : Silent (keyAt a i) := by silent [keyAt]
instance (e v a : UInt64) (w g : UInt8) : Silent (entry e v a w g) := by silent [entry]
local instance (a i : UInt64) : Reads (acc a i) := by only_reads [acc]
local instance (p : UInt64) : Reads (rawLoadU8 p) := ⟨fun _ _ _ h => by cases h; rfl⟩
local instance (p : UInt64) : Reads (rawLoadU64 p) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (k : UInt8) : Silent (Policy.adapterMaxAge k) := by silent [Policy.adapterMaxAge]
local instance (k : UInt8) : Reads (Policy.adapterMaxAge k) := ⟨fun _ _ _ h => by cases h; rfl⟩
local instance (a : UInt64) : Reads (AccountView.lamports a) := by only_reads [AccountView.lamports]

/-- The places behind the first `n` bytes of the block. -/
def Past (n : Nat) (k : UInt64) : Prop := n ≤ k.toNat

/-- These places, and that of the first byte of the data. -/
def Order (n : Nat) (d k : UInt64) : Prop := n ≤ k.toNat ∨ k = d

/-- These places, and those of the instruction's five words. -/
def Words (n : Nat) (d k : UInt64) : Prop := Order n d k ∨ k.toNat < 40

section
variable {k d o : UInt64} {n m : Nat}

theorem far_past (l : o.toNat + m ≤ n) (h : Past n k) : k.toNat < o.toNat ∨ o.toNat + m ≤ k.toNat := .inr (Nat.le_trans l h)

theorem far_order (l : o.toNat + m ≤ n) (l' : d.toNat < o.toNat ∨ o.toNat + m ≤ d.toNat) (h : Order n d k) :
    k.toNat < o.toNat ∨ o.toNat + m ≤ k.toNat := by
  rcases h with h | rfl
  · exact .inr (Nat.le_trans l h)
  · exact l'

theorem far_words (l : o.toNat + m ≤ n) (l' : d.toNat < o.toNat ∨ o.toNat + m ≤ d.toNat) (l40 : 40 ≤ o.toNat) (h : Words n d k) :
    k.toNat < o.toNat ∨ o.toNat + m ≤ k.toNat := h.elim (far_order l l') fun h => .inl (Nat.lt_of_lt_of_le h l40)
end

/-- A place written lies at the stated distance from the places that are kept. -/
macro "far" : tactic => `(tactic| (intro _; first
  | with_reducible exact far_past (by decide)
  | with_reducible exact far_order (by decide) (by decide)
  | with_reducible exact far_words (by decide) (by decide) (by decide)))

/-- The place of a store, counted from the start of the block. -/
macro "place" : tactic => `(tactic| (focus ((try simp only [UInt64.add_assoc]); first
  | done
  | with_reducible rfl
  | (with_reducible refine congrArg (HAdd.hAdd _) ?_; decide))))

/-- A step writes elsewhere in the block, or nothing. -/
macro "off" : tactic => `(tactic| (
  try unfold entry
  try unfold CPI.writeMeta
  try unfold CPI.writeAccountInfo
  try unfold pubkeyCopy
  try unfold storeKey
  try unfold seedStart
  try unfold signerFor
  try unfold part
  repeat' (first
    | with_reducible exact Off.read _
    | ((with_reducible apply off64); place; decide; far)
    | ((with_reducible apply offRaw); place; decide; far)
    | ((with_reducible apply off8); place; decide; far)
    | ((with_reducible apply off32); place; decide; far)
    | with_reducible refine Off.bind ?_ fun _ => ?_)))

/-! ### From the block to the call -/

/-- The data of a call have at least one byte, and the first one is `op`. -/
def First (op : UInt8) : Calls := fun m i => i.dataLen ≠ 0 ∧ m i.dataPtr = op

section
variable {α : Type} {Q : Calls} {b d key : UInt64} {op : UInt8} {n : Nat} {s0 s : SvmState}

/-- Before the data are written: the memory behind the block is that of the start. -/
def Open (b : UInt64) (n : Nat) (s0 s : SvmState) : Prop := Held b (Past n) s0 s

/-- The first byte of the data is written. -/
def Named (b : UInt64) (n : Nat) (d : UInt64) (op : UInt8) (s0 s : SvmState) : Prop := Held b (Past n) s0 s ∧ s.mem (b + d) = op

/-- The instruction is written: it names the program and the place of the data, which are not empty. -/
def Ready (b : UInt64) (n : Nat) (d key : UInt64) (op : UInt8) (s0 s : SvmState) : Prop :=
  s.readU64 b = key ∧ s.readU64 (b + 24) = b + d ∧ s.readU64 (b + 32) ≠ 0 ∧ Named b n d op s0 s

theorem before {m : SolanaM α} {f : α → SolanaM Unit} [Silent m] (x : Off b (Past n) m)
    (k : ∀ a t, Open b n s0 t → Only Q (f a) t) : Open b n s0 s → Only Q (m >>= f) s := fun h =>
  only_bind ((quiet _ _).only _) fun a t e => k a t fun i l => (x.keeps _ _ _ e i l).trans (h i l)

theorem named {p q : UInt64} {f : Unit → SolanaM Unit} (e : p + q = b + d) (l : d.toNat + 1 ≤ n) (w : n ≤ 2 ^ 64)
    (k : ∀ a t, Named b n d op s0 t → Only Q (f a) t) : Open b n s0 s → Only Q (storeU8 p q op >>= f) s := fun h =>
  only_bind ((quiet _ _).only _) fun a t z => by
    refine k a t ⟨fun i j => ((off8 (D := Past n) e (by omega) fun i j => .inr (Nat.le_trans l j)).keeps _ _ _ z i j).trans (h i j), ?_⟩
    rw [store8_ok.mp z, e]; simp [SvmState.writeU8]

/-- The same when the first four or the first eight bytes of the data are stored at once. -/
theorem named32 {p q : UInt64} {v : UInt32} {f : Unit → SolanaM Unit} (o : v.toUInt16.toUInt8 = op) (e : p + q = b + d)
    (l : d.toNat + 4 ≤ n) (w : n ≤ 2 ^ 64) (k : ∀ a t, Named b n d op s0 t → Only Q (f a) t) :
    Open b n s0 s → Only Q (storeU32 p q v >>= f) s := fun h => only_bind ((quiet _ _).only _) fun a t z => by
  refine k a t ⟨fun i j => ((off32 (D := Past n) e (by omega) fun i j => .inr (Nat.le_trans l j)).keeps _ _ _ z i j).trans (h i j), ?_⟩
  simp only [storeU32, rawStoreU32, SvmStep.ok.injEq, true_and] at z
  rw [← z, e, low32, o]

theorem named64 {p q v : UInt64} {f : Unit → SolanaM Unit} (o : v.toUInt32.toUInt16.toUInt8 = op) (e : p + q = b + d)
    (l : d.toNat + 8 ≤ n) (w : n ≤ 2 ^ 64) (k : ∀ a t, Named b n d op s0 t → Only Q (f a) t) :
    Open b n s0 s → Only Q (storeU64 p q v >>= f) s := fun h => only_bind ((quiet _ _).only _) fun a t z => by
  refine k a t ⟨fun i j => ((off64 (D := Past n) e (by omega) fun i j => .inr (Nat.le_trans l j)).keeps _ _ _ z i j).trans (h i j), ?_⟩
  rw [store64_ok.mp z, e, low64, o]

theorem behind {m : SolanaM α} {f : α → SolanaM Unit} [Silent m] (x : Off b (Order n d) m)
    (k : ∀ a t, Named b n d op s0 t → Only Q (f a) t) : Named b n d op s0 s → Only Q (m >>= f) s := fun h =>
  only_bind ((quiet _ _).only _) fun a t e => k a t ⟨fun i l => (x.keeps _ _ _ e i (.inl l)).trans (h.1 i l),
    (x.keeps _ _ _ e d (.inr rfl)).trans h.2⟩

theorem written {p list m len : UInt64} {f : Unit → SolanaM Unit} (l : 40 ≤ d.toNat) (l' : d.toNat < n) (some : len ≠ 0)
    (k : ∀ a t, Ready b n d p op s0 t → Only Q (f a) t) : Named b n d op s0 s → Only Q (CPI.writeInstruction b p list m (b + d) len >>= f) s :=
  fun h => only_bind ((quiet _ _).only _) fun a t e => by
    have w := d.toNat_lt
    have keep : Off b (Order n d) (CPI.writeInstruction b p list m (b + d) len) := by
      unfold CPI.writeInstruction
      have far {o : UInt64} (z : o.toNat + 8 ≤ 40) : ∀ k, Order n d k → k.toNat < o.toNat ∨ o.toNat + 8 ≤ k.toNat := fun k e => by
        rcases e with e | e
        · omega
        · subst e; omega
      refine .bind (off64 rfl (by decide) (far (by decide))) fun _ => .bind (off64 rfl (by decide) (far (by decide))) fun _ =>
        .bind (off64 rfl (by decide) (far (by decide))) fun _ => .bind (off64 rfl (by decide) (far (by decide))) fun _ =>
        off64 rfl (by decide) (far (by decide))
    refine k a t ⟨?_, ?_, ?_, fun i j => (keep.keeps _ _ _ e i (.inl j)).trans (h.1 i j), (keep.keeps _ _ _ e d (.inr rfl)).trans h.2⟩ <;> steps [CPI.writeInstruction] at e <;> subst e
    · have other {r : SvmState} {o v : UInt64} (z : 8 ≤ o.toNat) (z' : o.toNat ≤ 32) : (r.writeU64 (b + o) v).readU64 b = r.readU64 b := by
        have q := get_other (b := b) (i := 0) (r := r) (v := v) (o := o) (by simpa using z) (by omega)
        rwa [UInt64.add_zero] at q
      rw [other (by decide) (by decide), other (by decide) (by decide), other (by decide) (by decide), other (by decide) (by decide),
        SvmState.readU64_writeU64_same]
    · rw [get_other (by decide) (by decide), SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_same]; exact some

theorem after {m : SolanaM α} {f : α → SolanaM Unit} [Silent m] (x : Off b (Words n d) m)
    (k : ∀ a t, Ready b n d key op s0 t → Only Q (f a) t) : Ready b n d key op s0 s → Only Q (m >>= f) s := fun h =>
  only_bind ((quiet _ _).only _) fun a t e => by
    have word (o : UInt64) (l : o.toNat + 8 ≤ 40) : t.readU64 (b + o) = s.readU64 (b + o) := get_same fun j i => by
      rw [UInt64.add_assoc]; exact x.keeps _ _ _ e _ (.inr (by rw [UInt64.toNat_add]; omega))
    have w0 := word 0 (by decide)
    rw [UInt64.add_zero] at w0
    exact k a t ⟨w0.trans h.1, (word 24 (by decide)).trans h.2.1, (word 32 (by decide)).symm ▸ h.2.2.1,
      fun i j => (x.keeps _ _ _ e i (.inl (.inl j))).trans (h.2.2.2.1 i j), (x.keeps _ _ _ e d (.inl (.inr rfl))).trans h.2.2.2.2⟩

/-- **The call runs the same if every call outside `Q` is refused**, where `Q` has every call that names the program of the
    instruction and has data that are not empty and begin with the byte written. -/
theorem called {infos c seeds k : UInt64} (to : ∀ m i, (∀ x, Past n x → m (b + x) = s0.mem (b + x)) → i.progKeyPtr = key →
    First op m i → Q m i) : Ready b n d key op s0 s →
    Only Q (sysInvokeSignedC b infos c seeds k >>= fun rc => SolanaM.require (rc == 0) rc) s := fun h =>
  only_bind (only_call (to _ _ h.2.2.2.1 h.1 ⟨h.2.2.1, by
    change s.mem (s.readU64 (b + 24)) = op
    rw [h.2.1]; exact h.2.2.2.2⟩)) fun _ _ _ => (quiet _ _).only _

/-- `m` has the bytes of `s` above the stack in use, if the stack has room for the `n` bytes of the block. -/
def Above (n : Nat) (s : SvmState) (m : UInt64 → UInt8) : Prop :=
  n ≤ s.stackSp.toNat → ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → m x = s.mem x

/-- A block is taken from the stack. -/
theorem taken {n : UInt64} {f : UInt64 → SolanaM Unit} (al : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n)
    (k : ∀ b t, (∀ m : UInt64 → UInt8, (∀ x, Past n.toNat x → m (b + x) = t.mem (b + x)) → Above n.toNat s m) →
      Open b n.toNat t t → Only Q (f b) t) : Only Q (stackAlloc n >>= f) s :=
  only_bind ((quiet _ _).only _) fun b t h => k b t (fun m e room x l => by
    obtain ⟨e1, -, us⟩ := alloc_ok h al room
    have z : (x - b).toNat = x.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have q := e (x - b) (show n.toNat ≤ (x - b).toNat by omega)
    rw [show b + (x - b) = x from by rw [UInt64.add_comm, UInt64.sub_add_cancel]] at q
    exact q.trans (us.mem x l)) fun _ _ => rfl

/-- The key of the program is taken from the list of accounts. -/
theorem keyed {k : Nat} {r : SvmState} {arr j : UInt64} {f : UInt64 → SolanaM Unit}
    (up : ∀ m : UInt64 → UInt8, (∀ x, Past n x → m (b + x) = s0.mem (b + x)) → Above k r m)
    (to : ∀ (u m : UInt64 → UInt8) (i : CpiInvocation), Above k r u → Above k r m → i.progKeyPtr = memReadU64 u (arr + 8 * j) + 8 →
      First op m i → Q m i)
    (g : ∀ t key, (∀ (m : UInt64 → UInt8) (i : CpiInvocation), (∀ x, Past n x → m (b + x) = s0.mem (b + x)) → i.progKeyPtr = key →
      First op m i → Q m i) → Named b n d op s0 t → Only Q (f key) t) :
    Named b n d op s0 s → Only Q (keyAt arr j >>= f) s := fun h =>
  only_bind ((quiet _ _).only _) fun a t e => by
    obtain ⟨v, u, h1, h2⟩ := bind_ok.mp e
    obtain ⟨rfl, rfl⟩ := load64_ok.mp h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
    exact g _ _ (fun m i a => to _ m i (up _ h.1) (up m a)) h

theorem Off.listed {D : UInt64 → Prop} {a i : UInt64} : Off b D (keyAt a i) := by
  unfold keyAt; exact .bind (.read _) fun _ => .read _

end

/-! ### What each function sends

In each statement `to` is what is to be shown of the call, from the program that it names and from the first byte of its data. The
memory `m` in which the call is made, and the one in which the list of accounts was read, are those of the start above the stack in
use (`Above`). -/

/-- The steps up to the key of the program, or up to the call. The data begin at the place `d`. -/
macro "walk " d:term:max : tactic => `(tactic| repeat (first
  | ((with_reducible refine named (d := $d) ?_ ?_ ?_ ?_); place; decide; decide; intro _ _)
  | ((with_reducible refine named64 (d := $d) rfl ?_ ?_ ?_ ?_); place; decide; decide; intro _ _)
  | ((with_reducible refine named32 (d := $d) rfl ?_ ?_ ?_ ?_); place; decide; decide; intro _ _)
  | ((with_reducible refine before ?_ ?_); (· off); intro _ _)
  | ((with_reducible refine written (d := $d) ?_ ?_ ?_ ?_); decide; decide; decide; intro _ _)
  | ((with_reducible refine behind ?_ ?_); (· off); intro _ _)
  | ((with_reducible refine after ?_ ?_); (· off); intro _ _)
  | ((with_reducible refine after Off.listed ?_); intro _ _)))

section
variable {Q : Calls} {s : SvmState}

/-- What a call to the program at position `j` of the list `arr` is told from. -/
abbrev Sends (Q : Calls) (s : SvmState) (n : Nat) (arr j : UInt64) (op : UInt8) : Prop :=
  ∀ (u m : UInt64 → UInt8) (i : CpiInvocation), Above n s u → Above n s m → i.progKeyPtr = memReadU64 u (arr + 8 * j) + 8 →
    First op m i → Q m i

/-- The same for a program that the function is given. -/
abbrev SendsTo (Q : Calls) (s : SvmState) (n : Nat) (program : UInt64) (op : UInt8) : Prop :=
  ∀ (m : UInt64 → UInt8) (i : CpiInvocation), Above n s m → i.progKeyPtr = program + 8 → First op m i → Q m i

theorem handover_sends {ctx arr : UInt64} (to : Sends Q s 1320 arr 23 30) : Only Q (callHandover ctx arr) s := by
  unfold callHandover poolSigner poolSeeds
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 1120
  refine keyed (j := 23) up to fun _ _ z => ?_
  walk 1120
  exact called z

theorem init_adapter_sends {ctx arr : UInt64} (to : Sends Q s 800 arr 5 0) : Only Q (callInitAdapter ctx arr) s := by
  unfold callInitAdapter numberedSeeds dataAt
  simp only [bind_assoc, pure_bind]
  refine taken (by decide) fun b t up => ?_
  walk 400
  refine keyed (j := 5) up to fun _ _ z => ?_
  walk 400
  exact called z

theorem record_sends {arr : UInt64} (to : Sends Q s 256 arr 5 2) : Only Q (callRecord arr) s := by
  unfold callRecord
  refine taken (by decide) fun b t up => ?_
  walk 192
  refine keyed (j := 5) up to fun _ _ z => ?_
  walk 192
  exact called z

theorem crank_sends {arr : UInt64} (to : Sends Q s 512 arr 5 1) : Only Q (callCrank arr) s := by
  unfold callCrank
  refine taken (by decide) fun b t up => ?_
  walk 336
  refine keyed (j := 5) up to fun _ _ z => ?_
  walk 336
  exact called z

/-- The part of `refreshIfStale` that calls the price adapter for the account `market`. -/
def newRound (arr market : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 512
  entry (buf + 40) (buf + 104) (← acc arr 2) 0 0
  entry (buf + 56) (buf + 160) market 1 0
  entry (buf + 72) (buf + 216) (← acc arr 4) 0 0
  entry (buf + 88) (buf + 272) (← acc arr 1) 0 0
  storeU8 buf 336 1
  writeInstruction buf (← keyAt arr 3) (buf + 40) 4 (buf + 336) 1
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc

theorem new_round_sends {arr market : UInt64} (to : Sends Q s 512 arr 3 1) : Only Q (newRound arr market) s := by
  unfold newRound
  refine taken (by decide) fun b t up => ?_
  walk 336
  refine keyed (j := 3) up to fun _ _ z => ?_
  walk 336
  exact called z

theorem init_portfolio_sends {ctx arr : UInt64} (to : Sends Q s 744 arr 4 5) : Only Q (callInitPortfolio ctx arr) s := by
  unfold callInitPortfolio poolSigner poolSeeds ownedSigner
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 256
  refine keyed (j := 4) up to fun _ _ z => ?_
  walk 256
  exact called z

theorem bind_matcher_sends {ctx arr : UInt64} (to : Sends Q s 448 arr 4 22) : Only Q (callBindMatcher ctx arr) s := by
  unfold callBindMatcher poolSigner poolSeeds
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 256
  refine keyed (j := 4) up to fun _ _ z => ?_
  walk 256
  exact called z

theorem close_receiver_sends {ctx arr : UInt64} (to : Sends Q s 448 arr 3 9) : Only Q (closeReceiver ctx arr) s := by
  unfold closeReceiver poolSigner poolSeeds
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 256
  refine keyed (j := 3) up to fun _ _ z => ?_
  walk 256
  exact called z

theorem init_matcher_sends {ctx arr values : UInt64} (to : Sends Q s 672 arr 6 0) : Only Q (callInitMatcher ctx arr values) s := by
  unfold callInitMatcher matcherSeeds dataAt
  simp only [bind_assoc, pure_bind]
  refine taken (by decide) fun b t up => ?_
  walk 200
  refine behind Off.listed fun _ _ => ?_
  walk 200
  refine behind Off.listed fun _ _ => ?_
  walk 200
  refine keyed (j := 6) up to fun _ _ z => ?_
  walk 200
  exact called z

theorem create_market_sends {arr keys maxOi c : UInt64} (to : Sends Q s 736 arr 8 2) : Only Q (callCreateMarket arr keys maxOi c) s := by
  unfold callCreateMarket
  refine only_bind ((quiet _ _).only _) fun _ _ h => ?_
  obtain ⟨-, rfl⟩ := load64_ok.mp h
  refine only_bind ((quiet _ _).only _) fun _ _ h => ?_
  obtain ⟨-, rfl⟩ := load64_ok.mp h
  refine taken (by decide) fun b t up => ?_
  walk 328
  refine behind Off.listed fun _ _ => ?_
  walk 328
  refine keyed (j := 8) up to fun _ _ z => ?_
  walk 328
  exact called z

theorem collateral_sends {block tokens op amount : UInt64} (to : Sends Q s 776 block Blk.core op.toUInt8) : Only Q (moveCollateral block tokens op amount) s := by
  unfold moveCollateral collateralCall poolSigns
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 616
  refine keyed (j := Blk.core) up to fun _ _ z => ?_
  walk 616
  exact called z

theorem positioned_sends {block tokens amount : UInt64} (to : Sends Q s 776 block Blk.core 7) : Only Q (withdrawPositioned block tokens amount) s := by
  unfold withdrawPositioned collateralCall poolSigns
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 616
  refine keyed (j := Blk.core) up to fun _ _ z => ?_
  walk 616
  exact called z

theorem refresh_sends {block : UInt64} (to : Sends Q s 400 block Blk.core 10) : Only Q (callRefresh block) s := by
  unfold callRefresh
  refine taken (by decide) fun b t up => ?_
  walk 256
  refine keyed (j := Blk.core) up to fun _ _ z => ?_
  walk 256
  exact called z

theorem claim_resolved_sends {block place : UInt64} (to : Sends Q s 272 block Blk.core 17) : Only Q (claimResolved block place) s := by
  unfold claimResolved
  refine taken (by decide) fun b t up => ?_
  walk 256
  refine keyed (j := Blk.core) up to fun _ _ z => ?_
  walk 256
  exact called z

theorem claim_reward_sends {block amount : UInt64} (to : Sends Q s 776 block Blk.core 21) : Only Q (claimReward block amount) s := by
  unfold claimReward payoutCall
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 616
  refine keyed (j := Blk.core) up to fun _ _ z => ?_
  walk 616
  exact called z

theorem withdraw_buffer_sends {block amount : UInt64} (to : Sends Q s 776 block Blk.core 25) : Only Q (withdrawBuffer block amount) s := by
  unfold withdrawBuffer payoutCall poolSigns
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 616
  refine keyed (j := Blk.core) up to fun _ _ z => ?_
  walk 616
  exact called z

theorem shares_sends {block tokens op amount : UInt64} (to : Sends Q s 416 block Blk.token op.toUInt8) : Only Q (changeShares block tokens op amount) s := by
  unfold changeShares poolSigns
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  walk 256
  refine keyed (j := Blk.token) up to fun _ _ z => ?_
  walk 256
  exact called z

/-- A call to Core with the Curve's accounts `ctx`, whose list of accounts lies at `Ctx.list`. -/
theorem deposit_sends {ctx target source amount : UInt64} {op : UInt8}
    (to : ∀ (w : UInt64 → UInt8) (arr : UInt64), Above 744 s w → arr = memReadU64 w (ctx + Ctx.list) → Sends Q s 744 arr 4 op) :
    Only Q (callDeposit ctx target source op amount) s := by
  unfold callDeposit poolSigner poolSeeds
  simp only [bind_assoc]
  refine taken (by decide) fun b t up => ?_
  refine fun o => only_bind ((quiet _ _).only _) fun arr w h => ?_
  obtain ⟨e, q⟩ := load64_ok.mp h
  rw [q]
  have to := to t.mem arr (up _ fun _ _ => rfl) e
  revert o
  walk 544
  refine keyed (j := 4) up to fun _ _ z => ?_
  walk 544
  exact called z

theorem allocate_sends {system target size seeds : UInt64} (to : SendsTo Q s 128 system 8) : Only Q (allocateSigned system target size seeds) s := by
  unfold allocateSigned
  refine taken (by decide) fun b t up => ?_
  walk 112
  exact called fun m i a => to m i (up m a)

theorem assign_sends {system target owner seeds : UInt64} (to : SendsTo Q s 152 system 1) : Only Q (assignSigned system target owner seeds) s := by
  unfold assignSigned
  refine taken (by decide) fun b t up => ?_
  walk 112
  exact called fun m i a => to m i (up m a)

theorem system_transfer_sends {system source dest amount : UInt64} (to : SendsTo Q s 200 system 2) : Only Q (systemTransfer system source dest amount) s := by
  unfold systemTransfer
  simp only
  refine taken (by decide) fun b t up => ?_
  walk 184
  exact called fun m i a => to m i (up m a)

theorem initialize_sends {token account mint owner : UInt64} (to : SendsTo Q s 224 token 18) : Only Q (tokenInitializeAccount3 token account mint owner) s := by
  unfold tokenInitializeAccount3
  simp only
  refine taken (by decide) fun b t up => ?_
  walk 184
  exact called fun m i a => to m i (up m a)

theorem burn_sends {token account mint authority amount : UInt64} (to : SendsTo Q s 272 token 8) : Only Q (tokenBurn token account mint authority amount) s := by
  unfold tokenBurn
  simp only
  refine taken (by decide) fun b t up => ?_
  walk 256
  exact called fun m i a => to m i (up m a)

theorem transfer_signed_sends {token source dest pool args : UInt64} (to : SendsTo Q s 512 token 12) : Only Q (transferSigned token source dest pool args) s := by
  unfold transferSigned
  simp only
  refine taken (by decide) fun b t up => ?_
  walk 328
  exact called fun m i a => to m i (up m a)

/-- The library's transfer, whose body is private: the same steps. -/
def transferBody (token accounts amount : UInt64) (decimals : UInt8) (signers : Ptr) : SolanaM Unit := do
  let source ← loadU64 accounts 0
  let mint ← loadU64 accounts 8
  let dest ← loadU64 accounts 16
  let authority ← loadU64 accounts 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr token) metas 4 data 10
  let signersLen : UInt64 := if signers == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signers signersLen
  SolanaM.require (rc == 0) rc

theorem body_sends {token accounts amount signers : UInt64} {decimals : UInt8} (to : SendsTo Q s 344 token 12) :
    Only Q (transferBody token accounts amount decimals signers) s := by
  unfold transferBody
  iterate 4
    refine only_bind ((quiet _ _).only _) fun _ _ h => ?_
    obtain rfl := (load64_ok.mp h).2
  simp only
  refine taken (by decide) fun b t up => ?_
  walk 328
  exact called fun m i a => to m i (up m a)

theorem transfer_sends {token source mint dest authority amount : UInt64} {decimals : UInt8} (to : SendsTo Q s 376 token 12) :
    Only Q (tokenTransferChecked token source mint dest authority amount decimals) s := by
  unfold tokenTransferChecked
  refine only_bind ((quiet _ _).only _) fun b t al => only_bind ((quiet _ _).only _) fun _ _ h1 =>
    only_bind ((quiet _ _).only _) fun _ _ h2 => only_bind ((quiet _ _).only _) fun _ _ h3 =>
    only_bind ((quiet _ _).only _) fun _ u h4 => ?_
  refine body_sends (token := token) (accounts := b) (signers := 0) (s := u) fun m i a => to m i fun room x l => ?_
  have n32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨e1, e2, us⟩ := alloc_ok al (by decide) (by omega)
  have sp : u.stackSp = b := by rw [store64_ok.mp h4, store64_ok.mp h3, store64_ok.mp h2, store64_ok.mp h1]; exact e2
  have z : (x - b).toNat = x.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have past : Past 32 (x - b) := show 32 ≤ (x - b).toNat by omega
  have e : b + (x - b) = x := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
  have keep {o v : UInt64} {r w : SvmState} {y : Unit} (l : o.toNat + 8 ≤ 32) (h : storeU64 b o v r = .ok y w) : w.mem x = r.mem x := by
    have q := (off64 (b := b) (D := Past 32) rfl (by omega) fun k j => .inr (Nat.le_trans l j)).keeps _ _ _ h _ past
    rwa [e] at q
  rw [a (by rw [sp]; omega) x (by rw [sp]; omega), keep (by decide) h4, keep (by decide) h3, keep (by decide) h2, keep (by decide) h1]
  exact us.mem x l
end

end PerpUpG0004.CallSends
