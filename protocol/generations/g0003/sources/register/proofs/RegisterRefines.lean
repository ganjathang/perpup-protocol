/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A successful run of `reserveCurve` or `commitGraduation` is a step of the model in RegisterModel.lean, so TH-1, TH-2
  and TH-3 hold for the runs. The abstraction reads the accounts of the instruction; the rest of the model state is
  whatever a reachable state that agrees with them says.
-/
import PerpUpG0003.RegisterCommit
import PerpUpG0003.RegisterModel

namespace PerpUpG0003.RegisterRefines

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0003.Register PerpUpG0003.RegisterSteps
  PerpUpG0003.RegisterHandlers PerpUpG0003.RegisterCommit

/-! ### The abstraction -/

/-- The number a 32-byte value stands for in the model. -/
def keyNat (k : Pubkey) : Nat :=
  k.w0.toNat + 2 ^ 64 * (k.w1.toNat + 2 ^ 64 * (k.w2.toNat + 2 ^ 64 * k.w3.toNat))

/-- What the addresses of curves and markets were derived from. An address does not say it; this is the assumption that
    there is such a reading. -/
structure Names where
  curveOf : Pubkey → RegisterModel.CurveId
  marketEpoch : Pubkey → Nat

/-- The zero key marks an absent entry. -/
def entry {α : Type} (f : Pubkey → α) (k : Pubkey) : Option α := if k = Pubkey.zero then none else some (f k)

/-- The model's mint of the instruction data. -/
def mintOf (s : SvmState) (data : UInt64) : RegisterModel.Mint := keyNat (readPubkey s (data + 1))

/-- The mint slot that the account at `a` holds, if it holds one. -/
def slotOf (n : Names) (s : SvmState) (a : UInt64) : Option RegisterModel.Slot :=
  if s.readU64 (a + 88) = slotMagic then
    some { lastEpoch := (s.readU16 (a + 98)).toNat, funding := entry n.curveOf (readPubkey s (a + 136)),
           lastInstance := entry n.marketEpoch (readPubkey s (a + 168)), recommended := entry n.marketEpoch (readPubkey s (a + 200)),
           lastReleaseSeq := (s.readU64 (a + 232)).toNat, committed := (s.readU32 (a + 100)).toNat }
  else none

def bindingsAt (s : SvmState) (market aux pool shareMint evidence unitId : UInt64) : RegisterModel.Bindings :=
  { market := keyNat (readPubkey s market), aux := keyNat (readPubkey s aux), pool := keyNat (readPubkey s pool),
    shareMint := keyNat (readPubkey s shareMint), evidence := keyNat (readPubkey s evidence), unitId := (s.readU64 unitId).toNat }

/-- The market record that the account at `a` holds, if it holds one. -/
def marketOf (n : Names) (s : SvmState) (a : UInt64) : Option RegisterModel.Market :=
  if s.readU64 (a + 88) = marketMagic then
    some { curve := n.curveOf (readPubkey s (a + 328)), releaseSeq := (s.readU64 (a + 360)).toNat,
           bindings := bindingsAt s (a + 168) (a + 200) (a + 232) (a + 264) (a + 296) (a + 384),
           committedAt := (s.readU64 (a + 368)).toNat, resolved := s.readU8 (a + 97) == 1 }
  else none

/-- The data of an account that does not exist yet reads as zero: what the loader puts there. -/
def Blank (s : SvmState) (a : UInt64) (len : Nat) : Prop :=
  ∀ x : UInt64, a.toNat + 88 ≤ x.toNat → x.toNat < a.toNat + 88 + len → s.mem x = 0

/-! ### Reading blank data -/

section
variable {s : SvmState} {a : UInt64} {len : Nat}

theorem blank_byte (b : Blank s a len) (am : Account a) {o : UInt64} (l : 88 ≤ o.toNat) (h : o.toNat < 88 + len) (small : o.toNat ≤ 600) :
    s.readU8 (a + o) = 0 := by
  have e := field_at (o := o) am (by omega)
  exact b _ (by omega) (by omega)

theorem blank_half (b : Blank s a len) (am : Account a) {o : UInt64} (l : 88 ≤ o.toNat) (h : o.toNat + 2 ≤ 88 + len) (small : o.toNat ≤ 600) :
    s.readU16 (a + o) = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have := am.2
  have e := field_at (o := o) am (by omega)
  have e1 : (a + o + 1).toNat = a.toNat + o.toNat + 1 := by
    have n : (1 : UInt64).toNat = 1 := rfl
    rw [plus (by omega), e, n]
  have z (p : UInt64) (h1 : a.toNat + 88 ≤ p.toNat) (h2 : p.toNat < a.toNat + 88 + len) : s.mem p = 0 := b p h1 h2
  simp only [SvmState.readU16, z (a + o) (by omega) (by omega), z (a + o + 1) (by omega) (by omega)]
  rfl

theorem blank_word32 (b : Blank s a len) (am : Account a) {o : UInt64} (l : 88 ≤ o.toNat) (h : o.toNat + 4 ≤ 88 + len) (small : o.toNat ≤ 600) :
    s.readU32 (a + o) = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have := am.2
  have e := field_at (o := o) am (by omega)
  have at' (k : UInt64) (lk : k.toNat ≤ 8) : (a + o + k).toNat = a.toNat + o.toNat + k.toNat := by
    rw [plus (by omega), e]
  have e1 := at' 1 (by decide); have e2 := at' 2 (by decide); have e3 := at' 3 (by decide)
  have n1 : (1 : UInt64).toNat = 1 := rfl
  have n2 : (2 : UInt64).toNat = 2 := rfl
  have n3 : (3 : UInt64).toNat = 3 := rfl
  have z (p : UInt64) (h1 : a.toNat + 88 ≤ p.toNat) (h2 : p.toNat < a.toNat + 88 + len) : s.mem p = 0 := b p h1 h2
  simp only [SvmState.readU32, z (a + o) (by omega) (by omega), z (a + o + 1) (by omega) (by omega),
    z (a + o + 2) (by omega) (by omega), z (a + o + 3) (by omega) (by omega)]
  rfl

theorem blank_word (b : Blank s a len) (am : Account a) {o : UInt64} (l : 88 ≤ o.toNat) (h : o.toNat + 8 ≤ 88 + len) (small : o.toNat ≤ 560) :
    s.readU64 (a + o) = 0 := by
  have n4 : (4 : UInt64).toNat = 4 := rfl
  have add : (o + 4).toNat = o.toNat + 4 := plus (by omega)
  have low : s.readU32 (a + o) = 0 := blank_word32 b am l (by omega) (by omega)
  have high : s.readU32 (a + o + 4) = 0 := by
    rw [UInt64.add_assoc]; exact blank_word32 b am (o := o + 4) (by omega) (by omega) (by omega)
  simp only [SvmState.readU64, low, high]
  rfl

theorem blank_key (b : Blank s a len) (am : Account a) {o : UInt64} (l : 88 ≤ o.toNat) (h : o.toNat + 32 ≤ 88 + len) (small : o.toNat ≤ 500) :
    readPubkey s (a + o) = Pubkey.zero := by
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have add (k : UInt64) (lk : k.toNat ≤ 24) : (o + k).toNat = o.toNat + k.toNat := plus (by omega)
  have z (p : UInt64) (h1 : 88 ≤ p.toNat) (h2 : p.toNat + 8 ≤ 88 + len) (h3 : p.toNat ≤ 560) : s.readU64 (a + p) = 0 :=
    blank_word b am h1 h2 h3
  have a8 := add 8 (by decide); have a16 := add 16 (by decide); have a24 := add 24 (by decide)
  simp only [readPubkey, UInt64.add_assoc, z o l (by omega) (by omega), z (o + 8) (by omega) (by omega) (by omega),
    z (o + 16) (by omega) (by omega) (by omega), z (o + 24) (by omega) (by omega) (by omega)]
  rfl
end

theorem next_toNat16 {a b : UInt16} (l : a < 65535) (h : b = a + 1) : b.toNat = a.toNat + 1 := by
  have l' : a.toNat < 65535 := by simpa [UInt16.lt_iff_toNat_lt] using l
  rw [h, UInt16.toNat_add]
  have : (1 : UInt16).toNat = 1 := rfl
  omega

theorem next_toNat32 {a : UInt32} (l : a ≠ 0xffffffff) : (a + 1).toNat = a.toNat + 1 ∧ a.toNat < 4294967295 := by
  have l' : a.toNat ≠ 4294967295 := fun h => l (UInt32.toNat_inj.mp h)
  have := a.toNat_lt
  refine ⟨?_, by omega⟩
  rw [UInt32.toNat_add]
  have : (1 : UInt32).toNat = 1 := rfl
  omega

/-! ### ReserveCurve -/

/-- The model state `σ` says of the accounts of a `reserveCurve` what they hold. -/
structure ReserveAgrees (n : Names) (σ : RegisterModel.State) (s : SvmState) (arr data program : UInt64) : Prop where
  head : σ.head = (s.readU64 (Acc s arr 2 + 208)).toNat
  /-- The config of the program: a platform with a head key has a head version. -/
  headed : readPubkey s (Acc s arr 2 + 176) ≠ Pubkey.zero → s.readU64 (Acc s arr 2 + 208) ≠ 0
  slot : σ.slot (mintOf s data) = slotOf n s (Acc s arr 3)
  signer : n.curveOf (readPubkey s (Acc s arr 0 + 8)) = (mintOf s data, (s.readU16 (data + 33)).toNat)
  signerKey : readPubkey s (Acc s arr 0 + 8) ≠ Pubkey.zero
  /-- A slot account that does not exist reads as zero. -/
  blank : Absent s (Acc s arr 3) → Blank s (Acc s arr 3) 160
  /-- If account 5 is the last market of the slot, the model has its record. -/
  lastKey : IsRecord s (Acc s arr 5) program marketSize marketMagic → readPubkey s (Acc s arr 5 + 8) ≠ Pubkey.zero
  last : IsRecord s (Acc s arr 5) program marketSize marketMagic →
    σ.market (mintOf s data) (n.marketEpoch (readPubkey s (Acc s arr 5 + 8))) = marketOf n s (Acc s arr 5)

/-- The release that the funding curve is bound to, as the Register reads it for an overtaken curve. -/
def boundOf (s : SvmState) (arr : UInt64) : Nat :=
  if readPubkey s (Acc s arr 3 + 136) = Pubkey.zero then 0 else (s.readU64 (Acc s arr 5 + 584)).toNat

/-- **A successful `reserveCurve` is the model's `reserveCurve`**, and the slot account afterwards holds the model's
    slot. -/
theorem reserveCurve_refines {n : Names} {σ : RegisterModel.State} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : reserveCurve arr data program s = .ok u t) (e : Given s arr data program 6 44) (deep : 8192 ≤ s.stackSp.toNat)
    (apart : Acc s arr 0 ≠ Acc s arr 3) (leaves : Absent s (Acc s arr 3) → SystemLeaves s (Acc s arr 1) (Acc s arr 3))
    (reach : RegisterModel.Reachable σ) (g : ReserveAgrees n σ s arr data program) :
    ∃ σ', RegisterModel.step σ (.reserveCurve (mintOf s data, (s.readU16 (data + 33)).toNat) (mintOf s data)
        (s.readU16 (data + 33)).toNat (boundOf s arr)) = some σ' ∧ σ'.slot (mintOf s data) = slotOf n t (Acc s arr 3) := by
  have r := reserveCurve_writes h e deep apart leaves
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a3 := account_of e 3 (by decide)
  have s1' := a3.1; have s2' := a3.2
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have head0 : σ.head ≠ 0 := by
    rw [g.head]; intro z; exact g.headed r.headed (UInt64.toNat_inj.mp z)
  have funded : entry n.curveOf (readPubkey t (Acc s arr 3 + 136)) = some (mintOf s data, (s.readU16 (data + 33)).toNat) := by
    unfold entry
    rw [r.funding, ite_eq_right g.signerKey, g.signer]
  have epoch : (t.readU16 (Acc s arr 3 + 98)).toNat = (s.readU16 (data + 33)).toNat := by rw [r.epoch]
  -- Fields of the slot account that neither path writes.
  have untouched {A : Nat → Prop} (m : Moved s.stackSp.toNat 2000 A s t)
      (free : ∀ x, (Acc s arr 3).toNat + 100 ≤ x → x < (Acc s arr 3).toNat + 104 ∨ (Acc s arr 3).toNat + 168 ≤ x →
        x < (Acc s arr 3).toNat + 240 → ¬ A x) :
      t.readU32 (Acc s arr 3 + 100) = s.readU32 (Acc s arr 3 + 100) ∧ readPubkey t (Acc s arr 3 + 168) = readPubkey s (Acc s arr 3 + 168) ∧
        readPubkey t (Acc s arr 3 + 200) = readPubkey s (Acc s arr 3 + 200) ∧ t.readU64 (Acc s arr 3 + 232) = s.readU64 (Acc s arr 3 + 232) := by
    have f100 := field_at (o := 100) a3 (by decide)
    have f168 := field_at (o := 168) a3 (by decide)
    have f200 := field_at (o := 200) a3 (by decide)
    have f232 := field_at (o := 232) a3 (by decide)
    have n100 : (100 : UInt64).toNat = 100 := rfl
    have n168 : (168 : UInt64).toNat = 168 := rfl
    have n200 : (200 : UInt64).toNat = 200 := rfl
    have n232 : (232 : UInt64).toNat = 232 := rfl
    exact ⟨m.r32 (by omega) (by omega) (fun x a b => free x (by omega) (Or.inl (by omega)) (by omega)),
      m.key (by omega) (by omega) (fun x a b => free x (by omega) (Or.inr (by omega)) (by omega)),
      m.key (by omega) (by omega) (fun x a b => free x (by omega) (Or.inr (by omega)) (by omega)),
      m.r64 (by omega) (by omega) (fun x a b => free x (by omega) (Or.inr (by omega)) (by omega))⟩
  unfold RegisterModel.step
  simp only
  rw [ite_eq_right (by intro c; rcases c with c | c; exact head0 c; exact c rfl)]
  rcases r.path with ⟨gone, zero, -, magic, -, -, m⟩ | ⟨-, succ, m⟩
  · have b := g.blank gone
    have none : σ.slot (mintOf s data) = Option.none := by
      rw [g.slot]; unfold slotOf
      rw [blank_word (o := 88) b a3 (by decide) (by decide) (by decide)]
      exact ite_eq_right (by decide)
    have e0 : (s.readU16 (data + 33)).toNat = 0 := by rw [zero]; rfl
    rw [none]
    simp only [e0, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have keep := untouched m (fun x a c d z => by
      have z' : (In (Acc s arr 3) 88 9 x ∨ In (Acc s arr 3) 104 32 x ∨ Header (Acc s arr 1).toNat (Acc s arr 3).toNat x) ∨
          RecordSet (Acc s arr 3) x := by
        rcases z with (z | z | z | ⟨-, y, ey, ny⟩) | z
        · exact Or.inl (Or.inl z)
        · exact Or.inl (Or.inr (Or.inl z))
        · exact Or.inl (Or.inr (Or.inr z))
        · have f := a3.2
          exact absurd (b y (by omega) (by omega)) ny
        · exact Or.inr z
      clear z
      unfold RecordSet In Header at z'
      have a1 := account_of e 1 (by decide)
      have p := e.input.apart 1 3 (by decide) (by decide)
      rcases p with p | p
      · have p' : Acc s arr 1 = Acc s arr 3 := p
        rw [p'] at z'; omega
      · simp only [extent] at p
        have p' : (Acc s arr 1).toNat + 10328 ≤ (Acc s arr 3).toNat ∨ (Acc s arr 3).toNat + 10328 ≤ (Acc s arr 1).toNat := p
        omega)
    have after : slotOf n t (Acc s arr 3) = some { RegisterModel.newSlot with lastEpoch := 0, funding := some (mintOf s data, 0) } := by
      unfold slotOf
      rw [ite_eq_left magic, epoch, funded, e0, keep.1, keep.2.1, keep.2.2.1, keep.2.2.2,
        blank_word32 (o := 100) b a3 (by decide) (by decide) (by decide), blank_key (o := 168) b a3 (by decide) (by decide) (by decide),
        blank_key (o := 200) b a3 (by decide) (by decide) (by decide), blank_word (o := 232) b a3 (by decide) (by decide) (by decide)]
      rfl
    rw [after]
    simp [RegisterModel.reserved, RegisterModel.upd, RegisterModel.newSlot]
  · have magic : s.readU64 (Acc s arr 3 + 88) = slotMagic := succ.record.2.2
    have some_ : σ.slot (mintOf s data) = some
        { lastEpoch := (s.readU16 (Acc s arr 3 + 98)).toNat, funding := entry n.curveOf (readPubkey s (Acc s arr 3 + 136)),
          lastInstance := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 168)),
          recommended := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 200)),
          lastReleaseSeq := (s.readU64 (Acc s arr 3 + 232)).toNat, committed := (s.readU32 (Acc s arr 3 + 100)).toNat } := by
      rw [g.slot]; exact ite_eq_left magic
    have room : (s.readU16 (Acc s arr 3 + 98)).toNat < 65535 := by simpa [UInt16.lt_iff_toNat_lt] using succ.room
    have next : (s.readU16 (data + 33)).toNat = (s.readU16 (Acc s arr 3 + 98)).toNat + 1 := next_toNat16 succ.room succ.next
    have path : (entry n.curveOf (readPubkey s (Acc s arr 3 + 136)) = Option.none ∧
        RegisterModel.lastMarketDone σ (mintOf s data)
          { lastEpoch := (s.readU16 (Acc s arr 3 + 98)).toNat, funding := entry n.curveOf (readPubkey s (Acc s arr 3 + 136)),
            lastInstance := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 168)),
            recommended := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 200)),
            lastReleaseSeq := (s.readU64 (Acc s arr 3 + 232)).toNat, committed := (s.readU32 (Acc s arr 3 + 100)).toNat } = true) ∨
        RegisterModel.overtaken σ (mintOf s data)
          { lastEpoch := (s.readU16 (Acc s arr 3 + 98)).toNat, funding := entry n.curveOf (readPubkey s (Acc s arr 3 + 136)),
            lastInstance := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 168)),
            recommended := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 200)),
            lastReleaseSeq := (s.readU64 (Acc s arr 3 + 232)).toNat, committed := (s.readU32 (Acc s arr 3 + 100)).toNat }
          (boundOf s arr) := by
      by_cases z : readPubkey s (Acc s arr 3 + 136) = Pubkey.zero
      · refine Or.inl ⟨ite_eq_left z, ?_⟩
        have f := succ.free z
        have nz : readPubkey s (Acc s arr 3 + 168) ≠ Pubkey.zero := by rw [← f.named]; exact g.lastKey f.record
        have li : entry n.marketEpoch (readPubkey s (Acc s arr 3 + 168)) =
            some (n.marketEpoch (readPubkey s (Acc s arr 5 + 8))) := by
          unfold entry; rw [ite_eq_right nz, f.named]
        unfold RegisterModel.lastMarketDone
        simp only [li, g.last f.record, marketOf, ite_eq_left f.record.2.2]
        rw [Bool.or_eq_true]
        rcases f.done with d | d
        · exact Or.inl (by rw [d]; rfl)
        · refine Or.inr (decide_eq_true ?_)
          rw [g.head]; simpa [UInt64.lt_iff_toNat_lt] using d
      · have f := succ.held z
        have fund : entry n.curveOf (readPubkey s (Acc s arr 3 + 136)) =
            some (n.curveOf (readPubkey s (Acc s arr 3 + 136))) := ite_eq_right z
        have holder := (((RegisterModel.reachable_inv reach).2 (mintOf s data)).of_slot some_).holder
        rw [fund] at holder
        have b : boundOf s arr = (s.readU64 (Acc s arr 5 + 584)).toNat := ite_eq_right z
        refine Or.inr ⟨?_, ?_, ?_⟩
        · show entry n.curveOf (readPubkey s (Acc s arr 3 + 136)) = some (mintOf s data, (s.readU16 (Acc s arr 3 + 98)).toNat)
          rw [fund]
          rcases holder with c | c
          · cases c
          · exact c
        · rw [b]
          refine Nat.pos_of_ne_zero (fun c => f.bound (UInt64.toNat_inj.mp c))
        · rw [b, g.head]; simpa [UInt64.lt_iff_toNat_lt] using f.older
    rw [some_]
    simp only
    rw [ite_eq_left ⟨(show _ < RegisterModel.maxEpoch from room), next, path⟩]
    refine ⟨_, rfl, ?_⟩
    have keep := untouched m (fun x a c d z => by unfold RecordSet In at z; omega)
    have f88 := field_at (o := 88) a3 (by decide)
    have n88 : (88 : UInt64).toNat = 88 := rfl
    have magic' : t.readU64 (Acc s arr 3 + 88) = slotMagic :=
      (m.r64 (by omega) (by omega) (fun x a b z => by unfold RecordSet In at z; omega)).trans magic
    have after : slotOf n t (Acc s arr 3) = some
        { lastEpoch := (s.readU16 (data + 33)).toNat, funding := some (mintOf s data, (s.readU16 (data + 33)).toNat),
          lastInstance := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 168)),
          recommended := entry n.marketEpoch (readPubkey s (Acc s arr 3 + 200)),
          lastReleaseSeq := (s.readU64 (Acc s arr 3 + 232)).toNat, committed := (s.readU32 (Acc s arr 3 + 100)).toNat } := by
      unfold slotOf
      rw [ite_eq_left magic', epoch, funded, keep.1, keep.2.1, keep.2.2.1, keep.2.2.2]
    rw [after]
    simp [RegisterModel.reserved, RegisterModel.upd]

/-! ### CommitGraduation -/

/-- The model state `σ` says of the accounts of a `commitGraduation` what they hold. -/
structure CommitAgrees (n : Names) (σ : RegisterModel.State) (s : SvmState) (arr data : UInt64) : Prop where
  head : σ.head = (s.readU64 (Acc s arr 2 + 208)).toNat
  headed : readPubkey s (Acc s arr 2 + 176) ≠ Pubkey.zero → s.readU64 (Acc s arr 2 + 208) ≠ 0
  slot : σ.slot (mintOf s data) = slotOf n s (Acc s arr 4)
  release : s.readU8 (Acc s arr 3 + 113) = statusActivated →
    ∃ r, σ.release (s.readU64 (Acc s arr 3 + 96)).toNat = some r ∧ r.status = .activated
  market : σ.market (mintOf s data) (s.readU16 (data + 33)).toNat = marketOf n s (Acc s arr 5)
  signer : n.curveOf (readPubkey s (Acc s arr 0 + 8)) = (mintOf s data, (s.readU16 (data + 33)).toNat)
  signerKey : readPubkey s (Acc s arr 0 + 8) ≠ Pubkey.zero
  marketEpoch : n.marketEpoch (readPubkey s (Acc s arr 5 + 8)) = (s.readU16 (data + 33)).toNat
  marketKey : readPubkey s (Acc s arr 5 + 8) ≠ Pubkey.zero
  blank : Absent s (Acc s arr 5) → Blank s (Acc s arr 5) 320

/-- **A successful `commitGraduation` is the model's `commitGraduation`**, and the slot and market accounts afterwards
    hold the model's slot and record. -/
theorem commitGraduation_refines {n : Names} {σ : RegisterModel.State} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : commitGraduation arr data program s = .ok u t) (e : Given s arr data program 7 220) (deep : 8192 ≤ s.stackSp.toNat)
    (leaves : SystemLeaves s (Acc s arr 1) (Acc s arr 5)) (reach : RegisterModel.Reachable σ) (g : CommitAgrees n σ s arr data) :
    ∃ σ', RegisterModel.step σ (.commitGraduation (mintOf s data, (s.readU16 (data + 33)).toNat) (mintOf s data)
        (s.readU16 (data + 33)).toNat (s.readU64 (data + 36)).toNat
        (bindingsAt s (data + 52) (data + 84) (data + 116) (data + 148) (data + 180) (data + 44)) s.slot.toNat) = some σ' ∧
      σ'.slot (mintOf s data) = slotOf n t (Acc s arr 4) ∧
      σ'.market (mintOf s data) (s.readU16 (data + 33)).toNat = marketOf n t (Acc s arr 5) := by
  have c := commitGraduation_writes h e deep leaves
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := account_of e 1 (by decide)
  have a4 := account_of e 4 (by decide)
  have a5 := account_of e 5 (by decide)
  have s1' := a4.1; have s2' := a4.2; have m1' := a5.1; have m2' := a5.2
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have two := two_accounts e c.slot.2.1 c.absent
  simp only [extent] at two
  have payer : (Acc s arr 1).toNat = (Acc s arr 4).toNat ∨ (Acc s arr 1).toNat + 10328 ≤ (Acc s arr 4).toNat ∨
      (Acc s arr 4).toNat + 10328 ≤ (Acc s arr 1).toNat := by
    rcases e.input.apart 1 4 (by decide) (by decide) with p | p
    · exact Or.inl (congrArg UInt64.toNat p)
    · exact Or.inr p
  have head0 : σ.head ≠ 0 := by
    rw [g.head]; intro z; exact g.headed c.headed (UInt64.toNat_inj.mp z)
  obtain ⟨rel, hrel, ract⟩ := g.release c.activated
  rw [c.sequence] at hrel
  have some_ : σ.slot (mintOf s data) = some
      { lastEpoch := (s.readU16 (Acc s arr 4 + 98)).toNat, funding := entry n.curveOf (readPubkey s (Acc s arr 4 + 136)),
        lastInstance := entry n.marketEpoch (readPubkey s (Acc s arr 4 + 168)),
        recommended := entry n.marketEpoch (readPubkey s (Acc s arr 4 + 200)),
        lastReleaseSeq := (s.readU64 (Acc s arr 4 + 232)).toNat, committed := (s.readU32 (Acc s arr 4 + 100)).toNat } := by
    rw [g.slot]; exact ite_eq_left c.slot.2.2
  have blank := g.blank c.absent
  have unmade : σ.market (mintOf s data) (s.readU16 (data + 33)).toNat = none := by
    rw [g.market]; unfold marketOf
    rw [blank_word (o := 88) blank a5 (by decide) (by decide) (by decide)]
    exact ite_eq_right (by decide)
  have counter := next_toNat32 c.countRoom
  -- The resolved flag of the new record is not written: it is the zero the loader put there.
  have unresolved {A : Nat → Prop} (m : Moved s.stackSp.toNat 3000 A s t) (free : ¬ A (Acc s arr 5 + 97).toNat) :
      t.readU8 (Acc s arr 5 + 97) = 0 := by
    have f := field_at (o := 97) a5 (by decide)
    have n97 : (97 : UInt64).toNat = 97 := rfl
    rw [m.r8 (by omega) free]
    exact blank_byte (o := 97) blank a5 (by decide) (by decide) (by decide)
  have record : t.readU8 (Acc s arr 5 + 97) = 0 → marketOf n t (Acc s arr 5) = some
      { curve := (mintOf s data, (s.readU16 (data + 33)).toNat), releaseSeq := (s.readU64 (data + 36)).toNat,
        bindings := bindingsAt s (data + 52) (data + 84) (data + 116) (data + 148) (data + 180) (data + 44),
        committedAt := s.slot.toNat, resolved := false } := by
    intro z
    have w := c.record
    unfold marketOf bindingsAt
    rw [ite_eq_left w.magic, w.curve, g.signer, w.releaseSeq, w.marketKey, w.aux, w.pool, w.shareMint, w.evidence, w.unitId,
      w.committedSlot, z]
    rfl
  -- Fields of the slot account that neither path writes.
  have f88 := field_at (o := 88) a4 (by decide)
  have f98 := field_at (o := 98) a4 (by decide)
  have f136 := field_at (o := 136) a4 (by decide)
  have f168 := field_at (o := 168) a4 (by decide)
  have f200 := field_at (o := 200) a4 (by decide)
  have f232 := field_at (o := 232) a4 (by decide)
  have f97 := field_at (o := 97) a5 (by decide)
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have n97 : (97 : UInt64).toNat = 97 := rfl
  have n98 : (98 : UInt64).toNat = 98 := rfl
  have n136 : (136 : UInt64).toNat = 136 := rfl
  have n168 : (168 : UInt64).toNat = 168 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n232 : (232 : UInt64).toNat = 232 := rfl
  -- Nothing of the slot lies in what the creation of the market writes.
  have clear : ∀ x, (Acc s arr 4).toNat + 88 ≤ x → x < (Acc s arr 4).toNat + 248 → ¬ NewMarket s (Acc s arr 1) (Acc s arr 5) x := by
    intro x l u z
    unfold NewMarket FreshMarket Created MarketSet Dirty Header Data In at z
    rcases z with ((z | ⟨z, -⟩) | z) | z <;> omega
  have free97 : ¬ NewMarket s (Acc s arr 1) (Acc s arr 5) (Acc s arr 5 + 97).toNat := by
    intro z
    have p : (Acc s arr 1).toNat = (Acc s arr 5).toNat ∨ (Acc s arr 1).toNat + 10328 ≤ (Acc s arr 5).toNat ∨
        (Acc s arr 5).toNat + 10328 ≤ (Acc s arr 1).toNat := by
      rcases e.input.apart 1 5 (by decide) (by decide) with p | p
      · exact Or.inl (congrArg UInt64.toNat p)
      · exact Or.inr p
    rcases z with ((z | z) | z) | z
    · unfold Header at z; omega
    · have f := field_at (o := 97) a5 (by decide)
      have n97 : (97 : UInt64).toNat = 97 := rfl
      exact not_dirty (blank (Acc s arr 5 + 97) (by omega) (by omega)) z
    · unfold In at z; omega
    · unfold MarketSet In at z; omega
  unfold RegisterModel.step
  simp only
  rw [ite_eq_right (by intro q; rcases q with q | q; exact head0 q; exact q rfl), some_, hrel]
  simp only
  rw [ite_eq_left ⟨ract, unmade, (show _ < RegisterModel.maxU32 from counter.2)⟩]
  rcases c.path with ⟨held, epoch, -, cleared, last, seq, m⟩ | ⟨other, earlier, -, m⟩
  · have fund : entry n.curveOf (readPubkey s (Acc s arr 4 + 136)) = some (mintOf s data, (s.readU16 (data + 33)).toNat) := by
      unfold entry; rw [held, ite_eq_right g.signerKey, g.signer]
    have le : (s.readU16 (Acc s arr 4 + 98)).toNat = (s.readU16 (data + 33)).toNat := by rw [epoch]
    rw [ite_eq_left fund, ite_eq_left le]
    refine ⟨_, rfl, ?_, ?_⟩
    · have away : ∀ x, (Acc s arr 4).toNat + 88 ≤ x → x < (Acc s arr 4).toNat + 100 ∨ (Acc s arr 4).toNat + 200 ≤ x →
          x < (Acc s arr 4).toNat + 232 →
          ¬ (HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4) x ∨ In (Acc s arr 4) 100 4 x) := by
        intro x l q u z
        rcases z with (z | z | z) | z
        · exact clear x l (by omega) z
        all_goals (unfold In at z; omega)
      have magic : t.readU64 (Acc s arr 4 + 88) = slotMagic :=
        (m.r64 (by omega) (by omega) (fun x p q => away x (by omega) (Or.inl (by omega)) (by omega))).trans c.slot.2.2
      have last' : t.readU16 (Acc s arr 4 + 98) = s.readU16 (Acc s arr 4 + 98) :=
        m.r16 (by omega) (by omega) (fun x p q => away x (by omega) (Or.inl (by omega)) (by omega))
      have recommended : readPubkey t (Acc s arr 4 + 200) = readPubkey s (Acc s arr 4 + 200) :=
        m.key (by omega) (by omega) (fun x p q => away x (by omega) (Or.inr (by omega)) (by omega))
      have freed : entry n.curveOf (readPubkey t (Acc s arr 4 + 136)) = none := by
        unfold entry; exact ite_eq_left cleared
      have named : entry n.marketEpoch (readPubkey t (Acc s arr 4 + 168)) = some (s.readU16 (data + 33)).toNat := by
        unfold entry; rw [last, ite_eq_right g.marketKey, g.marketEpoch]
      unfold slotOf
      rw [ite_eq_left magic, last', freed, named, recommended, seq, c.counted, counter.1]
      simp [RegisterModel.upd]
    · have zero := unresolved m (fun z => by
        rcases z with (z | z | z) | z
        · exact free97 z
        all_goals (unfold In at z; omega))
      rw [record zero]
      simp [RegisterModel.upd2]
  · have fund : entry n.curveOf (readPubkey s (Acc s arr 4 + 136)) ≠ some (mintOf s data, (s.readU16 (data + 33)).toNat) := by
      intro q
      have holder := (((RegisterModel.reachable_inv reach).2 (mintOf s data)).of_slot some_).holder
      have lt : (s.readU16 (data + 33)).toNat < (s.readU16 (Acc s arr 4 + 98)).toNat := by
        simpa [UInt16.lt_iff_toNat_lt] using earlier
      rcases holder with k | k
      · simp only [q] at k; cases k
      · simp only [q, Option.some.injEq, Prod.mk.injEq] at k; omega
    have lt : (s.readU16 (data + 33)).toNat < (s.readU16 (Acc s arr 4 + 98)).toNat := by
      simpa [UInt16.lt_iff_toNat_lt] using earlier
    rw [ite_eq_right fund, ite_eq_left lt]
    refine ⟨_, rfl, ?_, ?_⟩
    · have away : ∀ x, (Acc s arr 4).toNat + 88 ≤ x → x < (Acc s arr 4).toNat + 100 ∨ (Acc s arr 4).toNat + 104 ≤ x →
          x < (Acc s arr 4).toNat + 240 →
          ¬ (NewMarket s (Acc s arr 1) (Acc s arr 5) x ∨ In (Acc s arr 4) 100 4 x) := by
        intro x l q u z
        rcases z with z | z
        · exact clear x l (by omega) z
        · unfold In at z; omega
      have magic : t.readU64 (Acc s arr 4 + 88) = slotMagic :=
        (m.r64 (by omega) (by omega) (fun x p q => away x (by omega) (Or.inl (by omega)) (by omega))).trans c.slot.2.2
      have last' : t.readU16 (Acc s arr 4 + 98) = s.readU16 (Acc s arr 4 + 98) :=
        m.r16 (by omega) (by omega) (fun x p q => away x (by omega) (Or.inl (by omega)) (by omega))
      have key (o : UInt64) (l : 104 ≤ o.toNat) (u : o.toNat ≤ 200) : readPubkey t (Acc s arr 4 + o) = readPubkey s (Acc s arr 4 + o) := by
        have f := field_at (o := o) a4 (by omega)
        exact m.key (by omega) (by omega) (fun x p q => away x (by omega) (Or.inr (by omega)) (by omega))
      have seq : t.readU64 (Acc s arr 4 + 232) = s.readU64 (Acc s arr 4 + 232) :=
        m.r64 (by omega) (by omega) (fun x p q => away x (by omega) (Or.inr (by omega)) (by omega))
      unfold slotOf
      rw [ite_eq_left magic, last', key 136 (by decide) (by decide), key 168 (by decide) (by decide), key 200 (by decide) (by decide),
        seq, c.counted, counter.1]
      simp [RegisterModel.upd]
    · have zero := unresolved m (fun z => by
        rcases z with z | z
        · exact free97 z
        · unfold In at z; omega)
      rw [record zero]
      simp [RegisterModel.upd2]

/-! ### TH-1, TH-2 and TH-3 for the handlers -/

/-- **TH-2, from the accounts alone.** A successful `reserveCurve` gives the slot epoch 0 if the slot did not exist and
    the next epoch otherwise, never above 65,535. -/
theorem th2_reserveCurve_next_epoch {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : reserveCurve arr data program s = .ok u t) (e : Given s arr data program 6 44) (deep : 8192 ≤ s.stackSp.toNat)
    (apart : Acc s arr 0 ≠ Acc s arr 3) (leaves : Absent s (Acc s arr 3) → SystemLeaves s (Acc s arr 1) (Acc s arr 3)) :
    (Absent s (Acc s arr 3) ∧ (t.readU16 (Acc s arr 3 + 98)).toNat = 0) ∨
      (¬ Absent s (Acc s arr 3) ∧ (t.readU16 (Acc s arr 3 + 98)).toNat = (s.readU16 (Acc s arr 3 + 98)).toNat + 1 ∧
        (t.readU16 (Acc s arr 3 + 98)).toNat ≤ 65535) := by
  have r := reserveCurve_writes h e deep apart leaves
  rcases r.path with ⟨gone, zero, -⟩ | ⟨there, succ, -⟩
  · exact Or.inl ⟨gone, by rw [r.epoch, zero]; rfl⟩
  · have next := next_toNat16 succ.room succ.next
    have room : (s.readU16 (Acc s arr 3 + 98)).toNat < 65535 := by simpa [UInt16.lt_iff_toNat_lt] using succ.room
    exact Or.inr ⟨there, by rw [r.epoch, next], by rw [r.epoch, next]; omega⟩

/-- **TH-1, TH-2 and TH-3 for `reserveCurve`.** After the run the curve that signed funds and its slot names it; the
    epochs of the mint were exactly the smaller ones and are now those up to this one; and no curve stopped funding. -/
theorem th123_reserveCurve {n : Names} {σ : RegisterModel.State} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : reserveCurve arr data program s = .ok u t) (e : Given s arr data program 6 44) (deep : 8192 ≤ s.stackSp.toNat)
    (apart : Acc s arr 0 ≠ Acc s arr 3) (leaves : Absent s (Acc s arr 3) → SystemLeaves s (Acc s arr 1) (Acc s arr 3))
    (reach : RegisterModel.Reachable σ) (g : ReserveAgrees n σ s arr data program) :
    ∃ σ', RegisterModel.Reachable σ' ∧ σ'.slot (mintOf s data) = slotOf n t (Acc s arr 3) ∧
      RegisterModel.Funding σ' (mintOf s data) (s.readU16 (data + 33)).toNat ∧
      (∀ e', RegisterModel.Funding σ' (mintOf s data) e' ↔ ∃ sl, slotOf n t (Acc s arr 3) = some sl ∧
        (sl.funding = some (mintOf s data, e') ∨ (e' < sl.lastEpoch ∧ σ'.market (mintOf s data) e' = none))) ∧
      (∀ e', σ.opened (mintOf s data) e' = true ↔ e' < (s.readU16 (data + 33)).toNat) ∧
      (∀ e', σ'.opened (mintOf s data) e' = true ↔ e' ≤ (s.readU16 (data + 33)).toNat) ∧
      (∀ m e', RegisterModel.Funding σ m e' → RegisterModel.Funding σ' m e') := by
  obtain ⟨σ', step, slot⟩ := reserveCurve_refines h e deep apart leaves reach g
  have reach' := RegisterModel.Reachable.next _ reach step
  have order := RegisterModel.th2_epochs_in_order reach step
  have names := RegisterModel.th1_slot_names_funding_curve reach' (mintOf s data)
  refine ⟨σ', reach', slot, ?_, fun e' => by rw [← slot]; exact names e', order.2.1, order.2.2, fun m e' f => ?_⟩
  · have opened := (order.2.2 (s.readU16 (data + 33)).toNat).mpr (Nat.le_refl _)
    have fresh : σ.opened (mintOf s data) (s.readU16 (data + 33)).toNat ≠ true := fun c =>
      Nat.lt_irrefl _ ((order.2.1 _).mp c)
    refine ⟨opened, ?_⟩
    have same : σ'.market = σ.market := by
      unfold RegisterModel.step at step
      simp only at step
      repeat' split at step
      all_goals first
        | contradiction
        | (cases step; rfl)
    have inv := (RegisterModel.reachable_inv reach).2 (mintOf s data)
    rw [same]
    cases q : σ.slot (mintOf s data) with
    | none => exact (inv.of_absent q _).2
    | some sl =>
      have j := inv.of_slot q
      refine j.later _ (Nat.lt_of_not_le (fun c => fresh ((j.opened _).mpr c)))
  · exact Classical.byContradiction fun c => by
      obtain ⟨_, _, _, k⟩ := RegisterModel.th3_consumed_only_by_graduation step f c
      cases k

/-- **TH-1 and TH-3 for `commitGraduation`.** The curve that signed was funding and no longer is; exactly its market
    record was created, and it is the record in account 5; no other curve stopped funding; and the slot still names at
    most one funding curve. -/
theorem th13_commitGraduation {n : Names} {σ : RegisterModel.State} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : commitGraduation arr data program s = .ok u t) (e : Given s arr data program 7 220) (deep : 8192 ≤ s.stackSp.toNat)
    (leaves : SystemLeaves s (Acc s arr 1) (Acc s arr 5)) (reach : RegisterModel.Reachable σ) (g : CommitAgrees n σ s arr data) :
    ∃ σ', RegisterModel.step σ (.commitGraduation (mintOf s data, (s.readU16 (data + 33)).toNat) (mintOf s data)
        (s.readU16 (data + 33)).toNat (s.readU64 (data + 36)).toNat
        (bindingsAt s (data + 52) (data + 84) (data + 116) (data + 148) (data + 180) (data + 44)) s.slot.toNat) = some σ' ∧
      RegisterModel.Reachable σ' ∧ σ'.slot (mintOf s data) = slotOf n t (Acc s arr 4) ∧
      σ'.market (mintOf s data) (s.readU16 (data + 33)).toNat = some ⟨(mintOf s data, (s.readU16 (data + 33)).toNat),
        (s.readU64 (data + 36)).toNat, bindingsAt s (data + 52) (data + 84) (data + 116) (data + 148) (data + 180) (data + 44),
        s.slot.toNat, false⟩ ∧
      σ'.market (mintOf s data) (s.readU16 (data + 33)).toNat = marketOf n t (Acc s arr 5) ∧
      RegisterModel.Funding σ (mintOf s data) (s.readU16 (data + 33)).toNat ∧
      ¬ RegisterModel.Funding σ' (mintOf s data) (s.readU16 (data + 33)).toNat ∧
      (∀ m' e', (m', e') ≠ (mintOf s data, (s.readU16 (data + 33)).toNat) → σ'.market m' e' = σ.market m' e') ∧
      (∀ m' e', (m', e') ≠ (mintOf s data, (s.readU16 (data + 33)).toNat) →
        RegisterModel.Funding σ m' e' → RegisterModel.Funding σ' m' e') ∧
      (∀ e', RegisterModel.Funding σ' (mintOf s data) e' ↔ ∃ sl, slotOf n t (Acc s arr 4) = some sl ∧
        (sl.funding = some (mintOf s data, e') ∨ (e' < sl.lastEpoch ∧ σ'.market (mintOf s data) e' = none))) := by
  obtain ⟨σ', step, slot, market⟩ := commitGraduation_refines h e deep leaves reach g
  have reach' := RegisterModel.Reachable.next _ reach step
  have one := RegisterModel.th3_one_record reach step
  refine ⟨σ', step, reach', slot, one.2.2.1, market, one.1, one.2.1, one.2.2.2, fun m' e' other f => ?_, fun e' => ?_⟩
  · exact Classical.byContradiction fun c => by
      obtain ⟨_, _, _, k⟩ := RegisterModel.th3_consumed_only_by_graduation step f c
      injection k with _ k1 k2
      exact other (by rw [k1, k2])
  · rw [← slot]; exact RegisterModel.th1_slot_names_funding_curve reach' (mintOf s data) e'

end PerpUpG0003.RegisterRefines
