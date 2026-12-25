/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a successful run of `commitGraduation` has checked, what it wrote and what it left alone.
-/
import PerpUpG0004.RegisterHandlers

namespace PerpUpG0004.RegisterCommit

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
  PerpUpG0004.RegisterHandlers

/-! ### The market record -/

/-- The bytes of the market account that `writeMarket` writes. -/
def MarketSet (market : UInt64) (x : Nat) : Prop :=
  In market 88 8 x ∨ In market 98 2 x ∨ In market 104 272 x ∨ In market 384 8 x

theorem market_bytes {market : UInt64} {x : Nat} (z : MarketSet market x) : market.toNat + 88 ≤ x ∧ x < market.toNat + 392 := by
  unfold MarketSet In at z; omega

/-- Those of them from offset `k` on. The fields are written in the order of their offsets. -/
def From (market : UInt64) (k x : Nat) : Prop := MarketSet market x ∧ market.toNat + k ≤ x

theorem From.of {market : UInt64} {k j x : Nat} (h : From market j x) (l : k ≤ j) : From market k x :=
  ⟨h.1, by have := h.2; omega⟩

/-- A step that writes `len` bytes at offset `o` of the market, after a step that left off at `k`. -/
theorem then_from {top j n o k len : Nat} {market : UInt64} {s v w : SvmState} (a : Moved top j Nowhere s v)
    (b : Moved top n (In market o len) v w) (inside : ∀ x, In market o len x → MarketSet market x) (l : k ≤ o) :
    Moved top (j + n) (From market k) s w :=
  (a.weaken (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => z.elim)).trans
    (b.weaken (Nat.le_refl _) (Nat.le_refl _) (fun x _ z => ⟨inside x z, by unfold In at z; omega⟩))

theorem currentSlot_ok {v : UInt64} {s t : SvmState} {top : Nat} (h : currentSlot s = .ok v t)
    (room : 40 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    v = s.slot ∧ Moved top 40 Nowhere s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold currentSlot at h
  obtain ⟨b, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, m0⟩ := alloc_moved (top := top) al (by decide) (by simpa using room)
  have slot1 : s1.slot = s.slot := m0.clock
  have n : (40 : UInt64).toNat = 40 := rfl
  have w : b.toNat + 40 ≤ top := by omega
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  unfold readClock at h2
  obtain ⟨rc, s3, h3, h2⟩ := bind_ok.mp h2
  obtain ⟨c, x⟩ := require_ok.mp h2
  have wr := clock_wrote h3 (by omega)
  have keep := clock_keeps h3
  have m1 : Moved top 0 Nowhere s1 s3 := moved_of_wrote wr keep.1 keep.2 (fun y _ _ _ => by omega)
  obtain ⟨ev, et⟩ := load64_ok.mp h
  rw [UInt64.add_zero] at ev
  rw [x] at ev et
  have value : s3.readU64 b = s1.slot := by
    unfold sysGetClock at h3
    split at h3
    · cases h3; exact absurd (eq_of_beq c) (by decide)
    split at h3
    · cases h3
    have at' (o : UInt64) (l : o.toNat ≤ 32) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    have a8 := at' 8 (by decide); have a16 := at' 16 (by decide); have a24 := at' 24 (by decide); have a32 := at' 32 (by decide)
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n16 : (16 : UInt64).toNat = 16 := rfl
    have n24 : (24 : UInt64).toNat = 24 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    simp only [SvmStep.ok.injEq] at h3
    rw [← h3.2, (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega),
      (wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote64 _ (by omega)).r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  refine ⟨ev.trans (value.trans slot1), ?_⟩
  rw [et]
  exact (m0.trans m1).weaken (Nat.le_refl _) (by rw [n]; omega) (fun _ _ z => z)

/-- The fields of the record at `market`, from the data and the accounts of the instruction. -/
structure Written (s t : SvmState) (arr data market : UInt64) : Prop where
  magic : t.readU64 (market + 88) = marketMagic
  epoch : t.readU16 (market + 98) = s.readU16 (data + 33)
  mint : readPubkey t (market + 104) = readPubkey s (data + 1)
  release : readPubkey t (market + 136) = readPubkey s (Acc s arr 3 + 8)
  marketKey : readPubkey t (market + 168) = readPubkey s (data + 52)
  aux : readPubkey t (market + 200) = readPubkey s (data + 84)
  pool : readPubkey t (market + 232) = readPubkey s (data + 116)
  shareMint : readPubkey t (market + 264) = readPubkey s (data + 148)
  evidence : readPubkey t (market + 296) = readPubkey s (data + 180)
  curve : readPubkey t (market + 328) = readPubkey s (Acc s arr 0 + 8)
  releaseSeq : t.readU64 (market + 360) = s.readU64 (data + 36)
  committedSlot : t.readU64 (market + 368) = s.slot
  unitId : t.readU64 (market + 384) = s.readU64 (data + 44)

theorem field_at {a o : UInt64} (am : Account a) (l : o.toNat ≤ 9000) : (a + o).toNat = a.toNat + o.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have := am.1; have := am.2
  exact plus (by omega)

theorem middle_bytes {M : UInt64} {x o len : Nat} (l : 104 ≤ o) (h : o + len ≤ 376) (z : In M o len x) : MarketSet M x := by
  refine Or.inr (Or.inr (Or.inl ?_))
  unfold In at z ⊢; omega

section
variable {M o v : UInt64} {s : SvmState} {top : Nat}

theorem write64_from (am : Account M) (l : o.toNat ≤ 400) (_below : top ≤ M.toNat) (ins : ∀ x, In M o.toNat 8 x → MarketSet M x) :
    Moved top 0 (From M o.toNat) s (s.writeU64 (M + o) v) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e := field_at (o := o) am (by omega)
  have := am.2
  refine write64_moved (by omega) (fun x a b _ => ⟨ins x ?_, by omega⟩)
  unfold In; omega

theorem write16_from {w : UInt16} (am : Account M) (l : o.toNat ≤ 400) (_below : top ≤ M.toNat) (ins : ∀ x, In M o.toNat 2 x → MarketSet M x) :
    Moved top 0 (From M o.toNat) s (s.writeU16 (M + o) w) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e := field_at (o := o) am (by omega)
  have := am.2
  refine write16_moved (by omega) (fun x a b _ => ⟨ins x ?_, by omega⟩)
  unfold In; omega

/-- A key copied into the record. -/
theorem copy_from {src : UInt64} {x : Unit} {t : SvmState} (g : pubkeyCopy (M + o) src s = .ok x t) (am : Account M) (l : 104 ≤ o.toNat)
    (h : o.toNat ≤ 344) (_below : top ≤ M.toNat) (ws : src.toNat + 32 < 2 ^ 64)
    (apart : src.toNat + 32 ≤ (M + o).toNat ∨ (M + o).toNat + 32 ≤ src.toNat) :
    readPubkey t (M + o) = readPubkey s src ∧ Moved top 0 (From M o.toNat) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e := field_at (o := o) am (by omega)
  have := am.2
  obtain ⟨copied, wr, hk, hc⟩ := copy_ok g (by omega) ws apart
  refine ⟨copied, moved_of_wrote wr hk hc (fun y a b _ => ⟨middle_bytes (o := o.toNat) (len := 32) l (by omega) ?_, by omega⟩)⟩
  unfold In; omega
end

/-- What is written from offset `k` on leaves the field before it. -/
theorem before_from {M o : UInt64} {len k : Nat} (am : Account M) (small : o.toNat ≤ 400) (l : o.toNat + len ≤ k) :
    ∀ x, (M + o).toNat ≤ x → x < (M + o).toNat + len → ¬ From M k x := by
  intro x a b z
  have := field_at (o := o) am (by omega)
  have := z.2
  omega

theorem key_from {M o : UInt64} {s t : SvmState} {top j k : Nat} (m : Moved top j (From M k) s t) (am : Account M) (l : o.toNat + 32 ≤ k)
    (small : o.toNat ≤ 344) (t0 : top ≤ M.toNat) : readPubkey t (M + o) = readPubkey s (M + o) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e := field_at (o := o) am (by omega)
  have := am.2
  exact m.key (by omega) (by omega) (before_from am (by omega) l)

theorem word_from {M o : UInt64} {s t : SvmState} {top j k : Nat} (m : Moved top j (From M k) s t) (am : Account M) (l : o.toNat + 8 ≤ k)
    (small : o.toNat ≤ 400) (t0 : top ≤ M.toNat) : t.readU64 (M + o) = s.readU64 (M + o) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e := field_at (o := o) am (by omega)
  have := am.2
  exact m.r64 (by omega) (by omega) (before_from am small l)

theorem half_from {M o : UInt64} {s t : SvmState} {top j k : Nat} (m : Moved top j (From M k) s t) (am : Account M) (l : o.toNat + 2 ≤ k)
    (small : o.toNat ≤ 400) (t0 : top ≤ M.toNat) : t.readU16 (M + o) = s.readU16 (M + o) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e := field_at (o := o) am (by omega)
  have := am.2
  exact m.r16 (by omega) (by omega) (before_from am small l)

/-! ### What `writeMarket` reads is not what it writes -/

section
variable {s v : SvmState} {arr data program : UInt64} {j : Nat}

theorem data_free (e : Given s arr data program 7 220) {x : Nat} (b : data.toNat ≤ x) (c : x < data.toNat + 220) :
    ¬ From (Acc s arr 5) 88 x := by
  intro z
  have i := market_bytes z.1
  have q := e.data.2.2 5 (by decide) x b c
  exact q ⟨by omega, by simp only [extent]; omega⟩

theorem data_read (e : Given s arr data program 7 220) (m : Moved s.stackSp.toNat j (From (Acc s arr 5) 88) s v) {o : UInt64}
    (l : o.toNat ≤ 188) : readPubkey v (data + o) = readPubkey s (data + o) := by
  have d : (data + o).toNat = data.toNat + o.toNat := by have := e.data.2.1; exact plus (by omega)
  have dlo := e.data.1
  have dhi := e.data.2.1
  exact m.key (by omega) (by omega) (fun x b c => data_free e (by omega) (by omega))

theorem data_apart (e : Given s arr data program 7 220) {o p : UInt64} (lo' : o.toNat ≤ 188) (l : p.toNat ≤ 344) (l' : 88 ≤ p.toNat) :
    (data + o).toNat + 32 ≤ (Acc s arr 5 + p).toNat ∨ (Acc s arr 5 + p).toNat + 32 ≤ (data + o).toNat := by
  have d : (data + o).toNat = data.toNat + o.toNat := by have := e.data.2.1; exact plus (by omega)
  have d' := field_at (o := p) (account_of e 5 (by decide)) (by omega)
  have q := e.data.2.2 5 (by decide)
  rcases Nat.lt_or_ge (Acc s arr 5 + p).toNat ((data + o).toNat + 32) with r | r
  · rcases Nat.lt_or_ge (data + o).toNat ((Acc s arr 5 + p).toNat + 32) with r' | r'
    · have low : data.toNat ≤ Nat.max (data + o).toNat (Acc s arr 5 + p).toNat := Nat.le_trans (by omega) (Nat.le_max_left _ _)
      have high : Nat.max (data + o).toNat (Acc s arr 5 + p).toNat < data.toNat + 220 := Nat.max_lt.mpr ⟨by omega, by omega⟩
      have start : (Acc s arr 5).toNat ≤ Nat.max (data + o).toNat (Acc s arr 5 + p).toNat := Nat.le_trans (by omega) (Nat.le_max_right _ _)
      have stop : Nat.max (data + o).toNat (Acc s arr 5 + p).toNat < (Acc s arr 5).toNat + extent :=
        Nat.max_lt.mpr ⟨by simp only [extent]; omega, by simp only [extent]; omega⟩
      exact absurd ⟨start, stop⟩ (q _ low high)
    · exact Or.inr r'
  · exact Or.inl r

/-- The key of an account lies before every offset that is written. -/
theorem key_apart (e : Given s arr data program 7 220) {i p : UInt64} (li : i.toNat < 7) (l : p.toNat ≤ 344) (l' : 88 ≤ p.toNat) :
    (Acc s arr i + 8).toNat + 32 ≤ (Acc s arr 5 + p).toNat ∨ (Acc s arr 5 + p).toNat + 32 ≤ (Acc s arr i + 8).toNat := by
  have k8 : (Acc s arr i + 8).toNat = (Acc s arr i).toNat + 8 := field_at (o := 8) (account_of e i li) (by decide)
  have d' := field_at (o := p) (account_of e 5 (by decide)) (by omega)
  rcases e.input.apart i 5 li (by decide) with q | q
  · have q' : Acc s arr i = Acc s arr 5 := q
    rw [q'] at k8 ⊢; omega
  · simp only [extent] at q
    have q' : (Acc s arr i).toNat + 10328 ≤ (Acc s arr 5).toNat ∨ (Acc s arr 5).toNat + 10328 ≤ (Acc s arr i).toNat := q
    omega

theorem key_read (e : Given s arr data program 7 220) (m : Moved s.stackSp.toNat j (From (Acc s arr 5) 88) s v) {i : UInt64}
    (li : i.toNat < 7) : readPubkey v (Acc s arr i + 8) = readPubkey s (Acc s arr i + 8) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have ai := account_of e i li
  have k8 : (Acc s arr i + 8).toNat = (Acc s arr i).toNat + 8 := field_at (o := 8) ai (by decide)
  have b1 := ai.1; have b2 := ai.2
  have top := e.input.low; have high := e.input.high
  refine m.key (by omega) (by omega) (fun x b c z => ?_)
  have i' := market_bytes z.1
  rcases e.input.apart i 5 li (by decide) with q | q
  · have q' : Acc s arr i = Acc s arr 5 := q
    rw [q'] at b c k8; omega
  · simp only [extent] at q
    have q' : (Acc s arr i).toNat + 10328 ≤ (Acc s arr 5).toNat ∨ (Acc s arr 5).toNat + 10328 ≤ (Acc s arr i).toNat := q
    omega

theorem key_room (e : Given s arr data program 7 220) {i : UInt64} (li : i.toNat < 7) : (Acc s arr i + 8).toNat + 32 < 2 ^ 64 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have ai := account_of e i li
  have k8 : (Acc s arr i + 8).toNat = (Acc s arr i).toNat + 8 := field_at (o := 8) ai (by decide)
  have := ai.2
  omega

theorem data_room (e : Given s arr data program 7 220) {o : UInt64} (l : o.toNat ≤ 188) : (data + o).toNat + 32 < 2 ^ 64 := by
  have d : (data + o).toNat = data.toNat + o.toNat := by have := e.data.2.1; exact plus (by omega)
  have := e.data.2.1
  omega

theorem data_word (e : Given s arr data program 7 220) (m : Moved s.stackSp.toNat j (From (Acc s arr 5) 88) s v) {o : UInt64}
    (l : o.toNat ≤ 212) : v.readU64 (data + o) = s.readU64 (data + o) := by
  have d : (data + o).toNat = data.toNat + o.toNat := by have := e.data.2.1; exact plus (by omega)
  have dlo := e.data.1
  have dhi := e.data.2.1
  exact m.r64 (by omega) (by omega) (fun x b c => data_free e (by omega) (by omega))

theorem data_half (e : Given s arr data program 7 220) (m : Moved s.stackSp.toNat j (From (Acc s arr 5) 88) s v) {o : UInt64}
    (l : o.toNat ≤ 212) : v.readU16 (data + o) = s.readU16 (data + o) := by
  have d : (data + o).toNat = data.toNat + o.toNat := by have := e.data.2.1; exact plus (by omega)
  have dlo := e.data.1
  have dhi := e.data.2.1
  exact m.r16 (by omega) (by omega) (fun x b c => data_free e (by omega) (by omega))
end

theorem shift (M o k : UInt64) (w : (88 + o : UInt64) = k) : M + 88 + o = M + k := by rw [UInt64.add_assoc, w]

theorem writeMarket_ok {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : writeMarket arr data (Acc s arr 5 + 88) s = .ok u t) (e : Given s arr data program 7 220) :
    Written s t arr data (Acc s arr 5) ∧ Moved s.stackSp.toNat 40 (From (Acc s arr 5) 88) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have am := account_of e 5 (by decide)
  have low : s.stackSp.toNat ≤ (Acc s arr 5).toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans e.input.high am.1))
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have deep : 40 ≤ s.stackSp.toNat := Nat.le_trans (by decide) e.room
  have within : Within s arr 7 (From (Acc s arr 5) 88) := fun x z =>
    ⟨5, by decide, Nat.le_trans (Nat.le_add_right _ _) (market_bytes z.1).1,
      Nat.lt_of_lt_of_le (market_bytes z.1).2 (Nat.add_le_add_left (by decide) _)⟩
  have acc {v : SvmState} {j : Nat} (m : Moved s.stackSp.toNat j (From (Acc s arr 5) 88) s v) := acc_of e m within
  have dk {v : SvmState} {j : Nat} (m : Moved s.stackSp.toNat j (From (Acc s arr 5) 88) s v) (o : UInt64) (l : o.toNat ≤ 188) :=
    data_read e m l
  have ak {v : SvmState} {j : Nat} (m : Moved s.stackSp.toNat j (From (Acc s arr 5) 88) s v) (i : UInt64) (li : i.toNat < 7) :=
    key_read e m li
  have o0 : Acc s arr 5 + 88 + 0 = Acc s arr 5 + 88 := UInt64.add_zero _
  have o10 := shift (Acc s arr 5) 10 98 rfl
  have o16 := shift (Acc s arr 5) 16 104 rfl
  have o48 := shift (Acc s arr 5) 48 136 rfl
  have o80 := shift (Acc s arr 5) 80 168 rfl
  have o112 := shift (Acc s arr 5) 112 200 rfl
  have o144 := shift (Acc s arr 5) 144 232 rfl
  have o176 := shift (Acc s arr 5) 176 264 rfl
  have o208 := shift (Acc s arr 5) 208 296 rfl
  have o240 := shift (Acc s arr 5) 240 328 rfl
  have o272 := shift (Acc s arr 5) 272 360 rfl
  have o280 := shift (Acc s arr 5) 280 368 rfl
  have o296 := shift (Acc s arr 5) 296 384 rfl
  have widen {a b : SvmState} {i j k : Nat} (p : Moved s.stackSp.toNat i (From (Acc s arr 5) j) a b) (l : k ≤ j) :
      Moved s.stackSp.toNat i (From (Acc s arr 5) k) a b := p.weaken (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => z.of l)
  unfold writeMarket at h
  obtain ⟨_, v1, h1, h⟩ := bind_ok.mp h
  have k1 : v1 = s.writeU64 (Acc s arr 5 + 88) marketMagic := by rw [store64_ok.mp h1]; exact congrArg (fun q => s.writeU64 q marketMagic) o0
  have w1 : Moved s.stackSp.toNat 0 (From (Acc s arr 5) 88) s v1 := by
    rw [k1]; exact write64_from (o := 88) am (by decide) low (fun _ z => Or.inl z)
  obtain ⟨ep, v2, h2, h⟩ := bind_ok.mp h
  obtain ⟨eep, x2⟩ := load16_ok.mp h2
  rw [x2] at h
  have eep' : ep = s.readU16 (data + 33) := eep.trans (data_half e w1 (by decide))
  obtain ⟨_, v3, h3, h⟩ := bind_ok.mp h
  have k3 : v3 = v1.writeU16 (Acc s arr 5 + 98) ep := by rw [store16_ok.mp h3]; exact congrArg (fun q => v1.writeU16 q ep) o10
  have w3 : Moved s.stackSp.toNat 0 (From (Acc s arr 5) 98) v1 v3 := by
    rw [k3]; exact write16_from (o := 98) am (by decide) low (fun _ z => Or.inr (Or.inl z))
  have c3 := w1.trans (widen w3 (k := 88) (by decide))
  obtain ⟨_, v4, h4, h⟩ := bind_ok.mp h
  rw [o16] at h4
  obtain ⟨f4, w4⟩ := copy_from (top := s.stackSp.toNat) (o := 104) h4 am (by decide) (by decide) low (data_room e (by decide))
    (data_apart e (by decide) (by decide) (by decide))
  rw [dk c3 1 (by decide)] at f4
  have c4 := c3.trans (widen w4 (k := 88) (by decide))
  obtain ⟨k3a, v4', g4, h⟩ := bind_ok.mp h
  obtain ⟨ek3, x4⟩ := keyAt_ok.mp g4
  rw [x4] at h
  have ek3' : k3a = Acc s arr 3 + 8 := by rw [ek3]; exact congrArg (· + 8) (acc c4 3 (by decide))
  rw [ek3'] at h
  obtain ⟨_, v5, h5, h⟩ := bind_ok.mp h
  rw [o48] at h5
  obtain ⟨f5, w5⟩ := copy_from (top := s.stackSp.toNat) (o := 136) h5 am (by decide) (by decide) low (key_room e (by decide))
    (key_apart e (by decide) (by decide) (by decide))
  rw [ak c4 3 (by decide)] at f5
  have c5 := c4.trans (widen w5 (k := 88) (by decide))
  obtain ⟨_, v6, h6, h⟩ := bind_ok.mp h
  rw [o80] at h6
  obtain ⟨f6, w6⟩ := copy_from (top := s.stackSp.toNat) (o := 168) h6 am (by decide) (by decide) low (data_room e (by decide))
    (data_apart e (by decide) (by decide) (by decide))
  rw [dk c5 52 (by decide)] at f6
  have c6 := c5.trans (widen w6 (k := 88) (by decide))
  obtain ⟨_, v7, h7, h⟩ := bind_ok.mp h
  rw [o112] at h7
  obtain ⟨f7, w7⟩ := copy_from (top := s.stackSp.toNat) (o := 200) h7 am (by decide) (by decide) low (data_room e (by decide))
    (data_apart e (by decide) (by decide) (by decide))
  rw [dk c6 84 (by decide)] at f7
  have c7 := c6.trans (widen w7 (k := 88) (by decide))
  obtain ⟨_, v8, h8, h⟩ := bind_ok.mp h
  rw [o144] at h8
  obtain ⟨f8, w8⟩ := copy_from (top := s.stackSp.toNat) (o := 232) h8 am (by decide) (by decide) low (data_room e (by decide))
    (data_apart e (by decide) (by decide) (by decide))
  rw [dk c7 116 (by decide)] at f8
  have c8 := c7.trans (widen w8 (k := 88) (by decide))
  obtain ⟨_, v9, h9, h⟩ := bind_ok.mp h
  rw [o176] at h9
  obtain ⟨f9, w9⟩ := copy_from (top := s.stackSp.toNat) (o := 264) h9 am (by decide) (by decide) low (data_room e (by decide))
    (data_apart e (by decide) (by decide) (by decide))
  rw [dk c8 148 (by decide)] at f9
  have c9 := c8.trans (widen w9 (k := 88) (by decide))
  obtain ⟨_, v10, h10, h⟩ := bind_ok.mp h
  rw [o208] at h10
  obtain ⟨f10, w10⟩ := copy_from (top := s.stackSp.toNat) (o := 296) h10 am (by decide) (by decide) low (data_room e (by decide))
    (data_apart e (by decide) (by decide) (by decide))
  rw [dk c9 180 (by decide)] at f10
  have c10 := c9.trans (widen w10 (k := 88) (by decide))
  obtain ⟨k0a, v10', g10, h⟩ := bind_ok.mp h
  obtain ⟨ek0, x10⟩ := keyAt_ok.mp g10
  rw [x10] at h
  have ek0' : k0a = Acc s arr 0 + 8 := by rw [ek0]; exact congrArg (· + 8) (acc c10 0 (by decide))
  rw [ek0'] at h
  obtain ⟨_, v11, h11, h⟩ := bind_ok.mp h
  rw [o240] at h11
  obtain ⟨f11, w11⟩ := copy_from (top := s.stackSp.toNat) (o := 328) h11 am (by decide) (by decide) low (key_room e (by decide))
    (key_apart e (by decide) (by decide) (by decide))
  rw [ak c10 0 (by decide)] at f11
  have c11 := c10.trans (widen w11 (k := 88) (by decide))
  obtain ⟨sq, v12, h12, h⟩ := bind_ok.mp h
  obtain ⟨esq, x12⟩ := load64_ok.mp h12
  rw [x12] at h
  have esq' : sq = s.readU64 (data + 36) := esq.trans (data_word e c11 (by decide))
  obtain ⟨_, v13, h13, h⟩ := bind_ok.mp h
  have k13 : v13 = v11.writeU64 (Acc s arr 5 + 360) sq := by
    rw [store64_ok.mp h13]; exact congrArg (fun q => v11.writeU64 q sq) o272
  have w13 : Moved s.stackSp.toNat 0 (From (Acc s arr 5) 360) v11 v13 := by
    rw [k13]; exact write64_from (o := 360) am (by decide) low (fun _ z => middle_bytes (by decide) (by decide) z)
  have c13 := c11.trans (widen w13 (k := 88) (by decide))
  obtain ⟨now, v14, h14, h⟩ := bind_ok.mp h
  obtain ⟨enow, w14⟩ := currentSlot_ok h14 (top := s.stackSp.toNat) (by have := c13.room; have := e.room; omega) c13.low top
  have enow' : now = s.slot := enow.trans c13.clock
  have c14 := c13.trans (w14.quiet (A := From (Acc s arr 5) 88))
  obtain ⟨_, v15, h15, h⟩ := bind_ok.mp h
  have k15 : v15 = v14.writeU64 (Acc s arr 5 + 368) now := by
    rw [store64_ok.mp h15]; exact congrArg (fun q => v14.writeU64 q now) o280
  have w15 : Moved s.stackSp.toNat 0 (From (Acc s arr 5) 368) v14 v15 := by
    rw [k15]; exact write64_from (o := 368) am (by decide) low (fun _ z => middle_bytes (by decide) (by decide) z)
  have c15 := c14.trans (widen w15 (k := 88) (by decide))
  obtain ⟨un, v16, h16, h⟩ := bind_ok.mp h
  obtain ⟨eun, x16⟩ := load64_ok.mp h16
  rw [x16] at h
  have eun' : un = s.readU64 (data + 44) := eun.trans (data_word e c15 (by decide))
  have k17 : t = v15.writeU64 (Acc s arr 5 + 384) un := by
    rw [store64_ok.mp h]; exact congrArg (fun q => v15.writeU64 q un) o296
  have w17 : Moved s.stackSp.toNat 0 (From (Acc s arr 5) 384) v15 t := by
    rw [k17]; exact write64_from (o := 384) am (by decide) low (fun _ z => Or.inr (Or.inr (Or.inr z)))
  have all := c15.trans (widen w17 (k := 88) (by decide))
  -- What was written after each field starts behind it.
  have t14 := (widen w15 (k := 368) (by decide)).trans (widen w17 (k := 368) (by decide))
  have t13 := (w14.quiet (A := From (Acc s arr 5) 368)).trans t14
  have t11 := (widen w13 (k := 360) (by decide)).trans (widen t13 (by decide))
  have t10 := (widen w11 (k := 328) (by decide)).trans (widen t11 (by decide))
  have t9 := (widen w10 (k := 296) (by decide)).trans (widen t10 (by decide))
  have t8 := (widen w9 (k := 264) (by decide)).trans (widen t9 (by decide))
  have t7 := (widen w8 (k := 232) (by decide)).trans (widen t8 (by decide))
  have t6 := (widen w7 (k := 200) (by decide)).trans (widen t7 (by decide))
  have t5 := (widen w6 (k := 168) (by decide)).trans (widen t6 (by decide))
  have t4 := (widen w5 (k := 136) (by decide)).trans (widen t5 (by decide))
  have t3 := (widen w4 (k := 104) (by decide)).trans (widen t4 (by decide))
  have t1 := (widen w3 (k := 98) (by decide)).trans (widen t3 (by decide))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, all.weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)⟩
  · rw [word_from (o := 88) t1 am (by decide) (by decide) low, k1, SvmState.readU64_writeU64_same]
  · rw [half_from (o := 98) t3 am (by decide) (by decide) low, k3, LeanSVM.Verify.readU16_writeU16_same, eep']
  · rw [key_from (o := 104) t4 am (by decide) (by decide) low, f4]
  · rw [key_from (o := 136) t5 am (by decide) (by decide) low, f5]
  · rw [key_from (o := 168) t6 am (by decide) (by decide) low, f6]
  · rw [key_from (o := 200) t7 am (by decide) (by decide) low, f7]
  · rw [key_from (o := 232) t8 am (by decide) (by decide) low, f8]
  · rw [key_from (o := 264) t9 am (by decide) (by decide) low, f9]
  · rw [key_from (o := 296) t10 am (by decide) (by decide) low, f10]
  · rw [key_from (o := 328) t11 am (by decide) (by decide) low, f11]
  · rw [word_from (o := 360) t13 am (by decide) (by decide) low, k13, SvmState.readU64_writeU64_same, esq']
  · rw [word_from (o := 368) w17 am (by decide) (by decide) low, k15, SvmState.readU64_writeU64_same, enow']
  · rw [k17, SvmState.readU64_writeU64_same, eun']

/-! ### The new market account -/

/-- The accounts of a creation, taken from the account list of the instruction. -/
theorem parties_of {s : SvmState} {arr data program : UInt64} {n len : Nat} (e : Given s arr data program n len) {i j k : UInt64}
    (li : i.toNat < n) (lj : j.toNat < n) (lk : k.toNat < n) (z : readPubkey s (Acc s arr k + 8) = Pubkey.zero) :
    Parties s (Acc s arr i) (Acc s arr j) (Acc s arr k) := by
  refine ⟨account_of e i li, account_of e j lj, account_of e k lk, z, fun x a b hd => ?_⟩
  have one (q : UInt64) (lq : q.toNat < n) (hit : (Acc s arr q).toNat + 40 ≤ x ∧ x < (Acc s arr q).toNat + 88) : False := by
    rcases e.input.apart k q lk lq with c | c
    · have c' : Acc s arr k = Acc s arr q := c
      rw [c'] at a b; omega
    · simp only [extent] at c
      have c' : (Acc s arr k).toNat + 10328 ≤ (Acc s arr q).toNat ∨ (Acc s arr q).toNat + 10328 ≤ (Acc s arr k).toNat := c
      omega
  unfold Header Data at hd
  rcases hd with (hd | hd) | hd
  · exact one j lj hd
  · exact one i li ⟨by omega, by omega⟩
  · rcases e.input.apart k j lk lj with c | c
    · have c' : Acc s arr k = Acc s arr j := c
      rw [c'] at a b; omega
    · simp only [extent] at c
      have c' : (Acc s arr k).toNat + 10328 ≤ (Acc s arr j).toNat ∨ (Acc s arr j).toNat + 10328 ≤ (Acc s arr k).toNat := c
      omega

/-- What the creation of a market account writes: what the creation changes, and the bump. -/
def FreshMarket (s : SvmState) (payer market : UInt64) (x : Nat) : Prop := Created s payer market x ∨ In market 96 1 x

theorem within_fresh {s u : SvmState} {arr : UInt64} {n : Nat} {i j : UInt64} (li : i.toNat < n) (lj : j.toNat < n) :
    Within s arr n (FreshMarket u (Acc s arr i) (Acc s arr j)) := by
  intro x z
  rcases z with z | z
  · rcases created_account z with q | q
    · exact ⟨i, li, q⟩
    · exact ⟨j, lj, q⟩
  · exact ⟨j, lj, in_account z (by decide)⟩

theorem createMarket_ok {arr data program m : UInt64} {bump : UInt8} {s t : SvmState} (h : createMarket arr data program bump s = .ok m t)
    (e : Given s arr data program 7 220) (sys : readPubkey s (Acc s arr 6 + 8) = Pubkey.zero)
    (leaves : SystemLeaves s (Acc s arr 1) (Acc s arr 5)) :
    Absent s (Acc s arr 5) ∧ m = Acc s arr 5 + 88 ∧ Moved s.stackSp.toNat 1500 (FreshMarket s (Acc s arr 1) (Acc s arr 5)) s t ∧
      t.readU8 (Acc s arr 5 + 96) = bump := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have room := e.room
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have am := account_of e 5 (by decide)
  have within0 : Within s arr 7 Nowhere := fun _ z => z.elim
  unfold createMarket at h
  obtain ⟨w, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨ew, sp1, m1⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by simp [seedBlock]; omega)
  have nw : seedBlock.toNat = 184 := rfl
  obtain ⟨list, s2, al2, h⟩ := bind_ok.mp h
  have l1 := m1.low; have r1 := m1.room
  obtain ⟨el, sp2, m2⟩ := alloc_moved (top := s.stackSp.toNat) al2 (by decide) (by simp; omega)
  have nl : (40 : UInt64).toNat = 40 := rfl
  have q1 : s1.stackSp.toNat = w.toNat := by rw [sp1]
  have q2 : s2.stackSp.toNat = list.toNat := by rw [sp2]
  have m02 := m1.trans m2
  have acc2 := acc_of e m02 within0
  obtain ⟨mk, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨es, x3⟩ := acc_ok.mp h3
  rw [x3] at h
  have emk : mk = Acc s arr 5 := by rw [es]; exact acc2 5 (by decide)
  rw [emk] at h
  obtain ⟨ep, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨-, x4⟩ := load16_ok.mp h4
  rw [x4] at h
  obtain ⟨diff, s5, h5, h⟩ := bind_ok.mp h
  have l2 := m02.low
  have m5 := epochDiff_moved h5 (top := s.stackSp.toNat) (by omega) l2 hi
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨-, x6⟩ := require_ok.mp h6
  rw [x6] at h
  obtain ⟨gone, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨x7, egone⟩ := absent_ok h7
  rw [x7] at h
  obtain ⟨_, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨cgone, x8⟩ := require_ok.mp h8
  rw [x8] at h
  have m05 := m02.trans m5
  have absent : Absent s (Acc s arr 5) := by
    have a := egone.mp cgone
    unfold Absent at a ⊢
    rwa [same_word m05 top am (by decide), same_key m05 top am (by decide)] at a
  have l5 := m05.low; have r5 := m05.room
  obtain ⟨_, s9, h9, h⟩ := bind_ok.mp h
  have m9 := seed_moved h9 (top := s.stackSp.toNat) (by omega) hi
  obtain ⟨_, s10, h10, h⟩ := bind_ok.mp h
  have m10 := part_moved h10 (n := 184) (top := s.stackSp.toNat) (by decide) (by omega) hi
  have w168 : (w + 168).toNat = w.toNat + 168 := plus (by have : (168 : UInt64).toNat = 168 := rfl; omega)
  obtain ⟨_, s11, h11, h⟩ := bind_ok.mp h
  have m11 : Moved s.stackSp.toNat 0 Nowhere s10 s11 := by
    rw [store16_ok.mp h11]; exact write16_moved (by omega) (fun x _ _ _ => by omega)
  obtain ⟨_, s12, h12, h⟩ := bind_ok.mp h
  have m12 := part_moved h12 (n := 184) (top := s.stackSp.toNat) (by decide) (by omega) hi
  obtain ⟨seeds, s13, h13, h⟩ := bind_ok.mp h
  obtain ⟨-, m13⟩ := signer_moved h13 (top := s.stackSp.toNat) (by decide) (by omega) hi
  have m0d := (((((m05.trans m9).trans m10).trans m11).trans m12).trans m13)
  have accd := acc_of e m0d within0
  obtain ⟨payer, s14, h14, h⟩ := bind_ok.mp h
  obtain ⟨v14, x14⟩ := acc_ok.mp h14
  rw [x14] at h
  have epayer : payer = Acc s arr 1 := by rw [v14]; exact accd 1 (by decide)
  obtain ⟨_, t1, g1, h⟩ := bind_ok.mp h
  obtain ⟨_, t2, g2, h⟩ := bind_ok.mp h
  obtain ⟨sys6, t2', g2', h⟩ := bind_ok.mp h
  obtain ⟨v17, x17⟩ := acc_ok.mp g2'
  rw [x17] at h
  obtain ⟨_, t3, g3, h⟩ := bind_ok.mp h
  obtain ⟨_, t4, g4, h⟩ := bind_ok.mp h
  obtain ⟨_, t5, g5, h⟩ := bind_ok.mp h
  have esys : sys6 = Acc s arr 6 := by
    have mm : Moved s.stackSp.toNat 0 Nowhere s13 t2 := by
      have a1 : Moved s.stackSp.toNat 0 Nowhere s13 t1 := by
        rw [store64_ok.mp g1, UInt64.add_zero]
        exact write64_moved (by have := m0d.low; omega) (fun x _ _ _ => by omega)
      have a2 : Moved s.stackSp.toNat 0 Nowhere t1 t2 := by
        have e8 : (list + 8).toNat = list.toNat + 8 := plus (by simp; omega)
        rw [store64_ok.mp g2]; exact write64_moved (by omega) (fun x _ _ _ => by omega)
      exact a1.trans a2
    rw [v17]; exact acc_of e (m0d.trans mm) within0 6 (by decide)
  obtain ⟨w0, wd1, wd2, wd3, ml⟩ := list_ok g1 g2 g3 g4 g5 (top := s.stackSp.toNat) (by omega) hi
  rw [epayer] at w0; rw [esys] at wd2
  have md := m0d.trans ml
  have ld := md.low; have rd := md.room
  obtain ⟨fund, s21, h21, h⟩ := bind_ok.mp h
  obtain ⟨-, x21⟩ := load64_ok.mp h21
  rw [x21] at h
  obtain ⟨_, s22, h22, h⟩ := bind_ok.mp h
  have s5q : t5.stackSp.toNat ≤ list.toNat := by
    have a1 := m5.low; have a2 := ml.low; have b1 := m9.low; have b2 := m10.low; have b3 := m11.low; have b4 := m12.low; have b5 := m13.low
    omega
  have parties : Parties t5 (Acc s arr 1) (Acc s arr 5) (Acc s arr 6) :=
    (parties_of e (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide) sys).after
      (md.quiet (A := Created s (Acc s arr 1) (Acc s arr 5))) top
  have prog : t5.stackSp.toNat ≤ program.toNat ∧ program.toNat < 2 ^ 63 := by
    have a1 := e.program.1; have a2 := e.program.2.1
    omega
  have mc := create_moved (top := s.stackSp.toNat) h22 parties w0 wd1 wd2 wd3 (leaves.of md.handler) (by omega) (by omega) (by omega)
    prog (by omega) top
  obtain ⟨_, s23, h23, h⟩ := bind_ok.mp h
  have d96 : (AccountView.dataPtr (Acc s arr 5) + Mkt.bump).toNat = (Acc s arr 5).toNat + 96 := by
    have e8 : AccountView.dataPtr (Acc s arr 5) + Mkt.bump = Acc s arr 5 + 96 := by
      show Acc s arr 5 + 88 + 8 = Acc s arr 5 + 96
      rw [UInt64.add_assoc]; rfl
    rw [e8]; exact field_at (o := 96) am (by decide)
  have k23 := store8_ok.mp h23
  obtain ⟨em, et⟩ := pure_ok.mp h
  have mw : Moved s.stackSp.toNat 0 (FreshMarket s (Acc s arr 1) (Acc s arr 5)) s22 t := by
    rw [et, k23]
    refine write8_moved (Or.inr (Or.inr ?_))
    unfold In; omega
  have mh : Moved s.stackSp.toNat 600 (FreshMarket s (Acc s arr 1) (Acc s arr 5)) t5 s22 :=
    mc.weaken (Nat.le_refl _) (Nat.le_refl _) (fun x hx z => Or.inl (md.created_before hx z))
  refine ⟨absent, em, (((md.quiet).trans mh).trans mw).weaken (Nat.le_refl _) (by decide) (fun _ _ z => z), ?_⟩
  have e96 : Acc s arr 5 + 96 = AccountView.dataPtr (Acc s arr 5) + Mkt.bump := by
    show Acc s arr 5 + 96 = Acc s arr 5 + 88 + 8
    rw [UInt64.add_assoc]; rfl
  rw [e96, et, k23]
  simp [SvmState.writeU8, SvmState.readU8]

/-! ### The checks before the market is created -/

/-- The signing curve holds the slot with its epoch, or it is of an earlier epoch than the slot's. -/
theorem reservedEpoch_ok {arr data d : UInt64} {u : Unit} {s t : SvmState} (h : reservedEpoch arr data d s = .ok u t) :
    t = s ∧ (readPubkey s (d + 48) = readPubkey s (s.readU64 (arr + 8 * 0) + 8) → s.readU16 (d + 10) = s.readU16 (data + 33)) ∧
      (readPubkey s (d + 48) ≠ readPubkey s (s.readU64 (arr + 8 * 0) + 8) → s.readU16 (data + 33) < s.readU16 (d + 10)) := by
  unfold reservedEpoch at h
  obtain ⟨epoch, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨v1, x1⟩ := load16_ok.mp h1
  rw [x1] at h
  obtain ⟨last, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨v2, x2⟩ := load16_ok.mp h2
  rw [x2] at h
  obtain ⟨k, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨v3, x3⟩ := keyAt_ok.mp h3
  rw [x3] at h
  obtain ⟨c, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨v4, x4⟩ := (pubkeyEq_ok_iff ..).mp h4
  rw [x4] at h
  have e10 : d + Slot.lastEpoch = d + 10 := rfl
  have e48 : d + Slot.fundingCurve = d + 48 := rfl
  rw [e10] at v2
  rw [e48, v3] at v4
  cases c with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨c5, x5⟩ := require_ok.mp h
    rw [v2, v1, beq_iff_eq] at c5
    have same : readPubkey s (d + 48) = readPubkey s (s.readU64 (arr + 8 * 0) + 8) := of_decide_eq_true v4.symm
    exact ⟨x5, fun _ => c5, fun n => absurd same n⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨c5, x5⟩ := require_ok.mp h
    rw [v2, v1, decide_eq_true_eq] at c5
    have other : readPubkey s (d + 48) ≠ readPubkey s (s.readU64 (arr + 8 * 0) + 8) := of_decide_eq_false v4.symm
    exact ⟨x5, fun q => absurd q other, fun _ => c5⟩

theorem activatedRelease_ok {arr data program : UInt64} {u : Unit} {s t : SvmState} {top : Nat}
    (h : activatedRelease arr data program s = .ok u t) (release : Account (s.readU64 (arr + 8 * 3)))
    (dat : top ≤ (data + 36).toNat ∧ (data + 36).toNat + 8 ≤ 2 ^ 64)
    (room : 168 ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ top) (hi : top ≤ ACC_MEM_LO.toNat) :
    IsRecord s (s.readU64 (arr + 8 * 3)) program releaseSize releaseMagic ∧ s.readU8 (s.readU64 (arr + 8 * 3) + 113) = statusActivated ∧
      s.readU64 (s.readU64 (arr + 8 * 3) + 96) = s.readU64 (data + 36) ∧ Moved top 168 Nowhere s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold activatedRelease at h
  obtain ⟨a, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨v1, x1⟩ := acc_ok.mp h1
  rw [x1] at h
  rw [v1] at h
  generalize s.readU64 (arr + 8 * 3) = R at h release ⊢
  obtain ⟨r, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨er, rec, m⟩ := release_ok h2 room sp (by omega)
  rw [er] at h
  have r1 := release.1; have r2 := release.2
  have f96 := field_at (o := 96) release (by decide)
  have f113 := field_at (o := 113) release (by decide)
  have n96 : (96 : UInt64).toNat = 96 := rfl
  have n113 : (113 : UInt64).toNat = 113 := rfl
  have e113 : R + 88 + Rel.status = R + 113 := by rw [UInt64.add_assoc]; rfl
  have e96 : R + 88 + Rel.sequence = R + 96 := by rw [UInt64.add_assoc]; rfl
  obtain ⟨st, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨v3, x3⟩ := load8_ok.mp h3
  rw [x3] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨c4, x4⟩ := require_ok.mp h4
  rw [x4] at h
  obtain ⟨sq, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨v5, x5⟩ := load64_ok.mp h5
  rw [x5] at h
  obtain ⟨given, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨v6, x6⟩ := load64_ok.mp h6
  rw [x6] at h
  obtain ⟨c7, x7⟩ := require_ok.mp h
  rw [e113] at v3
  rw [e96] at v5
  have st' : st = s.readU8 (R + 113) := v3.trans (m.r8 (by omega) (fun z => z))
  have sq' : sq = s.readU64 (R + 96) := v5.trans (m.r64 (by omega) (by omega) (fun _ _ _ z => z))
  have given' : given = s.readU64 (data + 36) := v6.trans (m.r64 dat.1 dat.2 (fun _ _ _ z => z))
  rw [st', beq_iff_eq] at c4
  rw [sq', given', beq_iff_eq] at c7
  refine ⟨rec, c4, c7, ?_⟩
  rw [x7]; exact m

/-! ### Writes behind the keys of the accounts -/

/-- Every address in `A` lies in one of the accounts, behind its key. -/
def Beyond (s : SvmState) (arr : UInt64) (n : Nat) (A : Nat → Prop) : Prop :=
  ∀ x, A x → ∃ i : UInt64, i.toNat < n ∧ (Acc s arr i).toNat + 40 ≤ x ∧ x < (Acc s arr i).toNat + extent

theorem Beyond.within {s : SvmState} {arr : UInt64} {n : Nat} {A : Nat → Prop} (b : Beyond s arr n A) : Within s arr n A := by
  intro x z
  obtain ⟨i, li, h1, h2⟩ := b x z
  exact ⟨i, li, by omega, h2⟩

section
variable {s t : SvmState} {arr data program : UInt64} {n len top k : Nat} {A : Nat → Prop}

theorem key_kept (e : Given s arr data program n len) (m : Moved top k A s t) (b : Beyond s arr n A) (l : top ≤ ACC_MEM_LO.toNat)
    {i : UInt64} (li : i.toNat < n) : readPubkey t (Acc s arr i + 8) = readPubkey s (Acc s arr i + 8) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have ai := account_of e i li
  have k8 : (Acc s arr i + 8).toNat = (Acc s arr i).toNat + 8 := field_at (o := 8) ai (by decide)
  have b1 := ai.1; have b2 := ai.2
  refine m.key (by omega) (by omega) (fun x h1 h2 z => ?_)
  obtain ⟨j, lj, c1, c2⟩ := b x z
  rcases e.input.apart i j li lj with q | q
  · have q' : Acc s arr i = Acc s arr j := q
    rw [q'] at h1 h2 k8; omega
  · simp only [extent] at q c2
    have q' : (Acc s arr i).toNat + 10328 ≤ (Acc s arr j).toNat ∨ (Acc s arr j).toNat + 10328 ≤ (Acc s arr i).toNat := q
    omega

theorem data_kept (e : Given s arr data program n len) (m : Moved s.stackSp.toNat k A s t) (w : Within s arr n A) {p : UInt64} {o : Nat}
    (l : data.toNat + o ≤ p.toNat) (h : p.toNat + 32 ≤ data.toNat + len) : readPubkey t p = readPubkey s p := by
  have := e.data.1; have := e.data.2.1
  exact m.key (by omega) (by omega) (fun x a b => out_of e.data w x (by omega) (by omega))

theorem data_kept64 (e : Given s arr data program n len) (m : Moved s.stackSp.toNat k A s t) (w : Within s arr n A) {p : UInt64} {o : Nat}
    (l : data.toNat + o ≤ p.toNat) (h : p.toNat + 8 ≤ data.toNat + len) : t.readU64 p = s.readU64 p := by
  have := e.data.1; have := e.data.2.1
  exact m.r64 (by omega) (by omega) (fun x a b => out_of e.data w x (by omega) (by omega))

theorem data_kept16 (e : Given s arr data program n len) (m : Moved s.stackSp.toNat k A s t) (w : Within s arr n A) {p : UInt64} {o : Nat}
    (l : data.toNat + o ≤ p.toNat) (h : p.toNat + 2 ≤ data.toNat + len) : t.readU16 p = s.readU16 p := by
  have := e.data.1; have := e.data.2.1
  exact m.r16 (by omega) (by omega) (fun x a b => out_of e.data w x (by omega) (by omega))
end

/-- The record of `writeMarket` in terms of an earlier state with the same input. -/
theorem written_from {s p t : SvmState} {arr data program : UInt64} {k : Nat} {A : Nat → Prop} (e : Given s arr data program 7 220)
    (m : Moved s.stackSp.toNat k A s p) (b : Beyond s arr 7 A) (w : Written p t arr data (Acc s arr 5)) :
    Written s t arr data (Acc s arr 5) := by
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have acc := acc_of e m b.within
  have d (o : UInt64) (l : o.toNat ≤ 188) : readPubkey p (data + o) = readPubkey s (data + o) := by
    have e1 : (data + o).toNat = data.toNat + o.toNat := by have := e.data.2.1; exact plus (by omega)
    exact data_kept e m b.within (o := 0) (by omega) (by omega)
  have d64 (o : UInt64) (l : o.toNat ≤ 212) : p.readU64 (data + o) = s.readU64 (data + o) := by
    have e1 : (data + o).toNat = data.toNat + o.toNat := by have := e.data.2.1; exact plus (by omega)
    exact data_kept64 e m b.within (o := 0) (by omega) (by omega)
  have d16 : p.readU16 (data + 33) = s.readU16 (data + 33) := by
    have e1 : (data + 33).toNat = data.toNat + 33 := by
      have := e.data.2.1
      have n : (33 : UInt64).toNat = 33 := rfl
      exact plus (by omega)
    exact data_kept16 e m b.within (o := 0) (by omega) (by omega)
  refine ⟨w.magic, w.epoch.trans d16, w.mint.trans (d 1 (by decide)), ?_, w.marketKey.trans (d 52 (by decide)),
    w.aux.trans (d 84 (by decide)), w.pool.trans (d 116 (by decide)), w.shareMint.trans (d 148 (by decide)),
    w.evidence.trans (d 180 (by decide)), ?_, w.releaseSeq.trans (d64 36 (by decide)), w.committedSlot.trans m.clock,
    w.unitId.trans (d64 44 (by decide))⟩
  · rw [w.release, acc 3 (by decide)]; exact key_kept e m b top (by decide)
  · rw [w.curve, acc 0 (by decide)]; exact key_kept e m b top (by decide)

/-- The market account and its payer: what a creation and `writeMarket` write. -/
def NewMarket (s : SvmState) (payer market : UInt64) (x : Nat) : Prop := FreshMarket s payer market x ∨ MarketSet market x

theorem beyond_market {s u : SvmState} {arr : UInt64} : Beyond s arr 7 (NewMarket u (Acc s arr 1) (Acc s arr 5)) := by
  intro x z
  rcases z with (z | z) | z
  · rcases z with z | ⟨z, -⟩
    · unfold Header at z
      rcases z with z | z
      · exact ⟨5, by decide, z.1, by simp only [extent]; omega⟩
      · exact ⟨1, by decide, by omega, by simp only [extent]; omega⟩
    · unfold Data at z
      exact ⟨5, by decide, by omega, by simp only [extent]; omega⟩
  · unfold In at z
    exact ⟨5, by decide, by omega, by simp only [extent]; omega⟩
  · have := market_bytes z
    exact ⟨5, by decide, by omega, by simp only [extent]; omega⟩

/-- Creation and record together, for either path of a graduation. `p` is the state the creation starts in. -/
theorem market_made {arr data program m : UInt64} {bump : UInt8} {u : Unit} {p q t : SvmState}
    (made : createMarket arr data program bump p = .ok m q) (written : writeMarket arr data m q = .ok u t)
    (e : Given p arr data program 7 220) (deep : 6000 ≤ p.stackSp.toNat) (sys : readPubkey p (Acc p arr 6 + 8) = Pubkey.zero)
    (leaves : SystemLeaves p (Acc p arr 1) (Acc p arr 5)) :
    Absent p (Acc p arr 5) ∧ Written p t arr data (Acc p arr 5) ∧ t.readU8 (Acc p arr 5 + 96) = bump ∧
      Moved p.stackSp.toNat 1540 (NewMarket p (Acc p arr 1) (Acc p arr 5)) p t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : p.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  obtain ⟨absent, em, m1, byte⟩ := createMarket_ok made e sys leaves
  have within := within_fresh (s := p) (u := p) (arr := arr) (n := 7) (i := 1) (j := 5) (by decide) (by decide)
  have l1 := m1.low; have r1 := m1.room
  have eq : Given q arr data program 7 220 := entry_of e m1 within (by omega) l1
  have acc := acc_of e m1 within
  rw [em, ← acc 5 (by decide)] at written
  obtain ⟨w, m2⟩ := writeMarket_ok written eq
  rw [acc 5 (by decide)] at w m2
  have am := account_of e 5 (by decide)
  have m2' : Moved p.stackSp.toNat 40 (NewMarket p (Acc p arr 1) (Acc p arr 5)) q t :=
    m2.weaken l1 (Nat.le_refl _) (fun _ _ z => Or.inr z.1)
  have m1' : Moved p.stackSp.toNat 1500 (NewMarket p (Acc p arr 1) (Acc p arr 5)) p q :=
    m1.weaken (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => Or.inl z)
  have beyond : Beyond p arr 7 (FreshMarket p (Acc p arr 1) (Acc p arr 5)) := fun x z => beyond_market x (Or.inl z)
  refine ⟨absent, written_from e m1 beyond w, ?_, m1'.trans m2'⟩
  have f96 := field_at (o := 96) am (by decide)
  have n96 : (96 : UInt64).toNat = 96 := rfl
  have am1 := am.1
  refine (m2.r8 (by omega) (fun z => ?_)).trans byte
  have := z.1
  unfold MarketSet In at this; omega

/-! ### The two paths of a graduation -/

/-- An account with the length of a mint slot is not the one that does not exist yet. -/
theorem two_accounts {s : SvmState} {arr data program : UInt64} (e : Given s arr data program 7 220)
    (slot : s.readU64 (Acc s arr 4 + 80) = slotSize) (absent : Absent s (Acc s arr 5)) :
    (Acc s arr 4).toNat + extent ≤ (Acc s arr 5).toNat ∨ (Acc s arr 5).toNat + extent ≤ (Acc s arr 4).toNat := by
  rcases e.input.apart 4 5 (by decide) (by decide) with q | q
  · have q' : Acc s arr 4 = Acc s arr 5 := q
    rw [q', absent.1] at slot
    exact absurd slot (by decide)
  · exact q

/-- What the graduation of the curve that holds the slot writes. -/
def HolderSet (s : SvmState) (payer market slot : UInt64) (x : Nat) : Prop :=
  NewMarket s payer market x ∨ In slot 136 64 x ∨ In slot 232 8 x

theorem commitHolder_ok {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : commitHolder arr data (Acc s arr 4 + 88) program s = .ok u t) (e : Given s arr data program 7 220)
    (deep : 6000 ≤ s.stackSp.toNat) (sys : readPubkey s (Acc s arr 6 + 8) = Pubkey.zero)
    (leaves : SystemLeaves s (Acc s arr 1) (Acc s arr 5)) (slot : s.readU64 (Acc s arr 4 + 80) = slotSize) :
    Absent s (Acc s arr 5) ∧ Written s t arr data (Acc s arr 5) ∧ t.readU8 (Acc s arr 5 + 96) = s.readU8 (Acc s arr 4 + 97) ∧
      readPubkey t (Acc s arr 4 + 136) = Pubkey.zero ∧ readPubkey t (Acc s arr 4 + 168) = readPubkey s (Acc s arr 5 + 8) ∧
      t.readU64 (Acc s arr 4 + 232) = s.readU64 (data + 36) ∧
      Moved s.stackSp.toNat 1540 (HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have a4 := account_of e 4 (by decide)
  have a5 := account_of e 5 (by decide)
  have s1' := a4.1; have s2' := a4.2; have m1' := a5.1; have m2' := a5.2
  have f97 := field_at (o := 97) a4 (by decide)
  have f136 := field_at (o := 136) a4 (by decide)
  have f168 := field_at (o := 168) a4 (by decide)
  have f232 := field_at (o := 232) a4 (by decide)
  have n97 : (97 : UInt64).toNat = 97 := rfl
  have n136 : (136 : UInt64).toNat = 136 := rfl
  have n168 : (168 : UInt64).toNat = 168 := rfl
  have n232 : (232 : UInt64).toNat = 232 := rfl
  have o9 : Acc s arr 4 + 88 + Slot.instanceBump = Acc s arr 4 + 97 := by rw [UInt64.add_assoc]; rfl
  have o48 : Acc s arr 4 + 88 + Slot.fundingCurve = Acc s arr 4 + 136 := by rw [UInt64.add_assoc]; rfl
  have o80 : Acc s arr 4 + 88 + Slot.lastInstance = Acc s arr 4 + 168 := by rw [UInt64.add_assoc]; rfl
  have o144 : Acc s arr 4 + 88 + Slot.lastReleaseSeq = Acc s arr 4 + 232 := by rw [UInt64.add_assoc]; rfl
  unfold commitHolder at h
  obtain ⟨bump, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨v1, x1⟩ := load8_ok.mp h1
  rw [x1] at h
  rw [o9] at v1
  obtain ⟨m, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨absent, w, byte, m3⟩ := market_made h2 h3 e deep sys leaves
  have other := two_accounts e slot absent
  simp only [extent] at other
  have within : Within s arr 7 (NewMarket s (Acc s arr 1) (Acc s arr 5)) := beyond_market.within
  have l3 := m3.low; have r3 := m3.room
  have acc3 := acc_of e m3 within
  -- the funding curve is cleared
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  rw [o48] at h4
  have c4 : readPubkey s4 (Acc s arr 4 + 136) = Pubkey.zero ∧ Moved s.stackSp.toNat 0 (In (Acc s arr 4) 136 32) s3 s4 := by
    unfold clearKey at h4
    have at' (o : UInt64) (l : o.toNat ≤ 24) : (Acc s arr 4 + 136 + o).toNat = (Acc s arr 4).toNat + 136 + o.toNat := by
      rw [plus (by omega), f136, n136]
    have c8 := at' 8 (by decide); have c16 := at' 16 (by decide); have c24 := at' 24 (by decide)
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n16 : (16 : UInt64).toNat = 16 := rfl
    have n24 : (24 : UInt64).toNat = 24 := rfl
    simp only [bind_ok, store64_ok, UInt64.add_zero] at h4
    obtain ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩ := h4
    refine ⟨?_, (((write64_moved (p := Acc s arr 4 + 136) (by omega) (fun x a b _ => by unfold In; omega)).trans
      (write64_moved (p := Acc s arr 4 + 136 + 8) (by omega) (fun x a b _ => by unfold In; omega))).trans
      (write64_moved (p := Acc s arr 4 + 136 + 16) (by omega) (fun x a b _ => by unfold In; omega))).trans
      (write64_moved (p := Acc s arr 4 + 136 + 24) (by omega) (fun x a b _ => by unfold In; omega))⟩
    have w2 := wrote64 (s3.writeU64 (Acc s arr 4 + 136) 0) (p := Acc s arr 4 + 136 + 8) (v := 0) (by omega)
    have w3 := wrote64 ((s3.writeU64 (Acc s arr 4 + 136) 0).writeU64 (Acc s arr 4 + 136 + 8) 0) (p := Acc s arr 4 + 136 + 16) (v := 0)
      (by omega)
    have w4 := wrote64 (((s3.writeU64 (Acc s arr 4 + 136) 0).writeU64 (Acc s arr 4 + 136 + 8) 0).writeU64 (Acc s arr 4 + 136 + 16) 0)
      (p := Acc s arr 4 + 136 + 24) (v := 0) (by omega)
    simp only [readPubkey, Pubkey.zero, Pubkey.mk.injEq]
    refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
    · rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
    · rw [w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
    · rw [w4.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  obtain ⟨cleared, m4⟩ := c4
  -- the market is remembered
  obtain ⟨k5, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨v5, x5⟩ := keyAt_ok.mp h5
  rw [x5] at h
  have m34 : Moved s.stackSp.toNat 1540 (HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) s s4 :=
    ((m3.weaken (B := HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => Or.inl z)).trans
      (m4.weaken (B := HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) (Nat.le_refl _) (Nat.le_refl _)
        (fun x _ z => Or.inr (Or.inl (by unfold In at z ⊢; omega))))).weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)
  have beyond : Beyond s arr 7 (HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) := by
    intro x z
    rcases z with z | z | z
    · exact beyond_market x z
    · unfold In at z; exact ⟨4, by decide, by omega, by simp only [extent]; omega⟩
    · unfold In at z; exact ⟨4, by decide, by omega, by simp only [extent]; omega⟩
  have ek5 : k5 = Acc s arr 5 + 8 := by rw [v5]; exact congrArg (· + 8) (acc_of e m34 beyond.within 5 (by decide))
  rw [ek5] at h
  have key5 : readPubkey s4 (Acc s arr 5 + 8) = readPubkey s (Acc s arr 5 + 8) := key_kept e m34 beyond top (by decide)
  have k8 : (Acc s arr 5 + 8).toNat = (Acc s arr 5).toNat + 8 := field_at (o := 8) a5 (by decide)
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  rw [o80] at h6
  obtain ⟨copied, wc, kc, cc⟩ := copy_ok h6 (by omega) (by omega) (by omega)
  have m6 : Moved s.stackSp.toNat 0 (In (Acc s arr 4) 168 32) s4 s6 :=
    moved_of_wrote wc kc cc (fun x a b _ => by unfold In; omega)
  obtain ⟨sq, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨v7, x7⟩ := load64_ok.mp h7
  rw [x7] at h
  have m36 : Moved s.stackSp.toNat 1540 (HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) s s6 :=
    (m34.trans (m6.weaken (B := HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) (Nat.le_refl _) (Nat.le_refl _)
      (fun x _ z => Or.inr (Or.inl (by unfold In at z ⊢; omega))))).weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)
  have d36 : (data + 36).toNat = data.toNat + 36 := by
    have := e.data.2.1
    have n : (36 : UInt64).toNat = 36 := rfl
    exact plus (by omega)
  have sq' : sq = s.readU64 (data + 36) :=
    v7.trans (data_kept64 e m36 beyond.within (o := 0) (by omega) (by omega))
  have k7 : t = s6.writeU64 (Acc s arr 4 + 232) sq := by rw [store64_ok.mp h]; exact congrArg (fun q => s6.writeU64 q sq) o144
  have m7 : Moved s.stackSp.toNat 0 (In (Acc s arr 4) 232 8) s6 t := by
    rw [k7]; exact write64_moved (by omega) (fun x a b _ => by unfold In; omega)
  have all : Moved s.stackSp.toNat 1540 (HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) s t :=
    (m36.trans (m7.weaken (B := HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4)) (Nat.le_refl _) (Nat.le_refl _)
      (fun x _ z => Or.inr (Or.inr z)))).weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)
  have after : Moved s.stackSp.toNat 0 (In (Acc s arr 4) 136 104) s3 t :=
    ((m4.weaken (B := In (Acc s arr 4) 136 104) (Nat.le_refl _) (Nat.le_refl _) (fun x _ z => by unfold In at z ⊢; omega)).trans
      (m6.weaken (B := In (Acc s arr 4) 136 104) (Nat.le_refl _) (Nat.le_refl _) (fun x _ z => by unfold In at z ⊢; omega))).trans
      (m7.weaken (B := In (Acc s arr 4) 136 104) (Nat.le_refl _) (Nat.le_refl _) (fun x _ z => by unfold In at z ⊢; omega))
  -- the slot and the market are different accounts, so the record stands
  have low : s.stackSp.toNat ≤ (Acc s arr 5).toNat :=
    Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans e.input.high a5.1))
  have stays (o : UInt64) (len : Nat) (l : o.toNat + len ≤ 400) :
      ∀ x, (Acc s arr 5 + o).toNat ≤ x → x < (Acc s arr 5 + o).toNat + len → ¬ In (Acc s arr 4) 136 104 x := by
    intro x a b z
    have := field_at (o := o) a5 (by omega)
    unfold In at z; omega
  have key (o : UInt64) (l : o.toNat ≤ 328) : readPubkey t (Acc s arr 5 + o) = readPubkey s3 (Acc s arr 5 + o) := by
    have := field_at (o := o) a5 (by omega)
    exact after.key (by omega) (by omega) (stays o 32 (by omega))
  have word (o : UInt64) (l : o.toNat ≤ 384) : t.readU64 (Acc s arr 5 + o) = s3.readU64 (Acc s arr 5 + o) := by
    have := field_at (o := o) a5 (by omega)
    exact after.r64 (by omega) (by omega) (stays o 8 (by omega))
  have half : t.readU16 (Acc s arr 5 + 98) = s3.readU16 (Acc s arr 5 + 98) := by
    have := field_at (o := 98) a5 (by decide)
    have n : (98 : UInt64).toNat = 98 := rfl
    exact after.r16 (by omega) (by omega) (stays 98 2 (by decide))
  have byte' : t.readU8 (Acc s arr 5 + 96) = s3.readU8 (Acc s arr 5 + 96) := by
    have f := field_at (o := 96) a5 (by decide)
    have n : (96 : UInt64).toNat = 96 := rfl
    exact after.r8 (by omega) (stays 96 1 (by decide) _ (Nat.le_refl _) (by omega))
  have record : Written s t arr data (Acc s arr 5) :=
    ⟨(word 88 (by decide)).trans w.magic, half.trans w.epoch, (key 104 (by decide)).trans w.mint, (key 136 (by decide)).trans w.release,
      (key 168 (by decide)).trans w.marketKey, (key 200 (by decide)).trans w.aux, (key 232 (by decide)).trans w.pool,
      (key 264 (by decide)).trans w.shareMint, (key 296 (by decide)).trans w.evidence, (key 328 (by decide)).trans w.curve,
      (word 360 (by decide)).trans w.releaseSeq, (word 368 (by decide)).trans w.committedSlot, (word 384 (by decide)).trans w.unitId⟩
  have bumped : t.readU8 (Acc s arr 5 + 96) = s.readU8 (Acc s arr 4 + 97) := byte'.trans (byte.trans v1)
  have zeroed : readPubkey t (Acc s arr 4 + 136) = Pubkey.zero := by
    have rest : Moved s.stackSp.toNat 0 (In (Acc s arr 4) 168 72) s4 t :=
      (m6.weaken (B := In (Acc s arr 4) 168 72) (Nat.le_refl _) (Nat.le_refl _) (fun x _ z => by unfold In at z ⊢; omega)).trans
        (m7.weaken (B := In (Acc s arr 4) 168 72) (Nat.le_refl _) (Nat.le_refl _) (fun x _ z => by unfold In at z ⊢; omega))
    exact (rest.key (by omega) (by omega) (fun x a b z => by unfold In at z; omega)).trans cleared
  have remembered : readPubkey t (Acc s arr 4 + 168) = readPubkey s (Acc s arr 5 + 8) := by
    refine (m7.key (by omega) (by omega) (fun x a b z => ?_)).trans (copied.trans key5)
    unfold In at z; omega
  exact ⟨absent, record, bumped, zeroed, remembered, by rw [k7, SvmState.readU64_writeU64_same, sq'], all⟩

theorem commitOvertaken_ok {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : commitOvertaken arr data program s = .ok u t) (e : Given s arr data program 7 220)
    (deep : 7000 ≤ s.stackSp.toNat) (sys : readPubkey s (Acc s arr 6 + 8) = Pubkey.zero)
    (leaves : SystemLeaves s (Acc s arr 1) (Acc s arr 5)) :
    Absent s (Acc s arr 5) ∧ Written s t arr data (Acc s arr 5) ∧
      Moved s.stackSp.toNat 1800 (NewMarket s (Acc s arr 1) (Acc s arr 5)) s t ∧
      CanonicalBump s program (marketSeeds s data) (t.readU8 (Acc s arr 5 + 96)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have within0 : Within s arr 7 Nowhere := fun _ z => z.elim
  unfold commitOvertaken at h
  obtain ⟨b, s1, al, h⟩ := bind_ok.mp h
  obtain ⟨eb, sp1, m1⟩ := alloc_moved (top := s.stackSp.toNat) al (by decide) (by simp; omega)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have l1 := m1.low; have r1 := m1.room
  have q1 : s1.stackSp.toNat = b.toNat := by rw [sp1]
  obtain ⟨_, s2, h2, h⟩ := bind_ok.mp h
  have dlo := e.data.1; have dlen := e.data.2.1; have plo := e.program.1; have phi := e.program.2.1
  obtain ⟨s2', v, m2, k2, found⟩ := bump_moved h2 (top := s.stackSp.toNat) (by omega) l1 hi (by omega) (by omega) (by omega) (by omega)
  have m2' : Moved s.stackSp.toNat 0 Nowhere s2' s2 := by
    rw [k2]
    have a1 := m2.low
    exact write8_moved (Or.inl (by omega))
  have m02 := (m1.trans m2).trans m2'
  have l2 := m02.low; have r2 := m02.room
  obtain ⟨bump, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨v3, x3⟩ := load8_ok.mp h3
  rw [x3] at h
  obtain ⟨m, s4, h4, h⟩ := bind_ok.mp h
  have e2 : Given s2 arr data program 7 220 := entry_of e m02 within0 (by omega) l2
  have acc := acc_of e m02 within0
  have sys2 : readPubkey s2 (Acc s2 arr 6 + 8) = Pubkey.zero := by
    rw [acc 6 (by decide)]
    exact (same_key m02 top (account_of e 6 (by decide)) (by decide)).trans sys
  have leaves2 : SystemLeaves s2 (Acc s2 arr 1) (Acc s2 arr 5) := by
    rw [acc 1 (by decide), acc 5 (by decide)]; exact leaves.of m02.handler
  obtain ⟨absent, w, byte, m3⟩ := market_made h4 h e2 (by omega) sys2 leaves2
  have stored : s2.readU8 b = v := by rw [k2]; simp [SvmState.readU8, SvmState.writeU8]
  rw [acc 5 (by decide), v3, UInt64.add_zero, stored] at byte
  have canonical : CanonicalBump s program (marketSeeds s data) v :=
    (canonical_back e (by decide) m1 within0).2 found
  rw [acc 5 (by decide)] at absent w
  rw [acc 1 (by decide), acc 5 (by decide)] at m3
  have a5 := account_of e 5 (by decide)
  refine ⟨?_, written_from e m02 (fun _ z => z.elim) w, ((m02.quiet).trans (m3.weaken l2 (Nat.le_refl _)
    (fun _ hx z => z.imp (fun z => z.imp (m02.created_before hx) id) id))).weaken
    (Nat.le_refl _) (by decide) (fun _ _ z => z), by rw [byte]; exact canonical⟩
  unfold Absent at absent ⊢
  rwa [same_word m02 top a5 (by decide), same_key m02 top a5 (by decide)] at absent

/-! ### CommitGraduation: the handler -/

/-- What a successful `commitGraduation` checked and wrote. Accounts: 0 the signing curve, 1 payer, 2 config,
    3 release, 4 mint slot, 5 the new market record, 6 system program. -/
structure Committed (s t : SvmState) (arr data program : UInt64) : Prop where
  config : IsRecord s (Acc s arr 2) program configSize configMagic
  headed : readPubkey s (Acc s arr 2 + 176) ≠ Pubkey.zero
  curveSigned : s.readU8 (Acc s arr 0 + 1) ≠ 0
  payerSigned : s.readU8 (Acc s arr 1 + 1) ≠ 0
  payerWritable : s.readU8 (Acc s arr 1 + 2) ≠ 0
  slotWritable : s.readU8 (Acc s arr 4 + 2) ≠ 0
  marketWritable : s.readU8 (Acc s arr 5 + 2) ≠ 0
  slot : IsRecord s (Acc s arr 4) program slotSize slotMagic
  slotMint : readPubkey s (Acc s arr 4 + 104) = readPubkey s (data + 1)
  release : IsRecord s (Acc s arr 3) program releaseSize releaseMagic
  activated : s.readU8 (Acc s arr 3 + 113) = statusActivated
  sequence : s.readU64 (Acc s arr 3 + 96) = s.readU64 (data + 36)
  countRoom : s.readU32 (Acc s arr 4 + 100) ≠ 0xffffffff
  absent : Absent s (Acc s arr 5)
  record : Written s t arr data (Acc s arr 5)
  counted : t.readU32 (Acc s arr 4 + 100) = s.readU32 (Acc s arr 4 + 100) + 1
  /-- The resolved flag of the new record is not written: it is zero afterwards if it was zero before. -/
  resolved : s.readU8 (Acc s arr 5 + 97) = 0 → t.readU8 (Acc s arr 5 + 97) = 0
  /-- Nor is the byte of the emptied flag. -/
  emptied : s.readU8 (Acc s arr 5 + 100) = 0 → t.readU8 (Acc s arr 5 + 100) = 0
  path :
    (readPubkey s (Acc s arr 4 + 136) = readPubkey s (Acc s arr 0 + 8) ∧ s.readU16 (Acc s arr 4 + 98) = s.readU16 (data + 33) ∧
      t.readU8 (Acc s arr 5 + 96) = s.readU8 (Acc s arr 4 + 97) ∧ readPubkey t (Acc s arr 4 + 136) = Pubkey.zero ∧
      readPubkey t (Acc s arr 4 + 168) = readPubkey s (Acc s arr 5 + 8) ∧ t.readU64 (Acc s arr 4 + 232) = s.readU64 (data + 36) ∧
      Moved s.stackSp.toNat 3000 (fun x => HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4) x ∨ In (Acc s arr 4) 100 4 x) s t) ∨
    (readPubkey s (Acc s arr 4 + 136) ≠ readPubkey s (Acc s arr 0 + 8) ∧ s.readU16 (data + 33) < s.readU16 (Acc s arr 4 + 98) ∧
      CanonicalBump s program (marketSeeds s data) (t.readU8 (Acc s arr 5 + 96)) ∧
      Moved s.stackSp.toNat 3000 (fun x => NewMarket s (Acc s arr 1) (Acc s arr 5) x ∨ In (Acc s arr 4) 100 4 x) s t)

/-- **CommitGraduation.** A successful run of the handler the program is compiled from. -/
theorem commitGraduation_writes {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : commitGraduation arr data program s = .ok u t) (e : Given s arr data program 7 220) (deep : 8192 ≤ s.stackSp.toNat)
    (leaves : SystemLeaves s (Acc s arr 1) (Acc s arr 5)) : Committed s t arr data program := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) e.input.high)
  have hi : s.stackSp.toNat < 2 ^ 63 := by omega
  have dlen := e.data.2.1; have dlo := e.data.1
  have data1 : (data + 1).toNat = data.toNat + 1 := by
    have n : (1 : UInt64).toNat = 1 := rfl
    exact plus (by omega)
  have data33 : (data + 33).toNat = data.toNat + 33 := by
    have n : (33 : UInt64).toNat = 33 := rfl
    exact plus (by omega)
  have data36 : (data + 36).toNat = data.toNat + 36 := by
    have n : (36 : UInt64).toNat = 36 := rfl
    exact plus (by omega)
  have a0 := account_of e 0 (by decide)
  have a1 := account_of e 1 (by decide)
  have a2 := account_of e 2 (by decide)
  have a3 := account_of e 3 (by decide)
  have a4 := account_of e 4 (by decide)
  have a5 := account_of e 5 (by decide)
  have a6 := account_of e 6 (by decide)
  have within0 : Within s arr 7 Nowhere := fun _ z => z.elim
  unfold commitGraduation at h
  obtain ⟨cfgA, s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨v1, x1⟩ := acc_ok.mp h1
  rw [x1] at h
  have e1 : cfgA = Acc s arr 2 := v1
  rw [e1] at h
  obtain ⟨cfg, s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨-, crec, chead, m2⟩ := active_ok h2 (top := s.stackSp.toNat) a2 (by omega) (Nat.le_refl _) top
  have acc2 := acc_of e m2 within0
  have l2 := m2.low; have r2 := m2.room
  obtain ⟨curve, s3, h3, h⟩ := bind_ok.mp h
  obtain ⟨v3, x3⟩ := acc_ok.mp h3
  rw [x3] at h
  have e3 : curve = Acc s arr 0 := by rw [v3]; exact acc2 0 (by decide)
  rw [e3] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok.mp h
  obtain ⟨signed, m4⟩ := curve_ok h4 (top := s.stackSp.toNat) (by omega) l2 hi
  have m24 := m2.trans m4
  have acc4 := acc_of e m24 within0
  obtain ⟨payer, s5, h5, h⟩ := bind_ok.mp h
  obtain ⟨v5, x5⟩ := acc_ok.mp h5
  rw [x5] at h
  have e5 : payer = Acc s arr 1 := by rw [v5]; exact acc4 1 (by decide)
  rw [e5] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok.mp h
  obtain ⟨x6, psig, pwr⟩ := payer_ok h6
  rw [x6] at h
  obtain ⟨slotA, s7, h7, h⟩ := bind_ok.mp h
  obtain ⟨v7, x7⟩ := acc_ok.mp h7
  rw [x7] at h
  have e7 : slotA = Acc s arr 4 := by rw [v7]; exact acc4 4 (by decide)
  rw [e7] at h
  obtain ⟨_, s8, h8, h⟩ := bind_ok.mp h
  obtain ⟨x8, swr⟩ := writableReq_ok h8
  rw [x8] at h
  obtain ⟨mkA, s9, h9, h⟩ := bind_ok.mp h
  obtain ⟨v9, x9⟩ := acc_ok.mp h9
  rw [x9] at h
  have e9 : mkA = Acc s arr 5 := by rw [v9]; exact acc4 5 (by decide)
  rw [e9] at h
  obtain ⟨_, s10, h10, h⟩ := bind_ok.mp h
  obtain ⟨x10, mwr⟩ := writableReq_ok h10
  rw [x10] at h
  obtain ⟨sysA, s11, h11, h⟩ := bind_ok.mp h
  obtain ⟨v11, x11⟩ := acc_ok.mp h11
  rw [x11] at h
  have e11 : sysA = Acc s arr 6 := by rw [v11]; exact acc4 6 (by decide)
  rw [e11] at h
  obtain ⟨_, s12, h12, h⟩ := bind_ok.mp h
  obtain ⟨x12, syszero⟩ := system_ok h12
  rw [x12] at h
  obtain ⟨slotB, s13, h13, h⟩ := bind_ok.mp h
  obtain ⟨v13, x13⟩ := acc_ok.mp h13
  rw [x13] at h
  have e13 : slotB = Acc s arr 4 := by rw [v13]; exact acc4 4 (by decide)
  rw [e13] at h
  obtain ⟨d, s14, h14, h⟩ := bind_ok.mp h
  have l4 := m24.low; have r4 := m24.room
  obtain ⟨ed, srec, smint, m14⟩ := slotMint_ok h14 (top := s.stackSp.toNat) a4 ⟨by omega, by omega⟩ (by omega) l4 top
  rw [ed] at h
  have m4e := m24.trans m14
  have acce := acc_of e m4e within0
  have le := m4e.low; have re := m4e.room
  obtain ⟨_, s15, h15, h⟩ := bind_ok.mp h
  obtain ⟨x15, holder, over⟩ := reservedEpoch_ok h15
  rw [x15] at h
  have arr3 : s14.readU64 (arr + 8 * 3) = Acc s arr 3 := acce 3 (by decide)
  have arr0 : s14.readU64 (arr + 8 * 0) = Acc s arr 0 := acce 0 (by decide)
  obtain ⟨_, s16, h16, h⟩ := bind_ok.mp h
  obtain ⟨rrec, ract, rseq, m16⟩ := activatedRelease_ok h16 (top := s.stackSp.toNat) (by rw [arr3]; exact a3) ⟨by omega, by omega⟩
    (by omega) le top
  rw [arr3] at rrec ract rseq
  have m06 := m4e.trans m16
  have acc6' := acc_of e m06 within0
  have l6 := m06.low; have r6 := m06.room
  have o10 : Acc s arr 4 + 88 + 10 = Acc s arr 4 + 98 := by rw [UInt64.add_assoc]; rfl
  have o12 : Acc s arr 4 + 88 + Slot.committed = Acc s arr 4 + 100 := by rw [UInt64.add_assoc]; rfl
  have o48 : Acc s arr 4 + 88 + 48 = Acc s arr 4 + 136 := by rw [UInt64.add_assoc]; rfl
  have o48' : Acc s arr 4 + 88 + Slot.fundingCurve = Acc s arr 4 + 136 := o48
  have o16 : Acc s arr 4 + 88 + 16 = Acc s arr 4 + 104 := by rw [UInt64.add_assoc]; rfl
  have f100 := field_at (o := 100) a4 (by decide)
  have n100 : (100 : UInt64).toNat = 100 := rfl
  have s1' := a4.1; have s2' := a4.2
  obtain ⟨count, s17, h17, h⟩ := bind_ok.mp h
  obtain ⟨v17, x17⟩ := load32_ok.mp h17
  rw [x17] at h
  rw [o12] at v17
  have ecount : count = s.readU32 (Acc s arr 4 + 100) := v17.trans (m06.r32 (by omega) (by omega) (fun _ _ _ z => z))
  obtain ⟨_, s18, h18, h⟩ := bind_ok.mp h
  obtain ⟨c18, x18⟩ := require_ok.mp h18
  rw [x18] at h
  have croom : s.readU32 (Acc s arr 4 + 100) ≠ 0xffffffff := by rw [← ecount]; simpa using c18
  obtain ⟨kc, s19, h19, h⟩ := bind_ok.mp h
  obtain ⟨v19, x19⟩ := keyAt_ok.mp h19
  rw [x19] at h
  have ek : kc = Acc s arr 0 + 8 := by rw [v19]; exact congrArg (· + 8) (acc6' 0 (by decide))
  rw [ek] at h
  obtain ⟨same, s20, h20, h⟩ := bind_ok.mp h
  obtain ⟨v20, x20⟩ := (pubkeyEq_ok_iff ..).mp h20
  rw [x20] at h
  rw [o48'] at v20
  -- What was checked holds in the state the handler was entered with.
  have key4 (o : UInt64) (l : o.toNat ≤ 9000) := same_key (o := o) m4e top a4 l
  have half4 : s14.readU16 (Acc s arr 4 + 98) = s.readU16 (Acc s arr 4 + 98) := same_half m4e top a4 (by decide)
  have epoch : s14.readU16 (data + 33) = s.readU16 (data + 33) := m4e.r16 (by omega) (by omega) (fun _ _ _ z => z)
  have curve4 : readPubkey s14 (Acc s arr 0 + 8) = readPubkey s (Acc s arr 0 + 8) := same_key m4e top a0 (by decide)
  have held : readPubkey s16 (Acc s arr 4 + 136) = readPubkey s (Acc s arr 4 + 136) := same_key m06 top a4 (by decide)
  have curve6 : readPubkey s16 (Acc s arr 0 + 8) = readPubkey s (Acc s arr 0 + 8) := same_key m06 top a0 (by decide)
  rw [held, curve6] at v20
  rw [o48, o10, arr0, key4 136 (by decide), curve4, half4, epoch] at holder over
  have signed' : s.readU8 (Acc s arr 0 + 1) ≠ 0 := by rwa [same_byte m2 top a0 (by decide)] at signed
  have psig' : s.readU8 (Acc s arr 1 + 1) ≠ 0 := by rwa [same_byte m24 top a1 (by decide)] at psig
  have pwr' : s.readU8 (Acc s arr 1 + 2) ≠ 0 := by rwa [same_byte m24 top a1 (by decide)] at pwr
  have swr' : s.readU8 (Acc s arr 4 + 2) ≠ 0 := by rwa [same_byte m24 top a4 (by decide)] at swr
  have mwr' : s.readU8 (Acc s arr 5 + 2) ≠ 0 := by rwa [same_byte m24 top a5 (by decide)] at mwr
  have headed : readPubkey s (Acc s arr 2 + 176) ≠ Pubkey.zero := by
    have o : Acc s arr 2 + 88 + 88 = Acc s arr 2 + 176 := by rw [UInt64.add_assoc]; rfl
    rwa [o] at chead
  have slotRec : IsRecord s (Acc s arr 4) program slotSize slotMagic := by
    have plo := e.program.1; have plen := e.program.2.1
    refine ⟨?_, ?_, ?_⟩
    · have r := srec.1
      rwa [same_key m24 top a4 (by decide), m24.key plo (by omega) (fun _ _ _ z => z)] at r
    · have r := srec.2.1; rwa [same_word m24 top a4 (by decide)] at r
    · have r := srec.2.2; rwa [same_word m24 top a4 (by decide)] at r
  have minted : readPubkey s (Acc s arr 4 + 104) = readPubkey s (data + 1) := by
    rw [o16, same_key m24 top a4 (by decide), m24.key (by omega) (by omega) (fun _ _ _ z => z)] at smint
    exact smint
  have releaseRec : IsRecord s (Acc s arr 3) program releaseSize releaseMagic := by
    have plo := e.program.1; have plen := e.program.2.1
    refine ⟨?_, ?_, ?_⟩
    · have r := rrec.1
      rwa [same_key m4e top a3 (by decide), m4e.key plo (by omega) (fun _ _ _ z => z)] at r
    · have r := rrec.2.1; rwa [same_word m4e top a3 (by decide)] at r
    · have r := rrec.2.2; rwa [same_word m4e top a3 (by decide)] at r
  have activated : s.readU8 (Acc s arr 3 + 113) = statusActivated := by rwa [same_byte m4e top a3 (by decide)] at ract
  have sequence : s.readU64 (Acc s arr 3 + 96) = s.readU64 (data + 36) := by
    rwa [same_word m4e top a3 (by decide), m4e.r64 (by omega) (by omega) (fun _ _ _ z => z)] at rseq
  have e6 : Given s16 arr data program 7 220 := entry_of e m06 within0 (by omega) l6
  have sys6 : readPubkey s16 (Acc s16 arr 6 + 8) = Pubkey.zero := by
    rw [acc6' 6 (by decide)]
    exact (same_key m06 top a6 (by decide)).trans (by rwa [same_key m24 top a6 (by decide)] at syszero)
  have leaves6 : SystemLeaves s16 (Acc s16 arr 1) (Acc s16 arr 5) := by
    rw [acc6' 1 (by decide), acc6' 5 (by decide)]; exact leaves.of m06.handler
  have slot6 : s16.readU64 (Acc s16 arr 4 + 80) = slotSize := by
    rw [acc6' 4 (by decide), same_word m06 top a4 (by decide)]; exact slotRec.2.1
  have absent_of : Absent s16 (Acc s arr 5) → Absent s (Acc s arr 5) := by
    intro a
    unfold Absent at a ⊢
    rwa [same_word m06 top a5 (by decide), same_key m06 top a5 (by decide)] at a
  have data33' : s16.readU16 (data + 33) = s.readU16 (data + 33) := m06.r16 (by omega) (by omega) (fun _ _ _ z => z)
  have m06' : Moved s.stackSp.toNat 800 Nowhere s s16 := m06.weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)
  -- the last store: the counter of the slot
  have counter {v w : SvmState} {x : Unit} (g : storeU32 (Acc s arr 4 + 88) Slot.committed (count + 1) v = .ok x w) :
      w = v.writeU32 (Acc s arr 4 + 100) (count + 1) ∧ Moved s.stackSp.toNat 0 (In (Acc s arr 4) 100 4) v w := by
    have k : w = v.writeU32 (Acc s arr 4 + 100) (count + 1) := by
      rw [store32_ok.mp g]; exact congrArg (fun q => v.writeU32 q (count + 1)) o12
    refine ⟨k, ?_⟩
    rw [k]; exact write32_moved (by omega) (fun x a b _ => by unfold In; omega)
  have market_stays {v w : SvmState} (c : Moved s.stackSp.toNat 0 (In (Acc s arr 4) 100 4) v w)
      (apart : (Acc s arr 4).toNat + extent ≤ (Acc s arr 5).toNat ∨ (Acc s arr 5).toNat + extent ≤ (Acc s arr 4).toNat)
      (r : Written s v arr data (Acc s arr 5)) :
      Written s w arr data (Acc s arr 5) ∧ w.readU8 (Acc s arr 5 + 96) = v.readU8 (Acc s arr 5 + 96) := by
    have low : s.stackSp.toNat ≤ (Acc s arr 5).toNat :=
      Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans e.input.high a5.1))
    have b1 := a5.2
    simp only [extent] at apart
    have stays (o : UInt64) (len : Nat) (l : o.toNat + len ≤ 400) :
        ∀ x, (Acc s arr 5 + o).toNat ≤ x → x < (Acc s arr 5 + o).toNat + len → ¬ In (Acc s arr 4) 100 4 x := by
      intro x a b z
      have := field_at (o := o) a5 (by omega)
      unfold In at z; omega
    have key (o : UInt64) (l : o.toNat ≤ 328) : readPubkey w (Acc s arr 5 + o) = readPubkey v (Acc s arr 5 + o) := by
      have := field_at (o := o) a5 (by omega)
      exact c.key (by omega) (by omega) (stays o 32 (by omega))
    have word (o : UInt64) (l : o.toNat ≤ 384) : w.readU64 (Acc s arr 5 + o) = v.readU64 (Acc s arr 5 + o) := by
      have := field_at (o := o) a5 (by omega)
      exact c.r64 (by omega) (by omega) (stays o 8 (by omega))
    have half : w.readU16 (Acc s arr 5 + 98) = v.readU16 (Acc s arr 5 + 98) := by
      have := field_at (o := 98) a5 (by decide)
      have n : (98 : UInt64).toNat = 98 := rfl
      exact c.r16 (by omega) (by omega) (stays 98 2 (by decide))
    have byte : w.readU8 (Acc s arr 5 + 96) = v.readU8 (Acc s arr 5 + 96) := by
      have f := field_at (o := 96) a5 (by decide)
      have n : (96 : UInt64).toNat = 96 := rfl
      exact c.r8 (by omega) (stays 96 1 (by decide) _ (Nat.le_refl _) (by omega))
    exact ⟨⟨(word 88 (by decide)).trans r.magic, half.trans r.epoch, (key 104 (by decide)).trans r.mint,
      (key 136 (by decide)).trans r.release, (key 168 (by decide)).trans r.marketKey, (key 200 (by decide)).trans r.aux,
      (key 232 (by decide)).trans r.pool, (key 264 (by decide)).trans r.shareMint, (key 296 (by decide)).trans r.evidence,
      (key 328 (by decide)).trans r.curve, (word 360 (by decide)).trans r.releaseSeq, (word 368 (by decide)).trans r.committedSlot,
      (word 384 (by decide)).trans r.unitId⟩, byte⟩
  have at97 := field_at (o := 97) a5 (by decide)
  have n97 : (97 : UInt64).toNat = 97 := rfl
  have low5 : s.stackSp.toNat ≤ (Acc s arr 5 + 97).toNat := by
    have q : s.stackSp.toNat ≤ (Acc s arr 5).toNat :=
      Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans e.input.high a5.1))
    omega
  have untouched97 (zero : s.readU8 (Acc s arr 5 + 97) = 0) : ¬ NewMarket s (Acc s arr 1) (Acc s arr 5) (Acc s arr 5 + 97).toNat := by
    intro z
    have p : (Acc s arr 1).toNat = (Acc s arr 5).toNat ∨ (Acc s arr 1).toNat + 10328 ≤ (Acc s arr 5).toNat ∨
        (Acc s arr 5).toNat + 10328 ≤ (Acc s arr 1).toNat := by
      rcases e.input.apart 1 5 (by decide) (by decide) with p | p
      · exact Or.inl (congrArg UInt64.toNat p)
      · exact Or.inr p
    rcases z with ((z | z) | z) | z
    · unfold Header at z; omega
    · exact not_dirty zero z
    · unfold In at z; omega
    · unfold MarketSet In at z; omega
  have at100 := field_at (o := 100) a5 (by decide)
  have n100 : (100 : UInt64).toNat = 100 := rfl
  have low5 : s.stackSp.toNat ≤ (Acc s arr 5 + 100).toNat := by
    have q : s.stackSp.toNat ≤ (Acc s arr 5).toNat :=
      Nat.le_trans e.input.low (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans e.input.high a5.1))
    omega
  have untouched100 (zero : s.readU8 (Acc s arr 5 + 100) = 0) : ¬ NewMarket s (Acc s arr 1) (Acc s arr 5) (Acc s arr 5 + 100).toNat := by
    intro z
    have p : (Acc s arr 1).toNat = (Acc s arr 5).toNat ∨ (Acc s arr 1).toNat + 10328 ≤ (Acc s arr 5).toNat ∨
        (Acc s arr 5).toNat + 10328 ≤ (Acc s arr 1).toNat := by
      rcases e.input.apart 1 5 (by decide) (by decide) with p | p
      · exact Or.inl (congrArg UInt64.toNat p)
      · exact Or.inr p
    rcases z with ((z | z) | z) | z
    · unfold Header at z; omega
    · exact not_dirty zero z
    · unfold In at z; omega
    · unfold MarketSet In at z; omega
  cases same with
  | true =>
    have eq : readPubkey s (Acc s arr 4 + 136) = readPubkey s (Acc s arr 0 + 8) := of_decide_eq_true v20.symm
    simp only [↓reduceIte] at h
    obtain ⟨_, s21, h21, h⟩ := bind_ok.mp h
    rw [← acc6' 4 (by decide)] at h21
    obtain ⟨absent, w, byte, zeroed, remembered, seq, m21⟩ := commitHolder_ok h21 e6 (by omega) sys6 leaves6 slot6
    rw [acc6' 5 (by decide)] at absent w byte remembered
    rw [acc6' 4 (by decide)] at byte zeroed remembered seq m21
    rw [acc6' 1 (by decide), acc6' 5 (by decide)] at m21
    obtain ⟨k, m22⟩ := counter h
    have absent' := absent_of absent
    have apart := two_accounts e slotRec.2.1 absent'
    have beyond : Beyond s arr 7 Nowhere := fun _ z => z.elim
    have record := written_from e m06 beyond w
    obtain ⟨record', byte'⟩ := market_stays m22 apart record
    have all : Moved s.stackSp.toNat 3000 (fun x => HolderSet s (Acc s arr 1) (Acc s arr 5) (Acc s arr 4) x ∨ In (Acc s arr 4) 100 4 x) s t :=
      (((m06'.quiet).trans (m21.weaken (top' := s.stackSp.toNat) l6 (Nat.le_refl _) (fun _ hx z => Or.inl (z.imp
        (fun z => z.imp (fun z => z.imp (m06'.created_before hx) id) id) id)))).trans
        (m22.weaken (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => Or.inr z))).weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)
    have flag : s.readU8 (Acc s arr 5 + 97) = 0 → t.readU8 (Acc s arr 5 + 97) = 0 := by
      intro zero
      have both := apart
      simp only [extent] at both
      refine (all.r8 (by omega) (fun z => ?_)).trans zero
      rcases z with (z | z | z) | z
      · exact untouched97 zero z
      all_goals (unfold In at z; omega)
    have flag100 : s.readU8 (Acc s arr 5 + 100) = 0 → t.readU8 (Acc s arr 5 + 100) = 0 := by
      intro zero
      have both := apart
      simp only [extent] at both
      refine (all.r8 (by omega) (fun z => ?_)).trans zero
      rcases z with (z | z | z) | z
      · exact untouched100 zero z
      all_goals (unfold In at z; omega)
    have f136 := field_at (o := 136) a4 (by decide)
    have f168 := field_at (o := 168) a4 (by decide)
    have f232 := field_at (o := 232) a4 (by decide)
    have f97 := field_at (o := 97) a4 (by decide)
    have n97 : (97 : UInt64).toNat = 97 := rfl
    have n136 : (136 : UInt64).toNat = 136 := rfl
    have n168 : (168 : UInt64).toNat = 168 := rfl
    have n232 : (232 : UInt64).toNat = 232 := rfl
    have before97 : s16.readU8 (Acc s arr 4 + 97) = s.readU8 (Acc s arr 4 + 97) := same_byte m06 top a4 (by decide)
    refine ⟨crec, headed, signed', psig', pwr', swr', mwr', slotRec, minted, releaseRec, activated, sequence, croom, absent', record',
      by rw [k, LeanSVM.Verify.readU32_writeU32_same, ecount], flag, flag100, Or.inl ⟨eq, holder eq, byte'.trans (byte.trans before97), ?_, ?_, ?_,
        all⟩⟩
    · exact (m22.key (by omega) (by omega) (fun x a b z => by unfold In at z; omega)).trans zeroed
    · refine (m22.key (by omega) (by omega) (fun x a b z => by unfold In at z; omega)).trans (remembered.trans ?_)
      exact same_key m06 top a5 (by decide)
    · refine (m22.r64 (by omega) (by omega) (fun x a b z => by unfold In at z; omega)).trans (seq.trans ?_)
      exact m06.r64 (by omega) (by omega) (fun _ _ _ z => z)
  | false =>
    have ne : readPubkey s (Acc s arr 4 + 136) ≠ readPubkey s (Acc s arr 0 + 8) := of_decide_eq_false v20.symm
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, s21, h21, h⟩ := bind_ok.mp h
    obtain ⟨absent, w, m21, found⟩ := commitOvertaken_ok h21 e6 (by omega) sys6 leaves6
    rw [acc6' 5 (by decide)] at absent w found
    rw [acc6' 1 (by decide), acc6' 5 (by decide)] at m21
    obtain ⟨k, m22⟩ := counter h
    have absent' := absent_of absent
    have apart := two_accounts e slotRec.2.1 absent'
    have beyond : Beyond s arr 7 Nowhere := fun _ z => z.elim
    have record := written_from e m06 beyond w
    obtain ⟨record', byte'⟩ := market_stays m22 apart record
    have canonical : CanonicalBump s program (marketSeeds s data) (t.readU8 (Acc s arr 5 + 96)) := by
      rw [byte']; exact (canonical_back e (by decide) m06' within0).2 found
    have all : Moved s.stackSp.toNat 3000 (fun x => NewMarket s (Acc s arr 1) (Acc s arr 5) x ∨ In (Acc s arr 4) 100 4 x) s t :=
      (((m06'.quiet).trans (m21.weaken (top' := s.stackSp.toNat) l6 (Nat.le_refl _) (fun _ hx z => Or.inl (z.imp
        (fun z => z.imp (m06'.created_before hx) id) id)))).trans
        (m22.weaken (Nat.le_refl _) (Nat.le_refl _) (fun _ _ z => Or.inr z))).weaken (Nat.le_refl _) (by decide) (fun _ _ z => z)
    have flag : s.readU8 (Acc s arr 5 + 97) = 0 → t.readU8 (Acc s arr 5 + 97) = 0 := by
      intro zero
      have both := apart
      simp only [extent] at both
      refine (all.r8 (by omega) (fun z => ?_)).trans zero
      rcases z with z | z
      · exact untouched97 zero z
      · unfold In at z; omega
    have flag100 : s.readU8 (Acc s arr 5 + 100) = 0 → t.readU8 (Acc s arr 5 + 100) = 0 := by
      intro zero
      have both := apart
      simp only [extent] at both
      refine (all.r8 (by omega) (fun z => ?_)).trans zero
      rcases z with z | z
      · exact untouched100 zero z
      · unfold In at z; omega
    exact ⟨crec, headed, signed', psig', pwr', swr', mwr', slotRec, minted, releaseRec, activated, sequence, croom, absent', record',
      by rw [k, LeanSVM.Verify.readU32_writeU32_same, ecount], flag, flag100, Or.inr ⟨ne, over ne, canonical, all⟩⟩

end PerpUpG0004.RegisterCommit
