/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A reservation and its one use: what a reservation's calls can touch, what it asks of Core, and what a graduation asks of
  the market it takes.

  Called programs are not modelled. What their calls leave alone follows from the runtime (`CallFrame.call_outside`), if
  the accounts lie beside each other (`Spaced`) and the state records their lengths (`Lengths`).
-/
import PerpUpG0004.GraduationMoney

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.ReservationProofs

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
  PerpUpG0004.GraduationProofs PerpUpG0004.CallFrame PerpUpG0004.GraduationMoney

/-! ### The ten accounts of `ReserveMarket` -/

/-- The list of accounts is on the stack in use, and every entry is an account; two are one or lie apart. -/
structure Ten (s : SvmState) (arr : UInt64) : Prop where
  input : Input s arr 10
  distinct : ∀ i j : UInt64, i.toNat < 10 → j.toNat < 10 → s.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * j) → i = j
  room : 10000 ≤ s.stackSp.toNat
  top : s.stackSp.toNat < ACC_MEM_LO.toNat

theorem ten_slot {s : SvmState} {arr i : UInt64} (a : Ten s arr) (li : i.toNat < 10) :
    s.stackSp.toNat ≤ (arr + 8 * i).toNat ∧ (arr + 8 * i).toNat + 8 ≤ ACC_MEM_LO.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have x := a.input.low; have y := a.input.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  omega

theorem Ten.same {K : UInt64 → Prop} {k : Nat} {s t : SvmState} {arr i : UInt64} (a : Ten s arr) (f : Frame K k s t) (li : i.toNat < 10) :
    t.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := f.word (ten_slot a li).1 (ten_slot a li).2

/-! ### The calls of the creation -/

/-- Writing into the block that was just allocated leaves it a block that was just allocated. -/
theorem uses_wrote {k a n : Nat} {s t u : SvmState} (us : Uses k s t) (w : Wrote a n t u) (h : a + n ≤ s.stackSp.toNat) : Uses k s u :=
  ⟨fun x l => (w.mem x (by omega)).trans (us.mem x l), by rw [w.sp]; exact us.low, by rw [w.sp]; exact us.room,
    w.calls.trans us.calls⟩

/-- A transfer of lamports by the System program. -/
theorem system_transfer_frame {program source target : UInt64} {lamports : UInt64} {u : Unit} {s t : SvmState}
    (room : 200 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account source) (a2 : Account target)
    (h : systemTransfer program source target lamports s = .ok u t) : Frame (fun y => y ∈ [source, target]) 200 s t := by
  unfold systemTransfer at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (200 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (200 : UInt64).toNat = 200 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 200 < 2 ^ 64 := by omega
  have q : (buf + 184).toNat = buf.toNat + 184 := plus (by simp; omega)
  have o0 : (0 : UInt64).toNat = 0 := rfl
  have o4 : (4 : UInt64).toNat = 4 := rfl
  nx _x v1 d1 at h hh
  obtain rfl := store32_ok.mp d1
  have us1 := uses_wrote us (in32 (p := buf + 184) (o := 0) (v := 2) (n := 16) (s := s0) (by decide) (by omega)) (by omega)
  nx _x v2 d2 at h hh
  obtain rfl := store64_ok.mp d2
  have us2 := uses_wrote us1 (in64 (p := buf + 184) (o := 4) (v := lamports) (n := 16) (s := s0.writeU32 (buf + 184 + 0) 2)
    (by decide) (by omega)) (by omega)
  nx _x v3 m1 at h hh
  nx _x v4 m2 at h hh
  nx _x v5 i1 at h hh
  nx _x v6 i2 at h hh
  nx _x v7 hd at h hh
  have r : Rest buf 184 200 v6 v6 := .refl
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have p40 : (buf + 40).toNat = buf.toNat + 40 := plus (n := 40) (by simp; omega)
  have p56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [UInt64.add_assoc]; exact plus (n := 56) (by simp; omega)
  have p72 : (buf + 72).toNat = buf.toNat + 72 := plus (n := 72) (by simp; omega)
  have p128 : (buf + 72 + 56).toNat = buf.toNat + 128 := by rw [UInt64.add_assoc]; exact plus (n := 128) (by simp; omega)
  have f : Filled ((s0.writeU32 (buf + 184 + 0) 2).writeU64 (buf + 184 + 4) lamports) v6 buf 72 184 [(source, 1, 1), (target, 1, 0)] := by
    obtain ⟨E1, W1⟩ := entry_ok m1 (by omega)
    obtain ⟨E2, W2⟩ := entry_ok m2 (by omega)
    obtain ⟨I1, W3⟩ := info_ok i1 (by omega)
    obtain ⟨I2, W4⟩ := info_ok i2 (by omega)
    have t2 := W2.touched; have t3 := W3.touched; have t4 := W4.touched
    have p136 : (buf + 72 + 8).toNat = buf.toNat + 80 := by rw [UInt64.add_assoc]; exact plus (n := 80) (by simp; omega)
    refine ⟨⟨⟨((E1.keep t2 (by omega) (fun x h => by omega)).keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega)
        (fun x h => by omega), t4.word I1 (by omega) (fun x h => by omega)⟩,
      ⟨(E2.keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega), I2⟩, trivial⟩,
      ⟨fun x h => ?_, W4.sp.trans (W3.sp.trans (W2.sp.trans W1.sp)), W4.calls.trans (W3.calls.trans (W2.calls.trans W1.calls))⟩⟩
    exact (W4.mem x (by omega)).trans ((W3.mem x (by omega)).trans ((W2.mem x (by omega)).trans (W1.mem x (by omega))))
  refine send_frame (b := buf) (i := 72) (cnt := 2) (n := 184) us2 e top f r hh rfl (by simp) h fun p m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ⟨by simp, a1⟩
  · exact ⟨by simp, a2⟩

/-- `Allocate` of the System program, signed by the address that is allocated. -/
theorem allocate_frame {program target size seeds : UInt64} {u : Unit} {s t : SvmState} (room : 128 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account target) (h : allocateSigned program target size seeds s = .ok u t) :
    Frame (fun y => y ∈ [target]) 128 s t := by
  unfold allocateSigned at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (128 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (128 : UInt64).toNat = 128 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 128 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 56 112 [] := .start
  nx _x v1 m1 at h hh
  nx _x v2 i1 at h hh
  have f1 := f0.add m1 i1 (a' := target) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have q : (buf + 112).toNat = buf.toNat + 112 := plus (by simp; omega)
  have q4 : (buf + 116).toNat = buf.toNat + 116 := plus (by simp; omega)
  have r : Rest buf 112 128 v2 v2 := .refl
  nx _x v3 d1 at h hh
  have r := r.wrote (stored32 d1 (by omega)) (by omega)
  nx _x v4 d2 at h hh
  have r := r.wrote (stored64 d2 (by omega)) (by omega)
  nx _x v5 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  refine send_frame (b := buf) (i := 56) (cnt := 1) (n := 112) us e top f1 r hh rfl (by simp) h fun p m => ?_
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  subst m
  exact ⟨by simp, a1⟩

/-- `Assign` of the System program, signed by the address that is assigned. -/
theorem assign_frame {program target owner seeds : UInt64} {u : Unit} {s t : SvmState} (room : 152 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account target) (h : assignSigned program target owner seeds s = .ok u t) :
    Frame (fun y => y ∈ [target]) 152 s t := by
  unfold assignSigned at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (152 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (152 : UInt64).toNat = 152 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 152 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 56 112 [] := .start
  nx _x v1 m1 at h hh
  nx _x v2 i1 at h hh
  have f1 := f0.add m1 i1 (a' := target) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have q : (buf + 112).toNat = buf.toNat + 112 := plus (by simp; omega)
  have q4 : (buf + 116).toNat = buf.toNat + 116 := plus (by simp; omega)
  have r : Rest buf 112 152 v2 v2 := .refl
  nx _x v3 d1 at h hh
  have r := r.wrote (stored32 d1 (by omega)) (by omega)
  nx _x v4 d2 at h hh
  rw [← UInt64.add_zero (buf + 116)] at d2
  have r := r.wrote (copy_wrote d2 (n := 32) (by decide) (by omega)) (by omega)
  nx _x v5 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  refine send_frame (b := buf) (i := 56) (cnt := 1) (n := 112) us e top f1 r hh rfl (by simp) h fun p m => ?_
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  subst m
  exact ⟨by simp, a1⟩

/-! ### What the reservation hands Core -/

/-- A copy of an address into bytes apart from it: the four words are those of the source. -/
theorem copy_words {d a : UInt64} {u : Unit} {s t : SvmState} (h : pubkeyCopy d a s = .ok u t) (w : d.toNat + 32 < 2 ^ 64)
    (wa : a.toNat + 32 < 2 ^ 64) (apart : d.toNat + 32 ≤ a.toNat ∨ a.toNat + 32 ≤ d.toNat) :
    t.readU64 d = s.readU64 a ∧ t.readU64 (d + 8) = s.readU64 (a + 8) ∧ t.readU64 (d + 16) = s.readU64 (a + 16) ∧
      t.readU64 (d + 24) = s.readU64 (a + 24) ∧ Wrote d.toNat 32 s t := by
  have raw {q v : UInt64} {x : SvmState} {y : Unit} {z : SvmState} : rawStoreU64 q v x = .ok y z ↔ z = x.writeU64 q v := put64_ok
  have frame : Wrote d.toNat 32 s t := by
    rw [← UInt64.add_zero d] at h
    exact copy_wrote h (n := 32) (by decide) (by omega)
  simp only [pubkeyCopy, bind_ok, raw64_ok, raw] at h
  obtain ⟨w0, _, ⟨rfl, rfl⟩, _, _, rfl, w1, _, ⟨rfl, rfl⟩, _, _, rfl, w2, _, ⟨rfl, rfl⟩, _, _, rfl, w3, _, ⟨rfl, rfl⟩, rfl⟩ := h
  have e (p : UInt64) (hp : p.toNat + 32 < 2 ^ 64) (k : UInt64) (lk : k.toNat ≤ 24) : (p + k).toNat = p.toNat + k.toNat :=
    plus (by omega)
  have d8 : (d + 8).toNat = d.toNat + 8 := e d w 8 (by decide)
  have d16 : (d + 16).toNat = d.toNat + 16 := e d w 16 (by decide)
  have d24 : (d + 24).toNat = d.toNat + 24 := e d w 24 (by decide)
  have a8 : (a + 8).toNat = a.toNat + 8 := e a wa 8 (by decide)
  have a16 : (a + 16).toNat = a.toNat + 16 := e a wa 16 (by decide)
  have a24 : (a + 24).toNat = a.toNat + 24 := e a wa 24 (by decide)
  have other (x : SvmState) (p q v : UInt64) (hp : p.toNat + 8 < 2 ^ 64) (hq : q.toNat + 8 < 2 ^ 64)
      (h : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) : (x.writeU64 p v).readU64 q = x.readU64 q :=
    (wrote64 x (by omega)).r64 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, frame⟩
  · rw [other _ (d + 24) d _ (by omega) (by omega) (by omega), other _ (d + 16) d _ (by omega) (by omega) (by omega),
      other _ (d + 8) d _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [other _ (d + 24) (d + 8) _ (by omega) (by omega) (by omega), other _ (d + 16) (d + 8) _ (by omega) (by omega) (by omega),
      SvmState.readU64_writeU64_same, other _ d (a + 8) _ (by omega) (by omega) (by omega)]
  · rw [other _ (d + 24) (d + 16) _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same,
      other _ (d + 8) (a + 16) _ (by omega) (by omega) (by omega), other _ d (a + 16) _ (by omega) (by omega) (by omega)]
  · rw [SvmState.readU64_writeU64_same, other _ (d + 16) (a + 24) _ (by omega) (by omega) (by omega),
      other _ (d + 8) (a + 24) _ (by omega) (by omega) (by omega), other _ d (a + 24) _ (by omega) (by omega) (by omega)]

/-- The same as one key. -/
theorem copy_key {d a : UInt64} {u : Unit} {s t : SvmState} (h : pubkeyCopy d a s = .ok u t) (w : d.toNat + 32 < 2 ^ 64)
    (wa : a.toNat + 32 < 2 ^ 64) (apart : d.toNat + 32 ≤ a.toNat ∨ a.toNat + 32 ≤ d.toNat) : readPubkey t d = readPubkey s a := by
  obtain ⟨w0, w1, w2, w3, -⟩ := copy_words h w wa apart
  unfold readPubkey; rw [w0, w1, w2, w3]

/-- One more write after a word that is to be kept: the word is read through it. -/
theorem kept64 {a n : Nat} {s t : SvmState} {p v : UInt64} (e : s.readU64 p = v) (w : Wrote a n s t)
    (h : p.toNat + 8 ≤ a ∨ a + n ≤ p.toNat) (k : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = v := (w.r64 h k).trans e

/-- The words `l` stand one after the other from the address `b` on. -/
def Words (s : SvmState) (b : Nat) (l : List UInt64) : Prop :=
  ∀ (i : Nat) (h : i < l.length), s.readU64 (UInt64.ofNat (b + 8 * i)) = l[i]

theorem Words.kept {s t : SvmState} {b a n : Nat} {l : List UInt64} (h : Words s b l) (w : Wrote a n s t)
    (o : b + 8 * l.length ≤ a ∨ a + n ≤ b) (z : b + 8 * l.length < 2 ^ 64) : Words t b l := fun i li => by
  have e : (UInt64.ofNat (b + 8 * i)).toNat = b + 8 * i := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  exact kept64 (h i li) w (by omega) (by omega)

/-- One more word behind them. -/
theorem Words.snoc {s t : SvmState} {b a : Nat} {l : List UInt64} {p v : UInt64} (h : Words s b l) (w : Wrote a 8 s t)
    (e : a = b + 8 * l.length) (ep : p.toNat = a) (r : t.readU64 p = v) (z : a + 8 < 2 ^ 64) : Words t b (l ++ [v]) :=
  fun i li => by
  simp only [List.length_append, List.length_cons, List.length_nil] at li
  by_cases q : i < l.length
  · rw [List.getElem_append_left q]; exact h.kept w (by omega) (by omega) i q
  · obtain rfl : i = l.length := by omega
    rw [List.getElem_concat_length rfl, ← e, ← ep, UInt64.ofNat_toNat]; exact r

/-- One more key behind them, as its four words. -/
theorem Words.key {s t : SvmState} {b : Nat} {l : List UInt64} {p : UInt64} {k : Pubkey} (h : Words s b l)
    (w : Wrote p.toNat 32 s t)
    (e : p.toNat = b + 8 * l.length) (r : readPubkey t p = k) (z : p.toNat + 32 < 2 ^ 64) :
    Words t b (l ++ [k.w0, k.w1, k.w2, k.w3]) := fun i li => by
  subst r
  simp only [List.length_append, List.length_cons, List.length_nil] at li
  by_cases q : i < l.length
  · rw [List.getElem_append_left q]; exact h.kept w (by omega) (by omega) i q
  · rw [List.getElem_append_right (by omega)]
    have at_ (o : UInt64) (l : o.toNat ≤ 24) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    have low (n : Nat) (o : UInt64) (lo : o.toNat ≤ 24) (en : n = p.toNat + o.toNat) : UInt64.ofNat n = p + o := by
      rw [en, ← at_ o lo, UInt64.ofNat_toNat]
    have four : i = l.length ∨ i = l.length + 1 ∨ i = l.length + 2 ∨ i = l.length + 3 := by omega
    rcases four with rfl | rfl | rfl | rfl
    · rw [low _ 0 (by decide) (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega), UInt64.add_zero]; simp [readPubkey]
    · rw [low _ 8 (by decide) (by rw [show (8 : UInt64).toNat = 8 from rfl]; omega)]; simp [readPubkey]
    · rw [low _ 16 (by decide) (by rw [show (16 : UInt64).toNat = 16 from rfl]; omega)]; simp [readPubkey]
    · rw [low _ 24 (by decide) (by rw [show (24 : UInt64).toNat = 24 from rfl]; omega)]; simp [readPubkey]

/-- The 26 words behind the op of the call to Core: the policy's terms with the margins of the leverage, the ceiling and the trading fee, then the reward recipient, nobody for the
    insurance, the pool for the buffer, and who gets the rent back. -/
def terms (maxOi fee lev : UInt64) (reward pool rent : Pubkey) : List UInt64 :=
  [Policy.marketImBps lev, Policy.marketMmBps lev, Policy.MARKET_LIQ_FEE_BPS, fee, Policy.MARKET_MAX_MOVE_BPS,
    maxOi, Policy.MARKET_MAX_STALENESS_SLOTS, Policy.MARKET_MIN_MM, Policy.MARKET_FUNDING_CFG, Policy.MARKET_MAX_FRONT_BPS,
    reward.w0, reward.w1, reward.w2, reward.w3, 0, 0, 0, 0, pool.w0, pool.w1, pool.w2, pool.w3, rent.w0, rent.w1, rent.w2, rent.w3]

/-- **The data of the call to Core, as written.** The writes of the block's data, run from `s0` with a continuation `K`,
    hand `K` a state that differs from `s0` only in the block and holds: a new market (op 2), the ceiling `maxOi`, the
    policy's staleness bound and the payer's key as the one who gets the rent back. If `keys` lies above the block, all 26 words
    behind the op are `terms`. -/
theorem data_written {α : Type} {K : SolanaM α} {s0 t : SvmState} {u : α} {arr buf keys maxOi fee lev payer : UInt64}
    (w : buf.toNat + 736 < 2 ^ 64) (low : buf.toNat + 736 ≤ payer.toNat) (acc0 : Account payer)
    (slot : buf.toNat + 736 ≤ (arr + 8 * 0).toNat) (slot' : (arr + 8 * 0).toNat + 8 ≤ 2 ^ 64)
    (names : s0.readU64 (arr + 8 * 0) = payer)
    (h : (
      storeU8 (buf + 328) 0 2 >>= fun _ =>
      storeU64 (buf + 328) 1 (Policy.marketImBps lev) >>= fun _ =>
      storeU64 (buf + 328) 9 (Policy.marketMmBps lev) >>= fun _ =>
      storeU64 (buf + 328) 17 Policy.MARKET_LIQ_FEE_BPS >>= fun _ =>
      storeU64 (buf + 328) 25 fee >>= fun _ =>
      storeU64 (buf + 328) 33 Policy.MARKET_MAX_MOVE_BPS >>= fun _ =>
      storeU64 (buf + 328) 41 maxOi >>= fun _ =>
      storeU64 (buf + 328) 49 Policy.MARKET_MAX_STALENESS_SLOTS >>= fun _ =>
      storeU64 (buf + 328) 57 Policy.MARKET_MIN_MM >>= fun _ =>
      storeU64 (buf + 328) 65 Policy.MARKET_FUNDING_CFG >>= fun _ =>
      storeU64 (buf + 328) 73 Policy.MARKET_MAX_FRONT_BPS >>= fun _ =>
      pubkeyCopy (buf + 328 + 81) (keys + Keys.reward) >>= fun _ =>
      storeU64 (buf + 328 + 113) 0 0 >>= fun _ =>
      storeU64 (buf + 328 + 113) 8 0 >>= fun _ =>
      storeU64 (buf + 328 + 113) 16 0 >>= fun _ =>
      storeU64 (buf + 328 + 113) 24 0 >>= fun _ =>
      pubkeyCopy (buf + 328 + 145) (keys + Keys.pool) >>= fun _ =>
      loadU64 arr (8 * 0) >>= fun a =>
      pubkeyCopy (buf + 328 + 177) (AccountView.keyPtr a) >>= fun _ => K) s0 = .ok u t) :
    ∃ x : SvmState, K x = .ok u t ∧ Rest buf 328 736 s0 x ∧ settingOf x = settingOf s0 ∧ x.mem (buf + 328) = 2 ∧
      x.readU64 (buf + 328 + 41) = maxOi ∧ x.readU64 (buf + 328 + 49) = Policy.MARKET_MAX_STALENESS_SLOTS ∧
      (∀ k : UInt64, k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 → x.readU64 (buf + 328 + 177 + k) = s0.readU64 (payer + 8 + k)) ∧
      (buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64 → Words x (buf.toNat + 329)
        (terms maxOi fee lev (readPubkey s0 (keys + Keys.reward)) (readPubkey s0 (keys + Keys.pool)) (readPubkey s0 (payer + 8)))) := by
  have hh : settingOf s0 = settingOf s0 := rfl
  have at_ (k : UInt64) (lk : k.toNat ≤ 216) : (buf + 328 + k).toNat = buf.toNat + 328 + k.toNat := by
    have q : (buf + 328).toNat = buf.toNat + 328 := plus (by simp; omega)
    rw [plus (by omega), q]
  have q : (buf + 328).toNat = buf.toNat + 328 := plus (by simp; omega)
  have r : Rest buf 328 736 s0 s0 := .refl
  have o0 : (0 : UInt64).toNat = 0 := rfl
  have o1 : (1 : UInt64).toNat = 1 := rfl
  have o8 : (8 : UInt64).toNat = 8 := rfl
  have o9 : (9 : UInt64).toNat = 9 := rfl
  have o16 : (16 : UInt64).toNat = 16 := rfl
  have o17 : (17 : UInt64).toNat = 17 := rfl
  have o24 : (24 : UInt64).toNat = 24 := rfl
  have o25 : (25 : UInt64).toNat = 25 := rfl
  have o33 : (33 : UInt64).toNat = 33 := rfl
  have o41 : (41 : UInt64).toNat = 41 := rfl
  have o49 : (49 : UInt64).toNat = 49 := rfl
  have o57 : (57 : UInt64).toNat = 57 := rfl
  have o65 : (65 : UInt64).toNat = 65 := rfl
  have o73 : (73 : UInt64).toNat = 73 := rfl
  have o81 : (81 : UInt64).toNat = 81 := rfl
  have o113 : (113 : UInt64).toNat = 113 := rfl
  have o145 : (145 : UInt64).toNat = 145 := rfl
  have o177 : (177 : UInt64).toNat = 177 := rfl
  -- every write of the data, at its offset
  have w64 {x y : SvmState} {k v : UInt64} {u : Unit} (d : storeU64 (buf + 328) k v x = .ok u y) (n : Nat) (lk : k.toNat = n)
      (ln : n ≤ 137) : Wrote (buf.toNat + 328 + n) 8 x y := by
    subst lk
    rw [← at_ k (by omega)]
    exact stored64 d (by rw [at_ k (by omega)]; omega)
  have val {x y : SvmState} {p k v : UInt64} {u : Unit} (d : storeU64 p k v x = .ok u y) : y.readU64 (p + k) = v := by
    rw [store64_ok.mp d]; exact SvmState.readU64_writeU64_same _ _ _
  nx _x v17 d0 at h hh
  obtain rfl := store8_ok.mp d0
  rw [UInt64.add_zero] at h
  have opw := wrote8 (p := buf + 328) (v := 2) s0
  have r := r.wrote opw (by omega)
  have op : (s0.writeU8 (buf + 328) 2).mem (buf + 328) = 2 := by simp [SvmState.writeU8]
  nx _x v18 d1 at h hh
  rw [UInt64.add_zero] at d1
  have s1 := w64 d1 1 rfl (by decide)
  have none_ : Words (s0.writeU8 (buf + 328) 2) (buf.toNat + 329) [] := fun i li => absurd li (Nat.not_lt_zero _)
  have ws := none_.snoc s1 (by simp) (at_ 1 (by decide)) (val d1) (by omega)
  have r := r.wrote s1 (by omega)
  have op := (s1.mem (buf + 328) (by omega)).trans op
  nx _x v19 d2 at h hh
  have s9 := w64 d2 9 rfl (by decide)
  have ws := ws.snoc s9 (by simp) (at_ 9 (by decide)) (val d2) (by omega)
  have r := r.wrote s9 (by omega)
  have op := (s9.mem (buf + 328) (by omega)).trans op
  nx _x v20 d3 at h hh
  have s17 := w64 d3 17 rfl (by decide)
  have ws := ws.snoc s17 (by simp) (at_ 17 (by decide)) (val d3) (by omega)
  have r := r.wrote s17 (by omega)
  have op := (s17.mem (buf + 328) (by omega)).trans op
  nx _x v21 d4 at h hh
  have s25 := w64 d4 25 rfl (by decide)
  have ws := ws.snoc s25 (by simp) (at_ 25 (by decide)) (val d4) (by omega)
  have r := r.wrote s25 (by omega)
  have op := (s25.mem (buf + 328) (by omega)).trans op
  nx _x v22 d5 at h hh
  have s33 := w64 d5 33 rfl (by decide)
  have ws := ws.snoc s33 (by simp) (at_ 33 (by decide)) (val d5) (by omega)
  have r := r.wrote s33 (by omega)
  have op := (s33.mem (buf + 328) (by omega)).trans op
  nx _x v23 d6 at h hh
  have s41 := w64 d6 41 rfl (by decide)
  have ws := ws.snoc s41 (by simp) (at_ 41 (by decide)) (val d6) (by omega)
  have r := r.wrote s41 (by omega)
  have op := (s41.mem (buf + 328) (by omega)).trans op
  have cap : v23.readU64 (buf + 328 + 41) = maxOi := by
    rw [store64_ok.mp d6]; exact SvmState.readU64_writeU64_same _ _ _
  have c41 := at_ 41 (by decide)
  nx _x v24 d7 at h hh
  have s49 := w64 d7 49 rfl (by decide)
  have ws := ws.snoc s49 (by simp) (at_ 49 (by decide)) (val d7) (by omega)
  have r := r.wrote s49 (by omega)
  have op := (s49.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap s49 (by omega) (by omega)
  have age : v24.readU64 (buf + 328 + 49) = Policy.MARKET_MAX_STALENESS_SLOTS := by
    rw [store64_ok.mp d7]; exact SvmState.readU64_writeU64_same _ _ _
  have c49 := at_ 49 (by decide)
  nx _x v25 d8 at h hh
  have s57 := w64 d8 57 rfl (by decide)
  have ws := ws.snoc s57 (by simp) (at_ 57 (by decide)) (val d8) (by omega)
  have r := r.wrote s57 (by omega)
  have op := (s57.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap s57 (by omega) (by omega)
  have age := kept64 age s57 (by omega) (by omega)
  nx _x v26 d9 at h hh
  have s65 := w64 d9 65 rfl (by decide)
  have ws := ws.snoc s65 (by simp) (at_ 65 (by decide)) (val d9) (by omega)
  have r := r.wrote s65 (by omega)
  have op := (s65.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap s65 (by omega) (by omega)
  have age := kept64 age s65 (by omega) (by omega)
  nx _x v27 d10 at h hh
  have s73 := w64 d10 73 rfl (by decide)
  have ws := ws.snoc s73 (by simp) (at_ 73 (by decide)) (val d10) (by omega)
  have r := r.wrote s73 (by omega)
  have op := (s73.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap s73 (by omega) (by omega)
  have age := kept64 age s73 (by omega) (by omega)
  have c81 := at_ 81 (by decide)
  have same_ : keys + Keys.pool = keys := UInt64.add_zero keys
  nx _x v28 k1 at h hh
  have k1' := k1
  rw [← UInt64.add_zero (buf + 328 + 81)] at k1
  have s81 := copy_wrote k1 (n := 32) (by decide) (by omega)
  have high {y : SvmState} (r : Rest buf 328 736 s0 y) (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) (o : UInt64)
      (l : o.toNat ≤ 32) : buf.toNat + 736 ≤ (keys + o).toNat ∧ (keys + o).toNat + 32 < 2 ^ 64 ∧
        readPubkey y (keys + o) = readPubkey s0 (keys + o) := by
    have e : (keys + o).toNat = keys.toNat + o.toNat := plus (by omega)
    exact ⟨by omega, by omega, key_same (by omega) fun x _ _ => r.mem x (by omega)⟩
  have ws := fun (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) => by
    obtain ⟨l1, l2, same⟩ := high r own Keys.reward (by decide)
    exact ws.key s81 (by simp; omega)
      ((copy_key (a := keys + Keys.reward) k1' (by omega) l2 (.inl (by omega))).trans same) (by omega)
  have r := r.wrote s81 (by omega)
  have op := (s81.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap s81 (by omega) (by omega)
  have age := kept64 age s81 (by omega) (by omega)
  have c113 := at_ 113 (by decide)
  have z {x y : SvmState} {k v : UInt64} {u : Unit} (d : storeU64 (buf + 328 + 113) k v x = .ok u y) (n : Nat) (lk : k.toNat = n)
      (ln : n ≤ 24) :
      Wrote (buf.toNat + 441) 32 x y := by
    subst lk
    have : (buf + 328 + 113 + k).toNat = buf.toNat + 441 + k.toNat := by rw [plus (by omega), c113, o113]
    exact (stored64 d (by omega)).wide (by omega) (by omega)
  have low (k : UInt64) (l : k.toNat ≤ 24) : (buf + 328 + 113 + k).toNat = buf.toNat + 441 + k.toNat := by
    rw [plus (by omega), c113, o113]
  nx _x v29 z0 at h hh
  have t0 := z z0 0 rfl (by decide)
  have ws := fun (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) => (ws own)
    |>.snoc (stored64 z0 (by rw [low 0 (by decide)]; simp <;> omega)) (by rw [low 0 (by decide)]; simp <;> omega) rfl
    (val z0) (by rw [low 0 (by decide)]; simp <;> omega)
  have r := r.wrote t0 (by omega)
  have op := (t0.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap t0 (by omega) (by omega)
  have age := kept64 age t0 (by omega) (by omega)
  nx _x v30 z1 at h hh
  have t1 := z z1 8 rfl (by decide)
  have ws := fun (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) => (ws own)
    |>.snoc (stored64 z1 (by rw [low 8 (by decide)]; simp <;> omega)) (by rw [low 8 (by decide)]; simp <;> omega) rfl
    (val z1) (by rw [low 8 (by decide)]; simp <;> omega)
  have r := r.wrote t1 (by omega)
  have op := (t1.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap t1 (by omega) (by omega)
  have age := kept64 age t1 (by omega) (by omega)
  nx _x v31 z2 at h hh
  have t2 := z z2 16 rfl (by decide)
  have ws := fun (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) => (ws own)
    |>.snoc (stored64 z2 (by rw [low 16 (by decide)]; simp <;> omega)) (by rw [low 16 (by decide)]; simp <;> omega) rfl
    (val z2) (by rw [low 16 (by decide)]; simp <;> omega)
  have r := r.wrote t2 (by omega)
  have op := (t2.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap t2 (by omega) (by omega)
  have age := kept64 age t2 (by omega) (by omega)
  nx _x v32 z3 at h hh
  have t3 := z z3 24 rfl (by decide)
  have ws := fun (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) => (ws own)
    |>.snoc (stored64 z3 (by rw [low 24 (by decide)]; simp <;> omega)) (by rw [low 24 (by decide)]; simp <;> omega) rfl
    (val z3) (by rw [low 24 (by decide)]; simp <;> omega)
  have r := r.wrote t3 (by omega)
  have op := (t3.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap t3 (by omega) (by omega)
  have age := kept64 age t3 (by omega) (by omega)
  have c145 := at_ 145 (by decide)
  nx _x v33 k2 at h hh
  have k2' := k2
  rw [← UInt64.add_zero (buf + 328 + 145)] at k2
  have s145 := copy_wrote k2 (n := 32) (by decide) (by omega)
  have ws := fun (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) =>
    (ws own).key s145 (by simp; omega) ((copy_key k2' (by omega) (by omega) (.inl (by omega))).trans
      (key_same (by omega) fun x _ _ => r.mem x (by omega))) (by omega)
  have r := r.wrote s145 (by omega)
  have op := (s145.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap s145 (by omega) (by omega)
  have age := kept64 age s145 (by omega) (by omega)
  nx k0 v34 g9 at h hh
  obtain ⟨e0, q⟩ := load64_ok.mp g9
  subst v34
  have kept : v33.readU64 (arr + 8 * 0) = s0.readU64 (arr + 8 * 0) :=
    read64_same slot' fun y _ _ => r.mem y (by omega)
  have big := acc0.2; have small := acc0.1
  have word (k : UInt64) (lk : k.toNat ≤ 24) : v33.readU64 (payer + 8 + k) = s0.readU64 (payer + 8 + k) := by
    have p8 : (payer + 8).toNat = payer.toNat + 8 := plus (n := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    have src : (payer + 8 + k).toNat = payer.toNat + 8 + k.toNat := by rw [plus (by omega), p8]
    exact read64_same (by omega) fun y _ _ => r.mem y (by omega)
  nx _x v35 k3 at h hh
  rw [show k0 = payer from e0.trans (kept.trans names)] at k3
  have c177 := at_ 177 (by decide)
  have p8 : (AccountView.keyPtr payer).toNat = payer.toNat + 8 :=
    plus (n := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  obtain ⟨y0, y8, y16, y24, s177⟩ := copy_words k3 (by omega) (by omega) (Or.inl (by omega))
  have ws := fun (own : buf.toNat + 736 ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64) => (ws own)
    |>.key s177 (by simp; omega) ((copy_key k3 (by omega) (by omega) (.inl (by omega))).trans
    (key_same (by omega) fun y _ _ => r.mem y (by omega))) (by omega)
  have r := r.wrote s177 (by omega)
  have op := (s177.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap s177 (by omega) (by omega)
  have age := kept64 age s177 (by omega) (by omega)
  refine ⟨v35, h, r, hh, op, cap, age, fun k hk => ?_, fun own => by rw [same_]; simpa [terms, AccountView.keyPtr] using ws own⟩
  have lk : k.toNat ≤ 24 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  have val : v35.readU64 (buf + 328 + 177 + k) = v33.readU64 (payer + 8 + k) := by
    have src : AccountView.keyPtr payer = payer + 8 := rfl
    rw [← src]
    rcases hk with rfl | rfl | rfl | rfl
    · rw [UInt64.add_zero, UInt64.add_zero]; exact y0
    · exact y8
    · exact y16
    · exact y24
  exact val.trans (word k lk)

/-- `callCreateMarket` as far as its call: its statements up to there, unchanged, then the block of the call and its
    seeds. -/
def toInvoke (arr keys : Ptr) (maxOi fee lev : UInt64) : SolanaM (Ptr × Ptr) := do
  let buf ← stackAlloc 736
  let d := buf + 328
  writeMeta (buf + 40) (← Wrapper.acc arr 2) 1 0
  writeAccountInfo (buf + 104) (← Wrapper.acc arr 2)
  writeMeta (buf + 56) (← Wrapper.acc arr 1) 1 1
  writeAccountInfo (buf + 160) (← Wrapper.acc arr 1)
  writeMeta (buf + 72) (← Wrapper.acc arr 3) 0 0
  writeAccountInfo (buf + 216) (← Wrapper.acc arr 3)
  writeMeta (buf + 88) (← Wrapper.acc arr 4) 0 0
  writeAccountInfo (buf + 272) (← Wrapper.acc arr 4)
  storeU8 d 0 2
  storeU64 d 1 (Policy.marketImBps lev)
  storeU64 d 9 (Policy.marketMmBps lev)
  storeU64 d 17 Policy.MARKET_LIQ_FEE_BPS
  storeU64 d 25 fee
  storeU64 d 33 Policy.MARKET_MAX_MOVE_BPS
  storeU64 d 41 maxOi
  storeU64 d 49 Policy.MARKET_MAX_STALENESS_SLOTS
  storeU64 d 57 Policy.MARKET_MIN_MM
  storeU64 d 65 Policy.MARKET_FUNDING_CFG
  storeU64 d 73 Policy.MARKET_MAX_FRONT_BPS
  pubkeyCopy (d + 81) (keys + Keys.reward)
  storeKey (d + 113) 0 0 0 0
  pubkeyCopy (d + 145) (keys + Keys.pool)
  pubkeyCopy (d + 177) (← keyAt arr 0)
  writeInstruction buf (← keyAt arr 8) (buf + 40) 4 d 209
  let s := buf + 544
  seedStart s marketTag (← loadU8 keys Keys.bump) (keys + Keys.pool)
  part (s + 32) 2 (keys + Keys.number) 8
  let seeds ← signerFor s 3
  pure (buf, seeds)

/-- The call itself and the check of what it returns. -/
def send (r : Ptr × Ptr) : SolanaM Unit := do
  let rc ← sysInvokeSignedC r.1 (r.1 + 104) 4 r.2 1
  SolanaM.require (rc == 0) rc

/-- The call takes the trading fee and the leverage out of the record at `c` as it stands then. -/
theorem call_split (arr keys c : Ptr) (maxOi : UInt64) (s : SvmState) :
    callCreateMarket arr keys maxOi c s =
      (toInvoke arr keys maxOi (s.readU64 (c + Crv.tradingFeeBps)) (s.readU64 (c + Crv.leverage)) >>= send) s := by
  have read (o : UInt64) : loadU64 c o s = .ok (s.readU64 (c + o)) s := load64_ok.mpr ⟨rfl, rfl⟩
  unfold callCreateMarket toInvoke send
  have go {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {v : α} (q : m s = .ok v s) : (m >>= f) s = f v s := by
    change SolanaM.bind m f s = _
    unfold SolanaM.bind
    rw [q]
  rw [go (read _), go (read _)]
  simp only [bind_assoc, pure_bind]

/-- The instruction that the block at `buf` in `x` holds, as a called program reads it: the program named by account 8, the DEX
    writable, the market writable and signing, the quote mint and the price-key address read only, and 209 bytes of data. -/
structure Block (s x : SvmState) (arr buf : UInt64) : Prop where
  head : Head x buf (s.readU64 (arr + 8 * 8) + 8) (buf + 40) 4 (buf + 328) 209
  list : decodeCpiMetas x.mem (buf + 40) 4 = ([(s.readU64 (arr + 8 * 2), 1, 0), (s.readU64 (arr + 8 * 1), 1, 1),
    (s.readU64 (arr + 8 * 3), 0, 0), (s.readU64 (arr + 8 * 4), 0, 0)] : List Seat).map PerpUpG0003.Orders.seen

/-- **The call a reservation makes to Core.** It goes out of the block at `buf` with the accounts 2, 1, 3 and 4 and touches
    nothing else. At that moment its data at `buf + 328` asks for a new market (op 2) with the ceiling `maxOi`, the
    policy's staleness bound, the payer as the one who gets the rent back, and the program named by account 8. `Block` says the
    rest of the instruction; if `keys` lies above the stack in use, all 26 words of the data behind the op are `terms`. -/
theorem create_call {arr keys maxOi fee lev buf seeds : UInt64} {s x : SvmState} (a : Ten s arr)
    (h : toInvoke arr keys maxOi fee lev s = .ok (buf, seeds) x) :
    x.readU64 buf = s.readU64 (arr + 8 * 8) + 8 ∧ x.mem (buf + 328) = 2 ∧ x.readU64 (buf + 328 + 41) = maxOi ∧
      x.readU64 (buf + 328 + 49) = Policy.MARKET_MAX_STALENESS_SLOTS ∧
      (∀ k : UInt64, k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 →
        x.readU64 (buf + 328 + 177 + k) = s.readU64 (s.readU64 (arr + 8 * 0) + 8 + k)) ∧
      (∀ t : SvmState, send (buf, seeds) x = .ok () t →
        Guard (At s arr [2, 1, 3, 4]) (At s arr [2, 1]) 736 s t) ∧ Block s x arr buf ∧
      (s.stackSp.toNat ≤ keys.toNat ∧ keys.toNat + 184 < 2 ^ 64 → Words x (buf.toNat + 329) (terms maxOi fee lev
        (readPubkey s (keys + Keys.reward)) (readPubkey s (keys + Keys.pool)) (readPubkey s (s.readU64 (arr + 8 * 0) + 8)))) ∧
      Uses 736 s x ∧ buf.toNat + 736 = s.stackSp.toNat := by
  unfold toInvoke at h
  simp only [keyAt, Wrapper.acc, storeKey, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (736 : UInt64).toNat ≤ s.stackSp.toNat by
    show 736 ≤ s.stackSp.toNat
    have := a.room; omega)
  have n : (736 : UInt64).toNat = 736 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := a.top
  have room := a.room
  have w : buf.toNat + 736 < 2 ^ 64 := by omega
  have old {s1 : SvmState} {k : Nat} {l : List Seat} (f : Filled s0 s1 buf 104 328 l) (i : UInt64) (li : i.toNat < 10) :
      s1.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have := ten_slot a li
    exact old_word us f e (by omega) this.1 (by omega)
  have f0 : Filled s0 s0 buf 104 328 [] := .start
  nx a1 v1 g1 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g1
  subst v1
  nx _x v2 m1 at h hh
  nx a2 v3 g2 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g2
  subst v3
  nx _x v4 i1 at h hh
  rw [old f0 (k := 0) 2 (by decide)] at m1
  have two : v2.readU64 (arr + 8 * 2) = s.readU64 (arr + 8 * 2) := by
    have := ten_slot a (i := 2) (by decide)
    have p40 : (buf + 40).toNat = buf.toNat + 40 := plus (n := 40) (by simp; omega)
    exact ((entry_ok m1 (by omega)).2.r64 (by omega) (by omega)).trans (old f0 (k := 0) 2 (by decide))
  rw [two] at i1
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 2)) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 v5 g3 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g3
  subst v5
  nx _x v6 m2 at h hh
  nx a4 v7 g4 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g4
  subst v7
  nx _x v8 i2 at h hh
  rw [old f1 (k := 0) 1 (by decide)] at m2
  have one : v6.readU64 (arr + 8 * 1) = s.readU64 (arr + 8 * 1) := by
    have := ten_slot a (i := 1) (by decide)
    have p56 : (buf + 56).toNat = buf.toNat + 56 := plus (n := 56) (by simp; omega)
    exact ((entry_ok m2 (by omega)).2.r64 (by omega) (by omega)).trans (old f1 (k := 0) 1 (by decide))
  rw [one] at i2
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 1)) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a5 v9 g5 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g5
  subst v9
  nx _x v10 m3 at h hh
  nx a6 v11 g6 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g6
  subst v11
  nx _x v12 i3 at h hh
  rw [old f2 (k := 0) 3 (by decide)] at m3
  have three : v10.readU64 (arr + 8 * 3) = s.readU64 (arr + 8 * 3) := by
    have := ten_slot a (i := 3) (by decide)
    have p72 : (buf + 72).toNat = buf.toNat + 72 := plus (n := 72) (by simp; omega)
    exact ((entry_ok m3 (by omega)).2.r64 (by omega) (by omega)).trans (old f2 (k := 0) 3 (by decide))
  rw [three] at i3
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 3)) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a7 v13 g7 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g7
  subst v13
  nx _x v14 m4 at h hh
  nx a8 v15 g8 at h hh
  obtain ⟨rfl, q⟩ := load64_ok.mp g8
  subst v15
  nx _x v16 i4 at h hh
  rw [old f3 (k := 0) 4 (by decide)] at m4
  have four : v14.readU64 (arr + 8 * 4) = s.readU64 (arr + 8 * 4) := by
    have := ten_slot a (i := 4) (by decide)
    have p88 : (buf + 88).toNat = buf.toNat + 88 := plus (n := 88) (by simp; omega)
    exact ((entry_ok m4 (by omega)).2.r64 (by omega) (by omega)).trans (old f3 (k := 0) 4 (by decide))
  rw [four] at i4
  have f4 := f3.add m4 i4 (a' := s.readU64 (arr + 8 * 4)) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have acc0 := a.input.acc 0 (by decide)
  have big := acc0.2; have small := acc0.1
  have slot0 := ten_slot a (i := 0) (by decide)
  have payer_word (k : UInt64) (lk : k.toNat ≤ 24) :
      v16.readU64 (s.readU64 (arr + 8 * 0) + 8 + k) = s.readU64 (s.readU64 (arr + 8 * 0) + 8 + k) := by
    have p8 : (s.readU64 (arr + 8 * 0) + 8).toNat = (s.readU64 (arr + 8 * 0)).toNat + 8 :=
      plus (n := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    have src : (s.readU64 (arr + 8 * 0) + 8 + k).toNat = (s.readU64 (arr + 8 * 0)).toNat + 8 + k.toNat := by
      rw [plus (by omega), p8]
    exact read64_same (by omega) fun y _ _ => (f4.only.mem y (by omega)).trans (us.mem y (by omega))
  obtain ⟨x, h, r, hx, op, cap, age, words, all⟩ := data_written (arr := arr) (buf := buf) (keys := keys) (maxOi := maxOi)
    (fee := fee)    (payer := s.readU64 (arr + 8 * 0)) w (by omega) acc0 (by omega) (by omega) (old f4 (k := 0) 0 (by decide)) h
  replace hh := hx.trans hh
  have listed (i : UInt64) (li : i.toNat < 10) : x.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
    have := ten_slot a li
    have t : Touched (fun y => buf.toNat ≤ y ∧ y < buf.toNat + 736) s0 x :=
      ⟨fun y hy => (r.mem y (by omega)).trans (f4.only.mem y (by omega)), r.sp.trans f4.only.sp, r.calls.trans f4.only.calls⟩
    exact (read64_same (by omega) (fun y l _ => t.mem y (by omega))).trans (us.r64 this.1 (by omega))
  have rent (k : UInt64) (hk : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24) :
      x.readU64 (buf + 328 + 177 + k) = s.readU64 (s.readU64 (arr + 8 * 0) + 8 + k) :=
    (words k hk).trans (payer_word k (by rcases hk with rfl | rfl | rfl | rfl <;> decide))
  have q : (buf + 328).toNat = buf.toNat + 328 := plus (by simp; omega)
  have c41 : (buf + 328 + 41).toNat = buf.toNat + 369 := by rw [plus (by simp; omega), q]; rfl
  have c49 : (buf + 328 + 49).toNat = buf.toNat + 377 := by rw [plus (by simp; omega), q]; rfl
  have c177 : (buf + 328 + 177).toNat = buf.toNat + 505 := by rw [plus (by simp; omega), q]; rfl
  nx k8 v36 g10 at h hh
  obtain ⟨e8, q⟩ := load64_ok.mp g10
  subst v36
  have core : k8 = s.readU64 (arr + 8 * 8) := by
    have := ten_slot a (i := 8) (by decide)
    exact e8.trans (listed 8 (by decide))
  nx _x v37 hd at h hh
  obtain ⟨head, hw⟩ := head_ok hd (by omega)
  have r := r.wrote hw (by omega)
  have op := (hw.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap hw (by omega) (by omega)
  have age := kept64 age hw (by omega) (by omega)
  nx bump v38 g11 at h hh
  have q := load8_same g11
  subst v38
  nx _x v39 ss at h hh
  have q544 : (buf + 544).toNat = buf.toNat + 544 := plus (by simp; omega)
  have sw := seed_start_wrote ss (by omega)
  nx _x v40 pt at h hh
  have pw := part_wrote (p := buf + 544) (o := 32) (n := 144) pt (by decide) (by omega)
  nx seeds v41 sg at h hh
  have gw := (signer_for_wrote sg (by decide) (by omega)).1
  have late : Wrote (buf + 544).toNat 144 v37 v41 := (sw.also pw).also gw
  rw [q544] at late
  have r := r.wrote late (by omega)
  have op := (late.mem (buf + 328) (by omega)).trans op
  have cap := kept64 cap late (by omega) (by omega)
  have age := kept64 age late (by omega) (by omega)
  have program : v41.readU64 buf = k8 + 8 := (late.r64 (by omega) (by omega)).trans head.1
  have rent_late (k : UInt64) (hk : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24) :
      v41.readU64 (buf + 328 + 177 + k) = s.readU64 (s.readU64 (arr + 8 * 0) + 8 + k) := by
    have lk : k.toNat ≤ 24 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have at_k : (buf + 328 + 177 + k).toNat = buf.toNat + 505 + k.toNat := by rw [plus (by omega), c177]
    exact kept64 (kept64 (rent k hk) hw (by omega) (by omega)) late (by omega) (by omega)
  have head := head_behind head late (by omega) (by omega)
  obtain ⟨q, rfl⟩ := pure_ok.mp h
  injection q with q1 q2
  subst q1 q2
  refine ⟨by rw [program, core], op, cap, age, rent_late, fun t run => ?_, ⟨core ▸ head, ?_⟩, fun own => ?_, ?_⟩
  rotate_left
  · have q40 : (buf + 40).toNat = buf.toNat + 40 := plus (n := 40) (by simp; omega)
    have q104 : (buf + 104).toNat = buf.toNat + 104 := plus (n := 104) (by simp; omega)
    exact rows_metas _ (rows_keep r _ f4.rows (by simp; omega) (by simp; omega) (fun x h => by simp; omega)
      (fun x h => by simp; omega))
  rotate_left
  · exact ⟨⟨fun y l => ((r.mem y (by omega)).trans (f4.only.mem y (by omega))).trans (us.mem y l),
      by rw [r.sp, f4.only.sp]; exact us.low,
      by rw [r.sp, f4.only.sp]; exact us.room, (r.calls.trans f4.only.calls).trans us.calls⟩, e⟩
  rotate_left
  · have on (o : UInt64) (l : o.toNat ≤ 32) : readPubkey v16 (keys + o) = readPubkey s (keys + o) := by
      have e : (keys + o).toNat = keys.toNat + o.toNat := plus (by omega)
      exact key_same (by omega) fun x _ _ => (f4.only.mem x (by omega)).trans (us.mem x (by omega))
    have p8 : (s.readU64 (arr + 8 * 0) + 8).toNat = (s.readU64 (arr + 8 * 0)).toNat + 8 :=
      plus (n := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    have payer : readPubkey v16 (s.readU64 (arr + 8 * 0) + 8) = readPubkey s (s.readU64 (arr + 8 * 0) + 8) :=
      key_same (by omega) fun x _ _ => (f4.only.mem x (by omega)).trans (us.mem x (by omega))
    have ws := all ⟨by omega, own.2⟩
    rw [on _ (by decide), on _ (by decide), payer] at ws
    have len {a b c d e f} : (terms a b c d e f).length = 26 := rfl
    exact (ws.kept hw (.inr (by omega)) (by rw [len]; omega)).kept late (.inl (by rw [len]; omega)) (by rw [len]; omega)
  refine send_guard (b := buf) (i := 104) (cnt := 4) (n := 328) us e top f4 r hh rfl (by simp) run head
    (fun y m => m.mono (by simp))
    fun p m => ?_
  simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 2 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 1 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 3 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, a.input.acc 4 (by decide)⟩

/-! ### The reservation as a whole -/

theorem funding_reads {data target size : UInt64} {u : Unit} {s t : SvmState} (h : checkFunding data target size s = .ok u t) : t = s := by
  unfold checkFunding fundTarget AccountView.lamports at h
  simp only [bind_assoc] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, q1, h⟩ := next
  obtain ⟨-, rfl⟩ := load64_ok.mp q1
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, q2, h⟩ := next
  obtain ⟨-, rfl⟩ := load64_ok.mp q2
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, q3, h⟩ := next
  obtain ⟨-, rfl⟩ := require_ok.mp q3
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, q4, h⟩ := next
  obtain ⟨-, rfl⟩ := require_ok.mp q4
  simp only [pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, q5, h⟩ := next
  obtain ⟨-, rfl⟩ := raw64_ok.mp q5
  exact (require_ok.mp h).2

theorem fund_frame {payer target program fund : UInt64} {u : Unit} {s t : SvmState} (room : 200 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account payer) (a2 : Account target)
    (h : fundAddress payer target program fund s = .ok u t) : Frame (fun y => y ∈ [payer, target]) 200 s t := by
  unfold fundAddress AccountView.lamports at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, q, h⟩ := next
  obtain ⟨-, rfl⟩ := raw64_ok.mp q
  split at h
  · exact system_transfer_frame room top a1 a2 h
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact (Frame.refl _ _).more (by omega)

/-- **What creating the reserved market can touch:** the payer and the market. -/
theorem create_frame {arr data keys : UInt64} {u : Unit} {s t : SvmState} (a : Ten s arr) (h : createReserved arr data keys s = .ok u t) :
    Frame (At s arr [0, 1]) 1000 s t := by
  unfold createReserved at h
  simp only [keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨market, s1, q1, h⟩ := next
  obtain ⟨e1, q⟩ := load64_ok.mp q1
  subst s1
  have next := bind_ok.mp h
  clear h
  obtain ⟨program, s2, q9, h⟩ := next
  obtain ⟨-, q⟩ := load64_ok.mp q9
  subst s2
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s3, funding, h⟩ := next
  have q := funding_reads funding
  subst s3
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := a.top
  have room := a.room
  have next := bind_ok.mp h
  clear h
  obtain ⟨block, s0, al, h⟩ := next
  have hh := setting_ok al
  have size : seedBlock.toNat ≤ 1000 := by decide
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (by omega)
  have big : 144 ≤ seedBlock.toNat := by decide
  have w : block.toNat + 144 < 2 ^ 64 := by omega
  nx bump v1 q2 at h hh
  have q := load8_same q2
  subst v1
  nx _x v2 ss at h hh
  have sw := seed_start_wrote ss w
  nx _x v3 pt at h hh
  have pw := part_wrote (p := block) (o := 32) (n := 144) pt (by decide) w
  nx seeds v4 sg at h hh
  have gw := (signer_for_wrote sg (by decide) w).1
  nx payer v5 q0 at h hh
  obtain ⟨e0, q⟩ := load64_ok.mp q0
  subst v5
  nx d9 v6 q3 at h hh
  have q := load64_same q3
  subst v6
  nx d17 v7 q4 at h hh
  have q := load64_same q4
  subst v7
  have stacked : Uses seedBlock.toNat s v4 := by
    have all := (sw.also pw).also gw
    exact ⟨fun x l => (all.mem x (by omega)).trans (us.mem x l), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room,
      all.calls.trans us.calls⟩
  have to_t : settingOf v4 = settingOf s := hh
  have f0 : Frame (At s arr [0, 1]) seedBlock.toNat s v4 := Frame.of_uses stacked to_t top
  have listed (i : UInt64) (li : i.toNat < 10) : v4.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := a.same f0 li
  have who : payer = s.readU64 (arr + 8 * 0) := e0.trans (listed 0 (by decide))
  have what : market = s.readU64 (arr + 8 * 1) := e1
  have acc0 := a.input.acc 0 (by decide)
  have acc1 := a.input.acc 1 (by decide)
  have mine : ∀ y, y ∈ [payer, market] → At s arr [0, 1] y := by
    intro y m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [who]; exact at_mem (by simp)
    · rw [what]; exact at_mem (by simp)
  have small : seedBlock.toNat = 184 := rfl
  have low := stacked.room
  have low' := stacked.low
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, v8, fa, h⟩ := next
  have f1 := (fund_frame (by omega) (by omega) (who ▸ acc0) (what ▸ acc1) fa).mono mine
  have r1 := f1.room
  have low1 := f1.low
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, v9, al2, h⟩ := next
  have f2 := (allocate_frame (by omega) (by omega) (what ▸ acc1) al2).mono (L := At s arr [0, 1]) fun y m =>
    mine y (List.mem_cons_of_mem _ m)
  have r2 := f2.room
  have low2 := f2.low
  have next := bind_ok.mp h
  clear h
  obtain ⟨core, v10, q8, h⟩ := next
  have q := load64_same q8
  subst v10
  have f3 := (assign_frame (by omega) (by omega) (what ▸ acc1) h).mono (L := At s arr [0, 1]) fun y m =>
    mine y (List.mem_cons_of_mem _ m)
  exact (((f0.trans f1).trans f2).trans f3).more (by omega)

/-! ### The real run of `reserveMarket` -/

/-- `reserveMarket` as far as the creation of the accounts: its statements up to there, unchanged. -/
def toCreate (arr data program : Ptr) : SolanaM (Ptr × Ptr × UInt64) := do
  let keys ← stackAlloc Keys.block
  storeU64 keys Keys.number (← loadU64 data 1)
  checkReserveFixed arr
  let c ← checkReserveCurve arr program
  let ceiling ← reservedCeiling arr c
  derivePool (← acc arr 5) program keys
  checkReserveAddresses arr program keys
  pure (keys, c, ceiling)

theorem reserve_split (arr data program : Ptr) : reserveMarket arr data program =
    toCreate arr data program >>= fun r => createReserved arr data r.1 >>= fun _ => callCreateMarket arr r.1 r.2.2 r.2.1 := by
  unfold reserveMarket toCreate
  simp only [bind_assoc, pure_bind]

/-- **A real run of `reserveMarket`,** cut in three places: from the entry state `s` the program reaches `m`, holding the
    block `keys`, the curve record `c`, and the ceiling its `reservedCeiling` returned; `createReserved` leads from `m` to
    `n`, where the program reads the trading fee and the leverage in the record; from `n` the program fills the block of the call at `buf`, reaching `x`, and calls, ending in `t`. Every part is a
    run of the program's own statements, so no state of it is a choice. -/
structure ReserveRun (arr data program keys c ceiling fee lev buf seeds : UInt64) (s m n x t : SvmState) : Prop where
  prefix_ : toCreate arr data program s = .ok (keys, c, ceiling) m
  created : createReserved arr data keys m = .ok () n
  fee_ : fee = n.readU64 (c + Crv.tradingFeeBps)
  lev_ : lev = n.readU64 (c + Crv.leverage)
  filled : toInvoke arr keys ceiling fee lev n = .ok (buf, seeds) x
  called : send (buf, seeds) x = .ok () t

theorem reservation_run {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : reserveMarket arr data program s = .ok u t) :
    ∃ (keys c ceiling fee lev buf seeds : UInt64) (m n x : SvmState),
      ReserveRun arr data program keys c ceiling fee lev buf seeds s m n x t := by
  rw [reserve_split] at h
  obtain ⟨⟨keys, c, ceiling⟩, m, first, rest⟩ := bind_ok.mp h
  obtain ⟨_, n, created, asked⟩ := bind_ok.mp rest
  dsimp only at created asked
  rw [call_split] at asked
  obtain ⟨⟨buf, seeds⟩, x, filled, called⟩ := bind_ok.mp asked
  exact ⟨keys, c, ceiling, _, _, buf, seeds, m, n, x, first, created, rfl, rfl, filled, called⟩

/-- `reserveMarket` from the state in which it creates the market's account. -/
def fromCreate (arr data keys ceiling c : Ptr) : SolanaM Unit := createReserved arr data keys >>= fun _ => callCreateMarket arr keys ceiling c

theorem ReserveRun.rest {arr data program keys c ceiling fee lev buf seeds : UInt64} {s m n x t : SvmState}
    (run : ReserveRun arr data program keys c ceiling fee lev buf seeds s m n x t) : fromCreate arr data keys ceiling c m = .ok () t := by
  unfold fromCreate
  refine bind_ok.mpr ⟨(), n, run.created, ?_⟩
  rw [call_split, ← run.fee_, ← run.lev_]
  exact bind_ok.mpr ⟨(buf, seeds), x, run.filled, run.called⟩

/-- **What the calls of a reservation can touch:** they are given the payer, the market, the DEX, the quote mint and the
    price-key address, and may write the first three. -/
theorem reserve_guard {arr data keys ceiling c : UInt64} {m t : SvmState}
    (run : fromCreate arr data keys ceiling c m = .ok () t) (a : Ten m arr) (deep : 20000 ≤ m.stackSp.toNat) :
    Guard (At m arr [0, 1, 2, 3, 4]) (At m arr [0, 1, 2]) 1736 m t := by
  unfold fromCreate at run
  obtain ⟨_, n, created, rest⟩ := bind_ok.mp run
  rw [call_split] at rest
  obtain ⟨⟨buf, seeds⟩, x, filled, called⟩ := bind_ok.mp rest
  have first := create_frame a created
  have low := first.room
  have names (i : UInt64) (li : i.toNat < 10) : n.readU64 (arr + 8 * i) = m.readU64 (arr + 8 * i) := a.same first li
  have an : Ten n arr :=
    { input :=
        { low := Nat.le_trans first.low a.input.low
          high := a.input.high
          acc := fun i li => by rw [names i li]; exact a.input.acc i li
          apart := fun i j li lj => by rw [names i li, names j lj]; exact a.input.apart i j li lj }
      distinct := fun i j li lj q => a.distinct i j li lj (by rwa [names i li, names j lj] at q)
      room := by omega
      top := Nat.lt_of_le_of_lt first.low a.top }
  obtain ⟨-, -, -, -, -, framed, -⟩ := create_call an filled
  have wide {l k : List UInt64} (sub : l.all (fun i => k.contains i) = true)
    (small : l.all (fun i => decide (i.toNat < 10)) = true) :
      ∀ z, At n arr l z → At m arr k z := fun z ⟨i, mi, e⟩ =>
    ⟨i, among sub i mi, e.trans (names i (of_decide_eq_true (List.all_eq_true.mp small i mi)))⟩
  have within : ∀ z, At m arr [0, 1, 2] z → At m arr [0, 1, 2, 3, 4] z := fun z q => q.mono (among (by decide))
  exact ((Guard.all first).mono (fun z q => q.mono (among (by decide))) (fun z q => q.mono (among (by decide))) within).trans
    ((framed t called).mono (wide (by decide) (by decide)) (wide (by decide) (by decide)) within)

/-- What the calls of a reservation leave alone. -/
theorem reserve_keeps {room : UInt64 → Nat} {arr data keys ceiling c y : UInt64} {m t : SvmState}
    (run : fromCreate arr data keys ceiling c m = .ok () t) (a : Ten m arr) (deep : 20000 ≤ m.stackSp.toNat)
        (rule : Housed room (At m arr [0, 1, 2, 3, 4]) m)
    (ay : Account y) (apart : ∀ i : UInt64, i ∈ [0, 1, 2, 3, 4] → m.readU64 (arr + 8 * i) ≠ y ∧ Beside room (m.readU64 (arr + 8 * i)) y) :
    Same y m t :=
  (reserve_guard run a deep).frame.keeps y ay (fun _ ⟨i, mi, e⟩ => by rw [e]; exact apart i mi) rule

/-- **What a reservation leaves alone, and what its call block says.** From the state in which
    the market is created to the end of an accepted `ReserveMarket`, if the ten accounts are on the stack as the program
    got them (`Ten`, a premise), they lie beside each other (`Spaced`) and `m` records their lengths (`Lengths`): every account
    other than the payer, the market, the DEX, the quote mint and the price-key address that lies beside these keeps its
    header except lamports and its first 4,104 data bytes. The call block holds op 2, the ceiling `ceil(3M/4)`, the policy's staleness bound, the payer as
    the one who gets the rent back and account 8 as the program. The list of accounts in the block is not part of this. -/
theorem reserve_money {room : UInt64 → Nat} {arr data program keys c ceiling fee lev buf seeds : UInt64} {s m n x t : SvmState}
    (run : ReserveRun arr data program keys c ceiling fee lev buf seeds s m n x t) (a : Ten m arr)
    (deep : 20000 ≤ m.stackSp.toNat) (spaced : Spaced room m arr 10) (lens : Lengths room m arr 10) :
    (∀ y : UInt64, Account y → (∀ i : UInt64, i ∈ [0, 1, 2, 3, 4] → m.readU64 (arr + 8 * i) ≠ y ∧ Beside room (m.readU64 (arr + 8 * i)) y) →
        Same y m t) ∧
      x.readU64 buf = m.readU64 (arr + 8 * 8) + 8 ∧ x.mem (buf + 328) = 2 ∧ x.readU64 (buf + 328 + 41) = ceiling ∧
      x.readU64 (buf + 328 + 49) = Policy.MARKET_MAX_STALENESS_SLOTS ∧
      (∀ k : UInt64, k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 →
        x.readU64 (buf + 328 + 177 + k) = n.readU64 (m.readU64 (arr + 8 * 0) + 8 + k)) := by
  have first := create_frame a run.created
  have top := a.top
  have low := first.room
  have names (i : UInt64) (li : i.toNat < 10) : n.readU64 (arr + 8 * i) = m.readU64 (arr + 8 * i) := a.same first li
  have an : Ten n arr :=
    { input :=
        { low := Nat.le_trans first.low a.input.low
          high := a.input.high
          acc := fun i li => by rw [names i li]; exact a.input.acc i li
          apart := fun i j li lj => by rw [names i li, names j lj]; exact a.input.apart i j li lj }
      distinct := fun i j li lj q => a.distinct i j li lj (by rwa [names i li, names j lj] at q)
      room := by omega
      top := Nat.lt_of_le_of_lt first.low top }
  obtain ⟨program_, op, cap, age, rent, -⟩ := create_call an run.filled
  refine ⟨fun y ay apart => ?_, by rw [program_, names 8 (by decide)], op, cap, age, fun k hk => ?_⟩
  · refine reserve_keeps run.rest a deep ((housed_slots a.input spaced lens).sub (at_slots fun i mi => ?_)) ay apart
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mi
    rcases mi with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [rent k hk, names 0 (by decide)]

/-- **The premises of `reserve_money` about the state before the accounts are created hold together** in one memory with a
    called program that changes nothing. -/
theorem ten_premises_met (base : SvmState) : ∃ (room : UInt64 → Nat) (m : SvmState) (arr : UInt64), Ten m arr ∧
    20000 ≤ m.stackSp.toNat ∧ Spaced room m arr 10 ∧ Lengths room m arr 10 := by
  have listed : ∀ k : Fin 10, (still base (rows 10 ++ empty 10)).readU64 (0x300000000 + 8 * UInt64.ofNat k.val) =
      0x400000000 + 0x10000 * UInt64.ofNat k.val :=
    fun k => word (by revert k; decide) (by revert k; decide) (by decide)
  have at_ (i : UInt64) (li : i.toNat < 10) :
      (still base (rows 10 ++ empty 10)).readU64 (0x300000000 + 8 * i) = 0x400000000 + 0x10000 * i := by
    have := listed ⟨i.toNat, li⟩
    simpa using this
  have bare : ∀ k : Fin 10, (still base (rows 10 ++ empty 10)).readU64 (0x400000000 + 0x10000 * UInt64.ofNat k.val + 80) = 0 :=
    fun k => word (by revert k; decide) (by revert k; decide) (by decide)
  have sp := (still_keeps base (rows 10 ++ empty 10)).1
  refine ⟨fun _ => 10240, still base (rows 10 ++ empty 10), 0x300000000, ?_, by rw [sp]; decide,
    fun i j li lj => by rw [at_ i li, at_ j lj]; exact row_beside (by omega) (by omega) (by decide),
    fun i li => by rw [at_ i li]; exact still_sized (Nat.le_refl _) (by simpa using bare ⟨i.toNat, li⟩)⟩
  exact
    { input :=
        { low := by rw [sp]; decide
          high := by decide
          acc := fun i li => by rw [at_ i li]; exact row_account (by omega)
          apart := fun i j li lj => by
            rw [at_ i li, at_ j lj]
            rcases row_apart (i := i) (j := j) (by omega) (by omega) with q | q
            · exact Or.inl q.1
            · exact Or.inr q.2 }
      distinct := fun i j li lj q => by
        rw [at_ i li, at_ j lj] at q
        rcases row_apart (i := i) (j := j) (by omega) (by omega) with r | r
        · exact r.2
        · have := congrArg UInt64.toNat q
          have := r.2
          omega
      room := by rw [sp]; decide
      top := by rw [sp]; decide }

end PerpUpG0004.ReservationProofs
