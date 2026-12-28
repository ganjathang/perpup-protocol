/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `Curve.handover` moves, from its entry to its exit: exactly the reserve out of the curve's escrow and
  exactly the buffer out of its fee escrow, each into its receiver, with the share mint's supply as it was, whatever the
  Token program does with the calls, if the accounts lie beside each other and the entry state records their lengths.
-/
import PerpUpG0004.CurveHandlers
import PerpUpG0004.CallFrame
import PerpUpG0004.GraduationProofs
import PerpUpG0004.GraduationMoney

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.HandoverMoney

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
  PerpUpG0004.CurveHandlers PerpUpG0004.CallFrame
open PerpUpG0004.GraduationMoney (still still_keeps still_sized row_account row_apart row_beside)

/-- The transfer out of an escrow is framed by its four accounts. -/
theorem transfer_frame {token source dest curve args : UInt64} {u : Unit} {s t : SvmState} (room : 528 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account curve)
    (h : transferByCurve token source dest curve args s = .ok u t) :
    Frame (fun y => y ∈ [source, s.readU64 args, dest, curve]) 528 s t ∧
      Spared (fun y => y ∈ [source, s.readU64 args, dest, curve]) (fun y => y ∈ [source, dest]) s t := by
  unfold transferByCurve at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (528 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (528 : UInt64).toNat = 528 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 528 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 104 328 [] := .start
  nx mint v1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  rw [UInt64.add_zero, us.r64 (p := args) (by omega) (by omega)] at h
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := source) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v4 m2 at h hh
  nx _x v5 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 args) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v6 m3 at h hh
  nx _x v7 i3 at h hh
  have f3 := f2.add m3 i3 (a' := dest) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v8 m4 at h hh
  nx _x v9 i4 at h hh
  have f4 := f3.add m4 i4 (a' := curve) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have q : (buf + 328).toNat = buf.toNat + 328 := plus (by simp; omega)
  have r : Rest buf 328 528 v9 v9 := .refl
  nx _x v10 d1 at h hh
  have r := r.wrote (stored8 d1) (by omega)
  nx amount v11 g2 at h hh
  obtain rfl := load64_same g2
  nx _x v12 d2 at h hh
  have q9 : (buf + 329).toNat = buf.toNat + 329 := plus (by simp; omega)
  have r := r.wrote (stored64 d2 (by omega)) (by omega)
  nx _x v13 d3 at h hh
  have q7 : (buf + 337).toNat = buf.toNat + 337 := plus (by simp; omega)
  have r := r.wrote (stored8 d3) (by omega)
  nx _x v14 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  nx seeds v15 sg at h hh
  have q4 : (buf + 344).toNat = buf.toNat + 344 := plus (by simp; omega)
  have r := r.wrote (signer_wrote sg (by omega)) (by omega)
  have head := (head_ok hd (by omega)).1.keep (signer_wrote sg (by omega)).touched (by omega) (fun x h => by omega)
  have listed : ∀ p ∈ ([] ++ [(source, 1, 0)] ++ [(s.readU64 args, 0, 0)] ++ [(dest, 1, 0)] ++ [(curve, 0, 1)] : List Seat),
      p.1 ∈ [source, s.readU64 args, dest, curve] ∧ Account p.1 := by
    intro p m
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨by simp, a1⟩
    · exact ⟨by simp, a2⟩
    · exact ⟨by simp, a3⟩
    · exact ⟨by simp, a4⟩
  exact ⟨send_frame (b := buf) (i := 104) (cnt := 4) (n := 328) us e top f4 r hh rfl (by simp) h listed,
    send_spares (b := buf) (i := 104) (cnt := 4) (n := 328) us e top f4 r hh rfl (by simp) h head listed fun p m z => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl
      · simp
      · exact absurd rfl z
      · simp
      · exact absurd rfl z⟩

theorem give_frame {token mint curve authority : UInt64} {u : Unit} {s t : SvmState} (room : 424 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account mint) (a2 : Account curve)
    (h : giveMintByCurve token mint curve authority s = .ok u t) : Frame (fun y => y ∈ [mint, curve]) 424 s t ∧
      Spared (fun y => y ∈ [mint, curve]) (fun y => y ∈ [mint]) s t := by
  unfold giveMintByCurve at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (424 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (424 : UInt64).toNat = 424 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have w : buf.toNat + 424 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 72 184 [] := .start
  nx _x v2 m1 at h hh
  nx _x v3 i1 at h hh
  have f1 := f0.add m1 i1 (a' := mint) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x v4 m2 at h hh
  nx _x v5 i2 at h hh
  have f2 := f1.add m2 i2 (a' := curve) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have q : (buf + 184).toNat = buf.toNat + 184 := plus (by simp; omega)
  have r : Rest buf 184 424 v5 v5 := .refl
  nx _x v6 d1 at h hh
  have r := r.wrote (stored8 d1) (by omega)
  nx _x v7 d2 at h hh
  have q5 : (buf + 185).toNat = buf.toNat + 185 := plus (by simp; omega)
  have r := r.wrote (stored8 d2) (by omega)
  nx _x v8 d3 at h hh
  have q6 : (buf + 186).toNat = buf.toNat + 186 := plus (by simp; omega)
  have r := r.wrote (stored8 d3) (by omega)
  nx _x v9 d4 at h hh
  have q187 : (buf + 187).toNat = buf.toNat + 187 := plus (by simp; omega)
  rw [← UInt64.add_zero (buf + 187)] at d4
  have r := r.wrote (copy_wrote d4 (n := 32) (by decide) (by omega)) (by omega)
  nx _x v10 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  nx seeds v11 sg at h hh
  have q2 : (buf + 240).toNat = buf.toNat + 240 := plus (by simp; omega)
  have r := r.wrote (signer_wrote sg (by omega)) (by omega)
  have head := (head_ok hd (by omega)).1.keep (signer_wrote sg (by omega)).touched (by omega) (fun x h => by omega)
  have listed : ∀ p ∈ ([] ++ [(mint, 1, 0)] ++ [(curve, 0, 1)] : List Seat),
      p.1 ∈ [mint, curve] ∧ Account p.1 := by
    intro p m
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ⟨by simp, a1⟩
    · exact ⟨by simp, a2⟩
  exact ⟨send_frame (b := buf) (i := 72) (cnt := 2) (n := 184) us e top f2 r hh rfl (by simp) h listed,
    send_spares (b := buf) (i := 72) (cnt := 2) (n := 184) us e top f2 r hh rfl (by simp) h head listed fun p m z => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · simp
      · exact absurd rfl z⟩

/-! ### A payment out of an escrow -/

/-- A token account's balance. -/
@[irreducible] def held (s : SvmState) (x : UInt64) : UInt64 := s.readU64 (x + 88 + Tok.amount)

theorem held_same {x : UInt64} {s t : SvmState} (h : Same x s t) (a : Account x) : held t x = held s x :=
  by unfold held; exact h.word a (show Tok.amount.toNat ≤ 4096 by decide)

/-- A mint's supply. -/
def supplyAt (s : SvmState) (x : UInt64) : UInt64 := s.readU64 (x + 88 + Mint.supply)

theorem balance_ok {a v : UInt64} {s t : SvmState} (h : balance a s = .ok v t) : v = held s a ∧ t = s := by
  unfold balance at h
  unfold held
  obtain ⟨e, rfl⟩ := load64_ok.mp h
  exact ⟨e, rfl⟩

/-- **A `handOut` that succeeds moved exactly the amount:** the receiver holds it, and the escrow has that much less
    than it had when the payment began. -/
theorem hand_out {arr args source dest err : UInt64} {u : Unit} {s t : SvmState} (room : 528 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (inp : Input s arr 15) (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest)
    (h : handOut arr args source dest err s = .ok u t) :
    Frame (fun y => y ∈ [source, s.readU64 args, dest, s.readU64 (arr + 8 * 0)]) 528 s t ∧
      Spared (fun y => y ∈ [source, s.readU64 args, dest, s.readU64 (arr + 8 * 0)]) (fun y => y ∈ [source, dest]) s t ∧
      held t dest = s.readU64 (args + 8) ∧ (s.readU64 (args + 8)).toNat ≤ (held s source).toNat ∧
      (held t source).toNat = (held s source).toNat - (s.readU64 (args + 8)).toNat := by
  unfold handOut at h
  simp only [Curve.acc] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨amount, s1, e1, h⟩ := next
  obtain ⟨rfl, rfl⟩ := load64_ok.mp e1
  have next := bind_ok.mp h
  clear h
  obtain ⟨before, s2, e2, h⟩ := next
  obtain ⟨rfl, rfl⟩ := balance_ok e2
  have next := bind_ok.mp h
  clear h
  obtain ⟨tok, s3, e3, h⟩ := next
  obtain ⟨-, rfl⟩ := load64_ok.mp e3
  have next := bind_ok.mp h
  clear h
  obtain ⟨cur, s4, e4, h⟩ := next
  obtain ⟨rfl, rfl⟩ := load64_ok.mp e4
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, m, pay, h⟩ := next
  have both := transfer_frame room top arg a1 a2 a3 (inp.acc 0 (by decide)) pay
  have next := bind_ok.mp h
  clear h
  obtain ⟨d, s5, e5, h⟩ := next
  obtain ⟨rfl, rfl⟩ := balance_ok e5
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, s6, e6, h⟩ := next
  obtain ⟨q1, rfl⟩ := require_ok.mp e6
  have next := bind_ok.mp h
  clear h
  obtain ⟨d2, s7, e7, h⟩ := next
  obtain ⟨rfl, rfl⟩ := balance_ok e7
  obtain ⟨q2, rfl⟩ := require_ok.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q2
  have le := UInt64.le_iff_toNat_le.mp q2.1
  refine ⟨both.1, both.2, eq_of_beq q1, le, ?_⟩
  rw [q2.2, UInt64.toNat_sub_of_le _ _ q2.1]

/-! ### The handover -/

/-- What the program has when the payments begin: its fifteen accounts, each named once. -/
structure Paying (y : SvmState) (arr : UInt64) : Prop where
  input : Input y arr 15
  distinct : ∀ i j : UInt64, i.toNat < 15 → j.toNat < 15 → y.readU64 (arr + 8 * i) = y.readU64 (arr + 8 * j) → i = j
  room : 100000 ≤ y.stackSp.toNat
  top : y.stackSp.toNat < ACC_MEM_LO.toNat

theorem list_word_at {y : SvmState} {arr i : UInt64} (inp : Input y arr 15) (li : i.toNat < 15) :
    y.stackSp.toNat ≤ (arr + 8 * i).toNat ∧ (arr + 8 * i).toNat + 8 ≤ ACC_MEM_LO.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a := inp.low; have b := inp.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  omega

/-- The account at position `i` as the state `y` names it. -/
abbrev nth (y : SvmState) (arr i : UInt64) : UInt64 := y.readU64 (arr + 8 * i)

theorem small4 {a b c d : UInt64} (ha : a.toNat < 15) (hb : b.toNat < 15) (hc : c.toNat < 15) (hd : d.toNat < 15) :
    ∀ j ∈ [a, b, c, d], j.toNat < 15 := by
  intro j m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> assumption

/-- The positions of the accounts that the three calls of a handover may write: both escrows, the share mint and both
    receivers. -/
def written : List UInt64 := [4, 5, 6, 7, 8]

theorem written_small : ∀ j ∈ written, j.toNat < 15 := by
  intro j m
  simp only [written, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> decide

/-- From the state in which the quote mint's address and the amount are on the stack. -/
theorem payments {space : UInt64 → Nat} {arr args err1 err2 due : UInt64} {u v : Unit} {w m1 m2 n : SvmState} (p : Input w arr 15)
    (distinct : ∀ i j : UInt64, i.toNat < 15 → j.toNat < 15 → nth w arr i = nth w arr j → i = j)
    (room : 90000 ≤ w.stackSp.toNat) (top : w.stackSp.toNat < ACC_MEM_LO.toNat)
    (arg : w.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) (below : args.toNat + 16 ≤ arr.toNat) (quote : w.readU64 args = nth w arr 9)
    (spaced : Spaced space w arr 15) (rule : Housed space (Slots w arr 15) w)
    (first : handOut arr args (nth w arr 4) (nth w arr 7) err1 w = .ok u m1) (store : storeU64 args 8 due m1 = .ok () m2)
    (second : handOut arr args (nth w arr 5) (nth w arr 8) err2 m2 = .ok v n) :
    held n (nth w arr 7) = w.readU64 (args + 8) ∧
      (held n (nth w arr 4)).toNat + (w.readU64 (args + 8)).toNat = (held w (nth w arr 4)).toNat ∧
      held n (nth w arr 8) = due ∧ (held n (nth w arr 5)).toNat + due.toNat = (held w (nth w arr 5)).toNat ∧
      Same (nth w arr 6) w n ∧ Same (nth w arr 10) w n ∧ n.stackSp.toNat ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ n.stackSp.toNat + 1056 ∧
      Housed space (Slots w arr 15) n ∧ (∀ i : UInt64, i.toNat < 15 → nth n arr i = nth w arr i) ∧
      ((∀ j ∈ written, readPubkey w (nth w arr 0 + 8) ≠ readPubkey w (nth w arr j + 8)) → Same (nth w arr 0) w n) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have acc (i : UInt64) (li : i.toNat < 15) : Account (nth w arr i) := p.acc i li
  have apart (l : List UInt64) (i : UInt64) (li : i.toNat < 15) (no : i ∉ l) (small : ∀ j ∈ l, j.toNat < 15) :
      ∀ y, y ∈ l.map (nth w arr) → y ≠ nth w arr i ∧ Beside space y (nth w arr i) := by
    intro y my
    obtain ⟨j, mj, rfl⟩ := List.mem_map.mp my
    exact ⟨fun q => no (distinct j i (small j mj) li q ▸ mj), spaced j i (small j mj) li⟩
  have among (l : List UInt64) (small : ∀ j ∈ l, j.toNat < 15) : ∀ y, y ∈ l.map (nth w arr) → Slots w arr 15 y := by
    intro y my
    obtain ⟨j, mj, rfl⟩ := List.mem_map.mp my
    exact ⟨j, small j mj, rfl⟩
  have among1 := among [4, 9, 7, 0] (small4 (by decide) (by decide) (by decide) (by decide))
  have among2 := among [5, 9, 8, 0] (small4 (by decide) (by decide) (by decide) (by decide))
  have h9 : Account (w.readU64 args) := by rw [quote]; exact acc 9 (by decide)
  obtain ⟨f1, k1, got1, le1, left1⟩ := hand_out (by omega) top arg p (acc 4 (by decide)) h9 (acc 7 (by decide)) first
  rw [quote] at f1
  have names1 (i : UInt64) (li : i.toNat < 15) : nth m1 arr i = nth w arr i :=
    f1.word (list_word_at p li).1 (list_word_at p li).2
  have wrote : Wrote (args.toNat + 8) 8 m1 m2 := by
    obtain rfl := store64_ok.mp store
    have e8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
    rw [← e8]; exact wrote64 m1 (by omega)
  have handled2 : settingOf m2 = settingOf m1 := setting_ok store
  have low1 := f1.low
  have room1 := f1.room
  have keeps2 (x : UInt64) (ax : Account x) : Same x m1 m2 := fun a ha =>
    wrote.mem a (by have := ax.1; have := ha.1; omega)
  have names2 (i : UInt64) (li : i.toNat < 15) : nth m2 arr i = nth w arr i := by
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
      have := p.high
      rw [plus (by omega), e1]
    have := (list_word_at p li).2
    exact (wrote.r64 (Or.inr (by omega)) (by omega)).trans (names1 i li)
  have inp2 : Input m2 arr 15 :=
    { low := by rw [wrote.sp]; exact Nat.le_trans low1 p.low
      high := p.high
      acc := fun i li => by
        show Account (nth m2 arr i)
        rw [names2 i li]; exact acc i li
      apart := fun i j li lj => by
        show Aside (nth m2 arr i) (nth m2 arr j)
        rw [names2 i li, names2 j lj]; exact p.apart i j li lj }
  have quote2 : m2.readU64 args = nth w arr 9 := by
    rw [wrote.r64 (p := args) (Or.inl (by omega)) (by omega), f1.word arg.1 (by omega)]
    exact quote
  have due2 : m2.readU64 (args + 8) = due := by
    obtain rfl := store64_ok.mp store
    exact SvmState.readU64_writeU64_same _ _ _
  have h9' : Account (m2.readU64 args) := by rw [quote2]; exact acc 9 (by decide)
  obtain ⟨f2, k2, got2, le2, left2⟩ := hand_out (s := m2) (by rw [wrote.sp]; omega) (by rw [wrote.sp]; omega)
    (by rw [wrote.sp]; exact ⟨Nat.le_trans low1 arg.1, arg.2⟩) inp2 (acc 5 (by decide)) h9' (acc 8 (by decide)) second
  have zero2 : m2.readU64 (arr + 8 * 0) = nth w arr 0 := names2 0 (by decide)
  rw [quote2, zero2] at f2
  rw [due2] at got2 le2 left2
  have rule1 : Housed space (Slots w arr 15) m2 := (f1.housed among1 rule).low handled2 fun a l => wrote.mem a (by omega)
  have kept1 (i : UInt64) (li : i.toNat < 15) (no : i ∉ [4, 9, 7, 0]) : Same (nth w arr i) w m1 :=
    f1.keeps _ (acc i li) (apart [4, 9, 7, 0] i li no (small4 (by decide) (by decide) (by decide) (by decide))) (rule.sub among1)
  have kept2 (i : UInt64) (li : i.toNat < 15) (no : i ∉ [5, 9, 8, 0]) : Same (nth w arr i) m2 n :=
    f2.keeps _ (acc i li) (apart [5, 9, 8, 0] i li no (small4 (by decide) (by decide) (by decide) (by decide))) (rule1.sub among2)
  have fee : held m2 (nth w arr 5) = held w (nth w arr 5) :=
    held_same ((kept1 5 (by decide) (by decide)).trans (keeps2 _ (acc 5 (by decide)))) (acc 5 (by decide))
  have receiver : held n (nth w arr 7) = held m1 (nth w arr 7) :=
    held_same ((keeps2 _ (acc 7 (by decide))).trans (kept2 7 (by decide) (by decide))) (acc 7 (by decide))
  have escrow : held n (nth w arr 4) = held m1 (nth w arr 4) :=
    held_same ((keeps2 _ (acc 4 (by decide))).trans (kept2 4 (by decide) (by decide))) (acc 4 (by decide))
  rw [fee] at le2 left2
  have low2 := f2.low
  have room2 := f2.room
  have curve_kept (others : ∀ j ∈ written, readPubkey w (nth w arr 0 + 8) ≠ readPubkey w (nth w arr j + 8)) : Same (nth w arr 0) w n := by
    have c0 := acc 0 (by decide)
    have first_kept : Same (nth w arr 0) w m1 := by
      refine k1 space _ c0 (fun y my => ?_) (rule.sub fun y my => among1 y (by rw [quote] at my; exact my)) fun y my => ?_
      · rw [quote] at my
        have : y ∈ [4, 9, 7, 0].map (nth w arr) := my
        obtain ⟨j, mj, rfl⟩ := List.mem_map.mp this
        exact spaced j 0 (small4 (by decide) (by decide) (by decide) (by decide) j mj) (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at my
        rcases my with rfl | rfl
        · exact others 4 (by decide)
        · exact others 7 (by decide)
    have both : Same (nth w arr 0) w m2 := first_kept.trans (keeps2 _ c0)
    refine both.trans (k2 space _ c0 (fun y my => ?_) (rule1.sub fun y my => among2 y (by rw [quote2, zero2] at my; exact my))
        fun y my => ?_)
    · rw [quote2, zero2] at my
      have : y ∈ [5, 9, 8, 0].map (nth w arr) := my
      obtain ⟨j, mj, rfl⟩ := List.mem_map.mp this
      exact spaced j 0 (small4 (by decide) (by decide) (by decide) (by decide) j mj) (by decide)
    · rw [both.key c0 (by decide)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      · rw [((kept1 5 (by decide) (by decide)).trans (keeps2 _ (acc 5 (by decide)))).key (acc 5 (by decide)) (by decide)]
        exact others 5 (by decide)
      · rw [((kept1 8 (by decide) (by decide)).trans (keeps2 _ (acc 8 (by decide)))).key (acc 8 (by decide)) (by decide)]
        exact others 8 (by decide)
  refine ⟨receiver.trans got1, by rw [escrow]; omega, got2, by omega,
    ((kept1 6 (by decide) (by decide)).trans (keeps2 _ (acc 6 (by decide)))).trans (kept2 6 (by decide) (by decide)),
    ((kept1 10 (by decide) (by decide)).trans (keeps2 _ (acc 10 (by decide)))).trans (kept2 10 (by decide) (by decide)),
    by rw [wrote.sp] at low2; omega, by rw [wrote.sp] at room2; omega, f2.housed among2 rule1,
    fun i li => ?_, curve_kept⟩
  exact (f2.word (by rw [wrote.sp]; exact Nat.le_trans low1 (list_word_at p li).1) (list_word_at p li).2).trans (names2 i li)

/-- What `handover` does after the curve record is written. -/
def payOut (arr c : Ptr) (due : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 16
  storeU64 args 0 (← Curve.acc arr 9)
  storeU64 args 8 (← loadU64 c Crv.reserve)
  handOut arr args (← Curve.acc arr 4) (← Curve.acc arr 7) errReserveMoved
  storeU64 args 8 due
  handOut arr args (← Curve.acc arr 5) (← Curve.acc arr 8) errBufferMoved
  let mint ← Curve.acc arr 6
  giveMintByCurve (← Curve.acc arr 10) mint (← Curve.acc arr 0) (← keyAt arr 3)
  requireMintAuthority mint (← Curve.acc arr 3) errHandoverAuthority
  SolanaM.require ((← supply mint) == (← loadU64 c Crv.supply)) errHandoverSupply

/-- The payments of a handover, from the state `y` in which they begin. -/
theorem paid_out {space : UInt64 → Nat} {arr c due : UInt64} {u : Unit} {y t : SvmState} (run : payOut arr c due y = .ok u t) (p : Paying y arr)
    (curve : c = nth y arr 0 + 88) (spaced : Spaced space y arr 15) (rule : Housed space (Slots y arr 15) y) :
    held t (nth y arr 7) = y.readU64 (c + Crv.reserve) ∧
      (held t (nth y arr 4)).toNat + (y.readU64 (c + Crv.reserve)).toNat = (held y (nth y arr 4)).toNat ∧
      held t (nth y arr 8) = due ∧ (held t (nth y arr 5)).toNat + due.toNat = (held y (nth y arr 5)).toNat ∧
      supplyAt t (nth y arr 6) = t.readU64 (c + Crv.supply) ∧
      ((∀ j ∈ written, readPubkey y (nth y arr 0 + 8) ≠ readPubkey y (nth y arr j + 8)) → Same (nth y arr 0) y t) := by
  have h := run
  unfold payOut at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := p.top
  have room := p.room
  have next := bind_ok.mp h
  clear h
  obtain ⟨args, a0, al, h⟩ := next
  have handled0 := setting_ok al
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (show (16 : UInt64).toNat ≤ y.stackSp.toNat by
    show 16 ≤ y.stackSp.toNat
    omega)
  have n16 : (16 : UInt64).toNat = 16 := rfl
  rw [n16] at e us
  have low := p.input.low
  have high := p.input.high
  have args8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have next := bind_ok.mp h
  clear h
  obtain ⟨quote, a1, q9, h⟩ := next
  obtain ⟨rfl, same0⟩ := load64_ok.mp q9
  subst a0
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, a2, store0, h⟩ := next
  have est0 := store64_ok.mp store0
  rw [UInt64.add_zero] at est0
  have next := bind_ok.mp h
  clear h
  obtain ⟨reserve, a3, l1, h⟩ := next
  obtain ⟨rfl, same1⟩ := load64_ok.mp l1
  subst a3
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, w, store8, h⟩ := next
  have est8 := store64_ok.mp store8
  have handled : settingOf w = settingOf y := (setting_ok store8).trans ((setting_ok store0).trans handled0)
  have block : Wrote args.toNat 16 a1 w := by
    have first : Wrote args.toNat 8 a1 a2 := by rw [est0]; exact wrote64 a1 (by omega)
    have second : Wrote (args.toNat + 8) 8 a2 w := by rw [est8, ← args8]; exact wrote64 a2 (by omega)
    exact (first.wide (Nat.le_refl _) (by omega)).also (second.wide (by omega) (by omega))
  have spn : a1.stackSp.toNat = args.toNat := by rw [sp]
  have wsp : w.stackSp.toNat + 16 = y.stackSp.toNat := by rw [block.sp]; omega
  have wsp_args : w.stackSp.toNat ≤ args.toNat := by rw [block.sp]; omega
  have old (z : UInt64) (above : y.stackSp.toNat ≤ z.toNat) (fit : z.toNat + 8 ≤ 2 ^ 64) : w.readU64 z = y.readU64 z :=
    (block.r64 (Or.inr (by omega)) fit).trans (us.r64 above fit)
  have same (z : UInt64) (az : Account z) : Same z y w := fun b hb => by
    have := az.1; have := hb.1
    exact (block.mem b (Or.inr (by omega))).trans (us.mem b (by omega))
  have names (i : UInt64) (li : i.toNat < 15) : nth w arr i = nth y arr i := by
    have at_ := list_word_at p.input li
    exact old _ at_.1 (by omega)
  have inp : Input w arr 15 :=
    { low := by omega
      high := high
      acc := fun i li => by
        show Account (nth w arr i)
        rw [names i li]; exact p.input.acc i li
      apart := fun i j li lj => by
        show Aside (nth w arr i) (nth w arr j)
        rw [names i li, names j lj]; exact p.input.apart i j li lj }
  have distinct (i j : UInt64) (li : i.toNat < 15) (lj : j.toNat < 15) (q : nth w arr i = nth w arr j) : i = j :=
    p.distinct i j li lj (by rwa [names i li, names j lj] at q)
  have quoted : w.readU64 args = nth w arr 9 := by
    have zero : w.readU64 args = a2.readU64 args := by
      rw [est8]
      exact (wrote64 a2 (by omega)).r64 (Or.inl (by omega)) (by omega)
    have at_ := list_word_at p.input (i := 9) (by decide)
    rw [zero, names 9 (by decide), est0, SvmState.readU64_writeU64_same]
    exact us.r64 at_.1 (by omega)
  have amount : w.readU64 (args + 8) = y.readU64 (c + Crv.reserve) := by
    rw [est8, SvmState.readU64_writeU64_same]
    have a0' := p.input.acc 0 (by decide)
    have big := a0'.2; have small := a0'.1
    have zero : (nth y arr 0).toNat = (y.readU64 (arr + 8 * 0)).toNat := rfl
    have e1 : c.toNat = (nth y arr 0).toNat + 88 := by rw [curve]; exact plus (by have : (88 : UInt64).toNat = 88 := rfl; have : (nth y arr 0).toNat < 2 ^ 62 := a0'.2; omega)
    have r200 : Crv.reserve.toNat = 200 := rfl
    have e2 : (c + Crv.reserve).toNat = (nth y arr 0).toNat + 288 := by rw [plus (by omega), e1, r200]
    have : Wrote args.toNat 8 a1 a2 := by rw [est0]; exact wrote64 a1 (by omega)
    rw [this.r64 (Or.inr (by omega)) (by omega)]
    exact us.r64 (by omega) (by omega)
  have rule_w : Housed space (Slots w arr 15) w :=
    (rule.low handled fun b l => (block.mem b (Or.inr (by omega))).trans (us.mem b (by omega))).sub <| by
      rintro _ ⟨i, li, rfl⟩
      exact ⟨i, li, names i li⟩
  have spaced_w : Spaced space w arr 15 := spaced.of names
  have next := bind_ok.mp h
  clear h
  obtain ⟨v4, b0, l4, h⟩ := next
  obtain ⟨rfl, q⟩ := load64_ok.mp l4
  subst b0
  have next := bind_ok.mp h
  clear h
  obtain ⟨v7, b1, l7, h⟩ := next
  obtain ⟨rfl, q⟩ := load64_ok.mp l7
  subst b1
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, m1, first, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, m2, store, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨v5, b2, l5, h⟩ := next
  obtain ⟨e5, q⟩ := load64_ok.mp l5
  subst b2
  have next := bind_ok.mp h
  clear h
  obtain ⟨v8, b3, l8, h⟩ := next
  obtain ⟨e8, q⟩ := load64_ok.mp l8
  subst b3
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, n, second, h⟩ := next
  have first' : handOut arr args (nth w arr 4) (nth w arr 7) errReserveMoved w = .ok () m1 := first
  have m1_names (i : UInt64) (li : i.toNat < 15) : m2.readU64 (arr + 8 * i) = nth w arr i := by
    have h9 : Account (w.readU64 args) := by rw [quoted]; exact inp.acc 9 (by decide)
    have f1 := (hand_out (by omega) (by omega) ⟨wsp_args, by omega⟩ inp (inp.acc 4 (by decide)) h9 (inp.acc 7 (by decide)) first').1
    have at_ := list_word_at inp li
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2' : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    have : Wrote (args.toNat + 8) 8 m1 m2 := by
      rw [store64_ok.mp store, ← args8]; exact wrote64 m1 (by omega)
    exact (this.r64 (Or.inr (by omega)) (by omega)).trans (f1.word at_.1 at_.2)
  rw [show v5 = nth w arr 5 from e5.trans (m1_names 5 (by decide)),
    show v8 = nth w arr 8 from e8.trans (m1_names 8 (by decide))] at second
  obtain ⟨r7, r4, r8, r5, mint, -, low_n, room_n, housed_n, names_n, curve_n⟩ := payments inp distinct (by omega) (by omega)
    ⟨wsp_args, by omega⟩ (by omega) quoted spaced_w rule_w first' store second
  have next := bind_ok.mp h
  clear h
  obtain ⟨v6, c0, l6, h⟩ := next
  obtain ⟨e6, q⟩ := load64_ok.mp l6
  subst c0
  have next := bind_ok.mp h
  clear h
  obtain ⟨v10, c1, l10, h⟩ := next
  obtain ⟨e10, q⟩ := load64_ok.mp l10
  subst c1
  have next := bind_ok.mp h
  clear h
  obtain ⟨v0, c2, l0, h⟩ := next
  obtain ⟨e0, q⟩ := load64_ok.mp l0
  subst c2
  have next := bind_ok.mp h
  clear h
  obtain ⟨v3, c3, l3, h⟩ := next
  obtain ⟨-, q⟩ := load64_ok.mp l3
  subst c3
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, g, give, h⟩ := next
  have e6' : v6 = nth w arr 6 := e6.trans (names_n 6 (by decide))
  have e0' : v0 = nth w arr 0 := e0.trans (names_n 0 (by decide))
  have e10' : v10 = nth w arr 10 := e10.trans (names_n 10 (by decide))
  rw [e6', e0', e10'] at give
  rw [e6'] at h
  have both := give_frame (by omega) (by omega) (inp.acc 6 (by decide)) (inp.acc 0 (by decide)) give
  have f3 := both.1
  have rule_n : Housed space (fun y => y ∈ [nth w arr 6, nth w arr 0]) n := housed_n.sub fun y my => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl
    · exact ⟨6, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  have kept (i : UInt64) (li : i.toNat < 15) (no : i ∉ [6, 0]) : Same (nth w arr i) n g := by
    refine f3.keeps _ (inp.acc i li) (fun y my => ?_) rule_n
    have : y ∈ [6, 0].map (nth w arr) := my
    obtain ⟨j, mj, rfl⟩ := List.mem_map.mp this
    have lj : j.toNat < 15 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl <;> decide
    exact ⟨fun q => no (distinct j i lj li q ▸ mj), spaced_w j i lj li⟩
  have next := bind_ok.mp h
  clear h
  obtain ⟨v3', d0, l3', h⟩ := next
  obtain ⟨-, rfl⟩ := load64_ok.mp l3'
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, d1, authority, h⟩ := next
  have auth : d1 = d0 := by
    unfold requireMintAuthority at authority
    have next := bind_ok.mp authority
    clear authority
    obtain ⟨_, _, q1, authority⟩ := next
    obtain ⟨-, rfl⟩ := load32_ok.mp q1
    have next := bind_ok.mp authority
    clear authority
    obtain ⟨_, _, q2, authority⟩ := next
    obtain ⟨-, rfl⟩ := require_ok.mp q2
    have next := bind_ok.mp authority
    clear authority
    obtain ⟨_, _, q3, authority⟩ := next
    obtain ⟨-, rfl⟩ := (pubkeyEq_ok_iff _ _ _ _ _).mp q3
    exact (require_ok.mp authority).2
  rw [auth] at h
  unfold supply at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨s6, d2, q4, h⟩ := next
  obtain ⟨e4, q⟩ := load64_ok.mp q4
  subst d2
  have next := bind_ok.mp h
  clear h
  obtain ⟨sc, d3, q5, h⟩ := next
  obtain ⟨e7, q⟩ := load64_ok.mp q5
  subst d3
  obtain ⟨q6, last⟩ := require_ok.mp h
  subst last
  have final (i : UInt64) (li : i.toNat < 15) (no : i ∉ [6, 0]) : held t (nth w arr i) = held n (nth w arr i) :=
    held_same (kept i li no) (inp.acc i li)
  have c0 := inp.acc 0 (by decide)
  have curve_end (others : ∀ j ∈ written, readPubkey y (nth y arr 0 + 8) ≠ readPubkey y (nth y arr j + 8)) : Same (nth y arr 0) y t := by
    have y0 := p.input.acc 0 (by decide)
    have others_w : ∀ j ∈ written, readPubkey w (nth w arr 0 + 8) ≠ readPubkey w (nth w arr j + 8) := fun j mj => by
      have lj := written_small j mj
      rw [names 0 (by decide), names j lj, (same _ y0).key y0 (by decide), (same _ (p.input.acc j lj)).key (p.input.acc j lj) (by decide)]
      exact others j mj
    have upto := curve_n others_w
    have last : Same (nth w arr 0) n t := by
      refine both.2 space _ c0 (fun z mz => ?_) rule_n fun z mz => ?_
      · have : z ∈ [6, 0].map (nth w arr) := mz
        obtain ⟨j, mj, rfl⟩ := List.mem_map.mp this
        have lj : j.toNat < 15 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
          rcases mj with rfl | rfl <;> decide
        exact spaced_w j 0 lj (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mz
        subst mz
        rw [upto.key c0 (by decide), mint.key (inp.acc 6 (by decide)) (by decide)]
        exact others_w 6 (by decide)
    have all := (upto.trans last)
    rw [names 0 (by decide)] at all
    exact (same _ y0).trans all
  rw [← names 4 (by decide), ← names 5 (by decide), ← names 6 (by decide), ← names 7 (by decide), ← names 8 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, curve_end⟩
  · rw [final 7 (by decide) (by decide), r7]; exact amount
  · rw [final 4 (by decide) (by decide), ← amount, r4]
    exact congrArg UInt64.toNat (held_same (same _ (p.input.acc 4 (by decide))) (p.input.acc 4 (by decide))
      |> fun q => by rw [names 4 (by decide)]; exact q)
  · rw [final 8 (by decide) (by decide)]; exact r8
  · rw [final 5 (by decide) (by decide), r5]
    exact congrArg UInt64.toNat (by rw [names 5 (by decide)]; exact held_same (same _ (p.input.acc 5 (by decide))) (p.input.acc 5 (by decide)))
  · unfold supplyAt
    exact e4.symm.trans ((eq_of_beq q6).trans e7)

/-! ### From the entry to the payments: nothing is called -/

macro "bx " x:ident e:ident " at " h:ident : tactic =>
  `(tactic| (have next := bind_ok.mp $h; clear $h; obtain ⟨_, $x, $e, $h⟩ := next))

/-- One more write, into the block that was just allocated. -/
theorem grow {k a n : Nat} {s t u : SvmState} (us : Uses k s t) (w : Wrote a n t u) (h : a + n ≤ s.stackSp.toNat) : Uses k s u :=
  ⟨fun x l => (w.mem x (by omega)).trans (us.mem x l), by rw [w.sp]; exact us.low, by rw [w.sp]; exact us.room,
    w.calls.trans us.calls⟩

theorem off {p o : UInt64} {n : Nat} (e : o.toNat = n) (h : p.toNat + n < 2 ^ 64) : (p + o).toNat = p.toNat + n := by
  subst e; exact plus (by omega)

instance (p : UInt64) : Reads (quoteKey p) := by unfold quoteKey; infer_instance
instance (p : UInt64) : Reads (registerKey p) := by unfold registerKey; infer_instance
instance (a q p e : UInt64) : Reads (emptyReceiver a q p e) := by only_reads [emptyReceiver]
instance (a : UInt64) : Reads (instructionsHead a) := by only_reads [instructionsHead]
instance (c : UInt64) : Reads (bufferDue c) := by only_reads [bufferDue]
instance (b p t : UInt64) : Silent (configDiff b.toUInt8 p t) := by silent [configDiff, addressTail]
instance (b : UInt8) (p t : UInt64) : Silent (configDiff b p t) := by silent [configDiff, addressTail]
instance (a e : UInt64) : Silent (configRecord a e) := by silent [configRecord, registerKey]
instance (a : UInt64) : Silent (releaseRecord a) := by silent [releaseRecord, registerKey]
instance (a d c : UInt64) : Silent (boundRelease a d c) := by silent [boundRelease, quoteKey]
instance (a c r : UInt64) (b : UInt8) : Silent (signingPool a c r b) := by silent [signingPool]
instance (a q p e : UInt64) : Silent (emptyReceiver a q p e) := by silent [emptyReceiver]
instance (a : UInt64) : Silent (instructionsHead a) := by silent [instructionsHead]
instance (a i o : UInt64) : Silent (instructionAt a i o) := by silent [instructionAt]
instance (a p k : UInt64) : Silent (requireFinalizeNext a p k) := by silent [requireFinalizeNext]
instance (a r : UInt64) : Silent (freshEvidence a r) := by silent [freshEvidence, readClock]
instance (c : UInt64) : Silent (bufferDue c) := by silent [bufferDue]
instance (a d c p : UInt64) : Silent (handoverChecks a d c p) := by silent [handoverChecks]
instance (a o : UInt64) : Silent (evidenceCommitment a o) := by silent [evidenceCommitment]
instance (a o : UInt64) : Silent (dataCommitment a o) := by silent [dataCommitment]
instance (a c d : UInt64) : Silent (handoverRecord a c d) := by silent [handoverRecord]

/-- What is left only reads. -/
macro "only_reads_left " h:ident : tactic =>
  `(tactic| repeat
    (have next := bind_ok.mp $h; clear $h; obtain ⟨_, _, e, $h⟩ := next; rw [reads e] at $h:ident))

instance (a : UInt64) : Reads (releaseRecord a) := by only_reads [releaseRecord]

theorem config_uses {bump : UInt8} {program target r : UInt64} {s t : SvmState} (h : configDiff bump program target s = .ok r t)
    (room : 136 ≤ s.stackSp.toNat) : Uses 136 s t := by
  unfold configDiff addressTail at h
  simp only [bind_assoc] at h
  bx x al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (136 : UInt64).toNat ≤ s.stackSp.toNat from room)
  rename_i b
  have n : (136 : UInt64).toNat = 136 := rfl
  rw [n] at e us
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  have w : b.toNat + 136 < 2 ^ 64 := by omega
  bx y1 d1 at h
  have p0 := off (p := b) (o := 0) (n := 0) rfl (by omega)
  have us := grow us (stored32 d1 (by omega)) (by omega)
  bx y2 d2 at h
  have p4 := off (p := b) (o := 4) (n := 4) rfl (by omega)
  have us := grow us (stored8 d2) (by omega)
  bx y3 d3 at h
  have p16 := off (p := b) (o := 16) (n := 16) rfl (by omega)
  have us := grow us (stored64 d3 (by omega)) (by omega)
  bx y4 d4 at h
  have p24 := off (p := b) (o := 24) (n := 24) rfl (by omega)
  have us := grow us (stored64 d4 (by omega)) (by omega)
  bx y5 d5 at h
  have p32 := off (p := b) (o := 32) (n := 32) rfl (by omega)
  have us := grow us (stored32 d5 (by omega)) (by omega)
  bx y6 d6 at h
  have p36 := off (p := b) (o := 36) (n := 36) rfl (by omega)
  have us := grow us (stored8 d6) (by omega)
  have p40 := off (p := b) (o := 40) (n := 40) rfl (by omega)
  bx y7 m1 at h
  have us := grow us (curve_part (n := 136) m1 (by decide) w) (by omega)
  bx y8 m2 at h
  have us := grow us (curve_part (n := 136) m2 (by decide) w) (by omega)
  bx y9 m3 at h
  have us := grow us (curve_part (n := 136) m3 (by decide) w) (by omega)
  bx z1 sha at h
  have us := grow us (in_sha (n := 136) sha (by decide) w) (by omega)
  bx z2 q at h
  rw [reads q] at h
  bx z3 q2 at h
  rw [reads q2] at h
  split at h <;> rw [reads h] <;> exact us

theorem release_uses {arr data c r : UInt64} {s t : SvmState} (h : boundRelease arr data c s = .ok r t)
    (room : 136 ≤ s.stackSp.toNat) : Uses 136 s t := by
  unfold boundRelease configRecord at h
  simp only [bind_assoc, pure_bind] at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  rw [reads q2] at h
  bx a3 q3 at h
  rw [reads q3] at h
  bx a4 q4 at h
  rw [(record_ok q4).2] at h
  bx a5 q5 at h
  rw [reads q5] at h
  bx a6 q6 at h
  have us := config_uses q6 room
  only_reads_left h
  rw [reads h]
  exact us

theorem pool_uses {pool c r : UInt64} {bump : UInt8} {u : Unit} {s t : SvmState} (h : signingPool pool c r bump s = .ok u t)
    (room : 168 ≤ s.stackSp.toNat) : Uses 168 s t := by
  unfold signingPool at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  have us := (diff_uses q2 room).1
  rw [reads h]
  exact us

theorem instruction_wrote {sysvar index out : UInt64} {b : Bool} {s t : SvmState} (h : instructionAt sysvar index out s = .ok b t)
    (w : out.toNat + 32 < 2 ^ 64) : Wrote out.toNat 32 s t := by
  have none (x : SvmState) : Wrote out.toNat 32 x x := ⟨fun _ _ => rfl, rfl, rfl⟩
  unfold instructionAt at h
  repeat' (first
    | (obtain ⟨-, rfl⟩ := pure_ok.mp h; exact none _)
    | (have next := bind_ok.mp h; clear h; obtain ⟨_, _, e, h⟩ := next; rw [reads e] at *)
    | split at h)
  all_goals
    bx y1 d1 at h
    have p0 := off (p := out) (o := 0) (n := 0) rfl (by omega)
    have a1 := (stored64 d1 (by omega)).wide (a := out.toNat) (n := 32) (by omega) (by omega)
    bx y2 d2 at h
    have p8 := off (p := out) (o := 8) (n := 8) rfl (by omega)
    have a2 := a1.also ((stored64 d2 (by omega)).wide (a := out.toNat) (n := 32) (by omega) (by omega))
    bx y3 d3 at h
    have p16 := off (p := out) (o := 16) (n := 16) rfl (by omega)
    have a3 := a2.also ((stored64 d3 (by omega)).wide (a := out.toNat) (n := 32) (by omega) (by omega))
    bx y4 d4 at h
    have p24 := off (p := out) (o := 24) (n := 24) rfl (by omega)
    have a4 := a3.also ((stored64 d4 (by omega)).wide (a := out.toNat) (n := 32) (by omega) (by omega))
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact a4

theorem next_uses {sysvar program key : UInt64} {u : Unit} {s t : SvmState} (h : requireFinalizeNext sysvar program key s = .ok u t)
    (room : 32 ≤ s.stackSp.toNat) : Uses 32 s t := by
  unfold requireFinalizeNext at h
  bx x al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (32 : UInt64).toNat ≤ s.stackSp.toNat from room)
  rename_i b
  have n : (32 : UInt64).toNat = 32 := rfl
  rw [n] at e us
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  have us := grow us (instruction_wrote q2 (by omega)) (by omega)
  only_reads_left h
  rw [reads h]
  exact us

theorem evidence_uses {evidence r : UInt64} {u : Unit} {s t : SvmState} (h : freshEvidence evidence r s = .ok u t)
    (room : 40 ≤ s.stackSp.toNat) : Uses 40 s t := by
  unfold freshEvidence readClock at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  rw [reads q2] at h
  bx a3 q3 at h
  rw [reads q3] at h
  bx a4 q4 at h
  rw [reads q4] at h
  bx a5 q5 at h
  rw [reads q5] at h
  bx x al at h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (40 : UInt64).toNat ≤ s.stackSp.toNat from room)
  rename_i b _
  have n : (40 : UInt64).toNat = 40 := rfl
  rw [n] at e us
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  bx a6 q6 at h
  obtain ⟨_, a8, c1, c2⟩ := bind_ok.mp q6
  obtain ⟨-, rfl⟩ := require_ok.mp c2
  have us := grow us (clock_wrote c1 (by omega)) (by omega)
  bx a7 q7 at h
  rw [reads q7] at h
  rw [reads h]
  exact us

theorem checks_uses {arr data c program : UInt64} {u : Unit} {s t : SvmState} (h : handoverChecks arr data c program s = .ok u t)
    (room : 1000 ≤ s.stackSp.toNat) : Uses 376 s t := by
  unfold handoverChecks at h
  try simp only [bind_assoc, pure_bind] at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  rw [reads q2] at h
  bx a3 q3 at h
  rw [reads q3] at h
  bx a4 q4 at h
  rw [reads q4] at h
  bx a5 q5 at h
  have u1 := release_uses q5 (by omega)
  bx a6 q6 at h
  rw [reads q6] at h
  bx a7 q7 at h
  rw [reads q7] at h
  bx a7' q7' at h
  rw [reads q7'] at h
  bx a8 q8 at h
  have u2 := pool_uses q8 (by have := u1.room; omega)
  bx b1 p1 at h
  rw [reads p1] at h
  bx b2 p2 at h
  rw [reads p2] at h
  bx b3 p3 at h
  rw [reads p3] at h
  bx b4 p4 at h
  rw [reads p4] at h
  bx b5 p5 at h
  rw [reads p5] at h
  bx b6 p6 at h
  rw [reads p6] at h
  bx b7 p7 at h
  rw [reads p7] at h
  bx b8 p8 at h
  have u3 := next_uses p8 (by have := u1.room; have := u2.room; omega)
  bx c1 r1 at h
  rw [reads r1] at h
  bx c2 r2 at h
  rw [reads r2] at h
  bx c3 r3 at h
  rw [reads r3] at h
  bx c4 r4 at h
  rw [reads r4] at h
  bx c5 r5 at h
  rw [reads r5] at h
  bx c6 r6 at h
  have u4 := evidence_uses r6 (by have := u1.room; have := u2.room; have := u3.room; omega)
  rw [reads h]
  exact ((u1.trans u2).trans u3).trans u4

/-! ### The record a handover writes -/

/-- From `s` to `t` the stack in use keeps its bytes, and so does everything but the phase of the record at `c` and its
    bytes from `buffer` on. -/
structure Into (c : UInt64) (k : Nat) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → ¬ (c.toNat + 8 ≤ a.toNat ∧ a.toNat < c.toNat + 9) →
    ¬ (c.toNat + 264 ≤ a.toNat ∧ a.toNat < c.toNat + 648) → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k

theorem Into.trans {c : UInt64} {j k : Nat} {s t u : SvmState} (a : Into c j s t) (b : Into c k t u) : Into c (j + k) s u :=
  ⟨fun x h y z => (b.mem x (Nat.le_trans a.low h) y z).trans (a.mem x h y z), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega⟩

theorem Into.of_uses {c : UInt64} {k : Nat} {s t : SvmState} (u : Uses k s t) : Into c k s t :=
  ⟨fun a h _ _ => u.mem a h, u.low, u.room⟩

theorem Into.of_wrote {c : UInt64} {a n : Nat} {s t : SvmState} (w : Wrote a n s t)
    (h : c.toNat + 264 ≤ a ∧ a + n ≤ c.toNat + 648 ∨ c.toNat + 8 ≤ a ∧ a + n ≤ c.toNat + 9) : Into c 0 s t :=
  ⟨fun x _ y z => w.mem x (by omega), by rw [w.sp]; exact Nat.le_refl _, by rw [w.sp]; exact Nat.le_refl _⟩

theorem evidence_into {acc c : UInt64} {u : Unit} {s t : SvmState} (q8 : evidenceCommitment acc (c + Crv.evidence) s = .ok u t)
    (room : 56 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) (w : c.toNat + 648 < 2 ^ 64) :
    Into c 56 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have into (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n < 648) : (c + o).toNat = c.toNat + n := off e (by omega)
  unfold evidenceCommitment at q8
  bx x al at q8
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (56 : UInt64).toNat ≤ s.stackSp.toNat from room)
  rename_i b
  have n : (56 : UInt64).toNat = 56 := rfl
  rw [n] at e us
  have wb : b.toNat + 56 < 2 ^ 64 := by omega
  bx y1 d1 at q8
  have p0 := off (p := b) (o := 0) (n := 0) rfl (by omega)
  have us := grow us (stored64 d1 (by omega)) (by omega)
  have p8 := off (p := b) (o := 8) (n := 8) rfl (by omega)
  bx y2 d2 at q8
  have us := grow us (curve_part (n := 56) d2 (by decide) wb) (by omega)
  bx y3 d3 at q8
  have us := grow us (curve_part (n := 56) d3 (by decide) wb) (by omega)
  bx y4 d4 at q8
  rw [reads d4] at q8
  bx y5 d5 at q8
  have us := grow us (curve_part (n := 56) d5 (by decide) wb) (by omega)
  bx y6 sha at q8
  have at_ := into Crv.evidence 408 rfl (by omega)
  have out := Into.of_wrote (c := c) (sha_wrote sha (by omega)) (Or.inl (by omega))
  rw [reads q8]
  exact (Into.of_uses us).trans out

theorem data_into {acc c : UInt64} {u : Unit} {s t : SvmState} (p2 : dataCommitment acc (c + Crv.preState) s = .ok u t)
    (room : 16 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) (w : c.toNat + 648 < 2 ^ 64) :
    Into c 16 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have into (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n < 648) : (c + o).toNat = c.toNat + n := off e (by omega)
  have z0 (x : UInt64) : x + 0 = x := UInt64.add_zero x
  unfold dataCommitment at p2
  bx x al at p2
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (16 : UInt64).toNat ≤ s.stackSp.toNat from room)
  rename_i b
  have n : (16 : UInt64).toNat = 16 := rfl
  rw [n] at e us
  have wb : b.toNat + 16 < 2 ^ 64 := by omega
  bx y1 d1 at p2
  rw [reads d1] at p2
  bx y2 d2 at p2
  rw [← z0 b] at d2
  have us := grow us (curve_part (n := 16) d2 (by decide) wb) (by omega)
  bx y3 sha at p2
  have at_ := into Crv.preState 440 rfl (by omega)
  have out := Into.of_wrote (c := c) (sha_wrote sha (by omega)) (Or.inl (by omega))
  rw [reads p2]
  exact (Into.of_uses us).trans out

/-- What the record write leaves: every byte but its own, the reserve and target, the supply of the mint and the buffer
    that is due. -/
theorem record_writes {arr c due : UInt64} {u : Unit} {s t : SvmState} (h : handoverRecord arr c due s = .ok u t)
    (p : Paying s arr) (curve : c = nth s arr 0 + 88) :
    Into c 72 s t ∧ t.readU64 (c + Crv.supply) = supplyAt s (nth s arr 6) ∧ t.readU64 (c + Crv.bufferPaid) = due := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := p.top
  have room := p.room
  have c0 := p.input.acc 0 (by decide)
  have c6 := p.input.acc 6 (by decide)
  have big : (nth s arr 0).toNat < 2 ^ 62 := c0.2
  have small : ACC_MEM_LO.toNat ≤ (nth s arr 0).toNat := c0.1
  have cn : c.toNat = (nth s arr 0).toNat + 88 := by rw [curve]; exact off rfl (by omega)
  have w : c.toNat + 648 < 2 ^ 64 := by omega
  have into (o : UInt64) (n : Nat) (e : o.toNat = n) (l : n < 648) : (c + o).toNat = c.toNat + n := off e (by omega)
  have z0 (x : UInt64) : x + 0 = x := UInt64.add_zero x
  have copy {o src : UInt64} {n : Nat} {x y : SvmState} {v : Unit} (e : o.toNat = n) (l : 264 ≤ n ∧ n + 32 ≤ 648)
      (d : pubkeyCopy (c + o) src x = .ok v y) : Into c 0 x y := by
    have at_ := into o n e (by omega)
    rw [← z0 (c + o)] at d
    exact Into.of_wrote (copy_wrote d (n := 32) (by decide) (by omega)) (Or.inl (by omega))
  unfold handoverRecord at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  have i1 := copy (n := 344) rfl (by omega) q2
  bx a3 q3 at h
  rw [reads q3] at h
  bx a4 q4 at h
  have i2 := i1.trans (copy (n := 312) rfl (by omega) q4)
  bx a5 q5 at h
  rw [reads q5] at h
  bx a6 q6 at h
  have i3 := i2.trans (copy (n := 544) rfl (by omega) q6)
  bx a7 q7 at h
  rw [reads q7] at h
  bx ev q8 at h
  have i4 : Into c 56 s ev := i3.trans (evidence_into q8 (by have := i3.room; omega) (by have := i3.low; omega) w)
  bx b1 p1 at h
  rw [reads p1] at h
  bx pre p2 at h
  have i5 : Into c 72 s pre := i4.trans (data_into p2 (by have := i4.room; omega) (by have := i4.low; omega) w)
  have keeps (x o : UInt64) (ax : Account x) (l : o.toNat ≤ 4096) (ne : Aside x (nth s arr 0)) (nz : x ≠ nth s arr 0)
      {k : Nat} {z : SvmState} (i : Into c k s z) : z.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
    have xb := ax.2; have xs := ax.1
    have e88 : (x + 88).toNat = x.toNat + 88 := off rfl (by omega)
    have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e88]
    have far : x.toNat + 10328 ≤ (nth s arr 0).toNat ∨ (nth s arr 0).toNat + 10328 ≤ x.toNat := by
      rcases ne with q | q | q
      · exact absurd q nz
      · exact Or.inl q
      · exact Or.inr q
    exact read64_same (by omega) fun y l1 l2 => i.mem y (by omega) (by omega) (by omega)
  have ne6 : nth s arr 6 ≠ nth s arr 0 := fun q => by
    have := p.distinct 6 0 (by decide) (by decide) q
    exact absurd this (by decide)
  bx c1 r1 at h
  rw [reads r1] at h
  bx c2 r2 at h
  rw [reads r2] at h
  bx v1 r3 at h
  have at472 := into Crv.vaultBefore 472 rfl (by omega)
  have i6 := i5.trans (Into.of_wrote (c := c) (stored64 r3 (by omega)) (Or.inl (by omega)))
  have next := bind_ok.mp h
  clear h
  obtain ⟨c3, x6, r4, h⟩ := next
  obtain ⟨e6, es⟩ := load64_ok.mp r4
  rw [es] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨c4, x7, r5, h⟩ := next
  unfold supply at r5
  obtain ⟨esup, es'⟩ := load64_ok.mp r5
  rw [es'] at h
  bx v2 r6 at h
  have at480 := into Crv.supply 480 rfl (by omega)
  have i7 := i6.trans (Into.of_wrote (c := c) (stored64 r6 (by omega)) (Or.inl (by omega)))
  have name6 : c3 = nth s arr 6 := by
    rw [e6]
    have lw := list_word_at p.input (i := 6) (by decide)
    refine read64_same (by omega) fun y l1 l2 => ?_
    exact i6.mem y (by omega) (by omega) (by omega)
  have value : c4 = supplyAt s (nth s arr 6) := by
    rw [esup, name6]
    exact keeps (nth s arr 6) Mint.supply c6 (by decide) (p.input.apart 6 0 (by decide) (by decide)) ne6 i6
  have sup2 : v2.readU64 (c + Crv.supply) = c4 := by
    rw [store64_ok.mp r6]; exact SvmState.readU64_writeU64_same _ _ _
  bx c5 s1 at h
  rw [reads s1] at h
  bx c6 s2 at h
  rw [reads s2] at h
  bx c7 s3 at h
  rw [reads s3] at h
  bx v3 s4 at h
  have at488 := into Crv.escrowAfter 488 rfl (by omega)
  have w4 := stored64 s4 (by omega)
  bx c8 s5 at h
  rw [reads s5] at h
  bx v4 s6 at h
  have at264 := into Crv.buffer 264 rfl (by omega)
  have w5 := stored64 s6 (by omega)
  bx v5 s7 at h
  have at304 := into Crv.bufferPaid 304 rfl (by omega)
  have w6 := stored64 s7 (by omega)
  have paid : v5.readU64 (c + Crv.bufferPaid) = due := by
    rw [store64_ok.mp s7]; exact SvmState.readU64_writeU64_same _ _ _
  bx c9 s8 at h
  rw [reads s8] at h
  bx v6 s9 at h
  have at640 := into Crv.capitalPaid 640 rfl (by omega)
  have w8 := stored64 s9 (by omega)
  have at8 := into Crv.phase 8 rfl (by omega)
  have w7 := stored8 h
  have i8 := ((i7.trans (Into.of_wrote (c := c) w4 (Or.inl (by omega)))).trans
    (Into.of_wrote (c := c) w5 (Or.inl (by omega)))).trans (Into.of_wrote (c := c) w6 (Or.inl (by omega)))
  have i8 := i8.trans (Into.of_wrote (c := c) w8 (Or.inl (by omega)))
  have i9 := i8.trans (Into.of_wrote (c := c) w7 (Or.inr (by omega)))
  have at480' := into Crv.supply 480 rfl (by omega)
  refine ⟨i9, ?_, ?_⟩
  · rw [w7.r64 (by omega) (by omega), w8.r64 (by omega) (by omega), w6.r64 (by omega) (by omega), w5.r64 (by omega) (by omega),
      w4.r64 (by omega) (by omega), sup2, value]
  · rw [w7.r64 (by omega) (by omega), w8.r64 (by omega) (by omega)]; exact paid

/-! ### One handover per curve -/

/-- **The Curve hands over only a curve that is open or frozen**: the checks of an accepted handover read the phase
    before anything else and refuse a record that says handover or graduated. -/
theorem checks_unstarted {arr data c program : UInt64} {u : Unit} {s t : SvmState} (h : handoverChecks arr data c program s = .ok u t) :
    s.readU8 (c + Crv.phase) ≤ phaseFrozen := by
  unfold handoverChecks at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨ph, _, l, h⟩ := next
  obtain ⟨e, rfl⟩ := load8_ok.mp l
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, l2, h⟩ := next
  obtain ⟨-, rfl⟩ := load64_ok.mp l2
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, l3, h⟩ := next
  obtain ⟨-, rfl⟩ := load64_ok.mp l3
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, r, -⟩ := next
  have q := (require_ok.mp r).1
  rw [Bool.and_eq_true] at q
  exact e ▸ of_decide_eq_true q.1

/-- **The record write of a handover leaves the curve in the handover phase**, which `checks_unstarted` refuses. -/
theorem record_marks {arr c due : UInt64} {u : Unit} {s t : SvmState} (h : handoverRecord arr c due s = .ok u t) :
    t.readU8 (c + Crv.phase) = phaseHandover := by
  unfold handoverRecord at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  repeat (have next := bind_ok.mp h; clear h; obtain ⟨_, _, _, h⟩ := next)
  rw [store8_ok.mp h]
  simp

/-- **The record write of a handover sets the paid capital to the recorded reserve**, which `finalize` hands to the Verifier and
    compares with the vault. -/
theorem record_capital {arr c due : UInt64} {u : Unit} {s t : SvmState} (h : handoverRecord arr c due s = .ok u t)
    (w : c.toNat + 648 < 2 ^ 64) : t.readU64 (c + Crv.capitalPaid) = t.readU64 (c + Crv.reserve) := by
  have at8 : (c + Crv.phase).toNat = c.toNat + 8 := off rfl (by omega)
  have at200 : (c + Crv.reserve).toNat = c.toNat + 200 := off rfl (by omega)
  have at640 : (c + Crv.capitalPaid).toNat = c.toNat + 640 := off rfl (by omega)
  unfold handoverRecord at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  repeat (have next := bind_ok.mp h; clear h; obtain ⟨_, _, last, h⟩ := next)
  rename_i before _ _
  obtain ⟨e, same⟩ := load64_ok.mp before
  have w7 := stored8 h
  have w8 := stored64 last (by omega)
  have e' := store64_ok.mp last
  rw [w7.r64 (by omega) (by omega), w7.r64 (by omega) (by omega), w8.r64 (p := c + Crv.reserve) (by omega) (by omega),
    e', SvmState.readU64_writeU64_same, e, same]

/-! ### The handover from its entry to its exit -/

/-- `handover_conserves` below, with the phase of the curve before and after the run. -/
theorem handover_whole {space : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : handover arr data program s = .ok u t)
    (p : Paying s arr) (room : 101000 ≤ s.stackSp.toNat) (spaced : Spaced space s arr 15) (lens : Lengths space s arr 15)
    (others : ∀ j ∈ written, readPubkey s (nth s arr 0 + 8) ≠ readPubkey s (nth s arr j + 8)) :
    let c := nth s arr 0 + 88
    let due := s.readU64 (c + Crv.target) * BUFFER_SEED_BPS / BPS
    held t (nth s arr 7) = s.readU64 (c + Crv.reserve) ∧
      (held t (nth s arr 4)).toNat + (s.readU64 (c + Crv.reserve)).toNat = (held s (nth s arr 4)).toNat ∧
      held t (nth s arr 8) = due ∧ (held t (nth s arr 5)).toNat + due.toNat = (held s (nth s arr 5)).toNat ∧
      supplyAt t (nth s arr 6) = supplyAt s (nth s arr 6) ∧
      s.readU8 (c + Crv.phase) ≤ phaseFrozen ∧ t.readU8 (c + Crv.phase) = phaseHandover := by
  intro c due
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := p.top
  have c0 := p.input.acc 0 (by decide)
  have big : (nth s arr 0).toNat < 2 ^ 62 := c0.2
  have small : ACC_MEM_LO.toNat ≤ (nth s arr 0).toNat := c0.1
  have cn : c.toNat = (nth s arr 0).toNat + 88 := off rfl (by omega)
  unfold handover at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  bx x1 q1 at h
  rw [reads q1] at h
  bx x2 q2 at h
  obtain ⟨e2, es⟩ := load64_ok.mp q2
  rw [es] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨c', x3, q3, h⟩ := next
  obtain ⟨ec, us1, -⟩ := curve_ok q3 (by omega)
  have h3 := setting_ok q3
  have c_is : c' = nth s arr 0 + 88 := by rw [ec, e2]
  rw [c_is] at h
  bx x4 q4 at h
  rw [reads q4] at h
  bx x5 q5 at h
  rw [reads q5] at h
  bx x6 q6 at h
  rw [reads q6] at h
  bx x7 q7 at h
  rw [reads q7] at h
  bx x8 q8 at h
  rw [reads q8] at h
  bx x9 q9 at h
  rw [reads q9] at h
  bx s2 q10 at h
  have us2 := checks_uses q10 (by have := us1.room; omega)
  have h10 := setting_ok q10
  have next := bind_ok.mp h
  clear h
  obtain ⟨x11, s3, q11, h⟩ := next
  have owed : x11 = s2.readU64 (nth s arr 0 + 88 + Crv.target) * BUFFER_SEED_BPS / BPS ∧ s3 = s2 := by
    have q := q11
    unfold bufferDue at q
    have next := bind_ok.mp q
    clear q
    obtain ⟨v, s4, l, q⟩ := next
    obtain ⟨ev, es⟩ := load64_ok.mp l
    have r := pure_ok.mp q
    exact ⟨r.1.trans (by rw [ev]), r.2.trans es⟩
  obtain ⟨owed, same_state⟩ := owed
  rw [same_state] at h
  bx y q12 at h
  have h12 := setting_ok q12
  have both := us1.trans us2
  have to_y : settingOf y = settingOf s := h12.trans (h10.trans h3)
  have st2 : Into (nth s arr 0 + 88) 544 s s2 := Into.of_uses both
  have r2 := both.room
  have l2 := both.low
  have p2 : Paying s2 arr := by
    have names (i : UInt64) (li : i.toNat < 15) : nth s2 arr i = nth s arr i :=
      read64_same (by have := list_word_at p.input li; omega) fun z a1 _ => both.mem z (by have := list_word_at p.input li; omega)
    exact
      { input :=
          { low := by have := list_word_at p.input (i := 0) (by decide); have := p.input.low; omega
            high := p.input.high
            acc := fun i li => by
              show Account (nth s2 arr i)
              rw [names i li]; exact p.input.acc i li
            apart := fun i j li lj => by
              show Aside (nth s2 arr i) (nth s2 arr j)
              rw [names i li, names j lj]; exact p.input.apart i j li lj }
        distinct := fun i j li lj q => p.distinct i j li lj (by
          change nth s2 arr i = nth s2 arr j at q
          rwa [names i li, names j lj] at q)
        room := by omega
        top := by omega }
  have names2 (i : UInt64) (li : i.toNat < 15) : nth s2 arr i = nth s arr i :=
    read64_same (by have := list_word_at p.input li; omega) fun z a1 _ => both.mem z (by have := list_word_at p.input li; omega)
  obtain ⟨into, supply_word, paid_word⟩ := record_writes q12 p2 (by rw [names2 0 (by decide)])
  have all := st2.trans into
  have r3 := all.room
  have l3 := all.low
  have names_y (i : UInt64) (li : i.toNat < 15) : nth y arr i = nth s arr i := by
    have at_ := list_word_at p.input li
    have cl : (nth s arr 0 + 88).toNat = (nth s arr 0).toNat + 88 := cn
    exact read64_same (by omega) fun z a1 a2 => all.mem z (by omega) (by omega) (by omega)
  have py : Paying y arr :=
    { input :=
        { low := by have := p.input.low; omega
          high := p.input.high
          acc := fun i li => by
            show Account (nth y arr i)
            rw [names_y i li]; exact p.input.acc i li
          apart := fun i j li lj => by
            show Aside (nth y arr i) (nth y arr j)
            rw [names_y i li, names_y j lj]; exact p.input.apart i j li lj }
      distinct := fun i j li lj q => p.distinct i j li lj (by
        change nth y arr i = nth y arr j at q
        rwa [names_y i li, names_y j lj] at q)
      room := by omega
      top := by omega }
  have tail : payOut arr (nth s arr 0 + 88) x11 y = .ok u t := by
    unfold payOut
    simp only [Curve.acc, keyAt, bind_assoc, pure_bind]
    exact h
  have cl : (nth s arr 0 + 88).toNat = (nth s arr 0).toNat + 88 := cn
  have rule_y : Housed space (Slots y arr 15) y := ((housed_slots p.input spaced lens).moved to_y (by
    rintro _ ⟨i, li, rfl⟩
    have ai := p.input.acc i li
    have a1 := ai.1; have a2 := ai.2
    have e80 : (s.readU64 (arr + 8 * i) + 80).toNat = (s.readU64 (arr + 8 * i)).toNat + 80 := plus (by simp; omega)
    have far : s.readU64 (arr + 8 * i) = nth s arr 0 ∨ (s.readU64 (arr + 8 * i)).toNat + 10328 ≤ (nth s arr 0).toNat ∨
        (nth s arr 0).toNat + 10328 ≤ (s.readU64 (arr + 8 * i)).toNat := p.input.apart i 0 li (by decide)
    refine read64_same (by omega) fun a l h => ?_
    rcases far with q | q | q
    · have := congrArg UInt64.toNat q
      exact all.mem a (by omega) (by omega) (by omega)
    · exact all.mem a (by omega) (by omega) (by omega)
    · exact all.mem a (by omega) (by omega) (by omega))).sub <| by
      rintro _ ⟨i, li, rfl⟩
      exact ⟨i, li, names_y i li⟩
  obtain ⟨got7, left4, got8, left5, supply_end, kept⟩ := paid_out tail py (by rw [names_y 0 (by decide)]) (spaced.of names_y) rule_y
  -- the accounts other than the curve's are as at the entry, and so is the curve's header
  have same_other (i : UInt64) (li : i.toNat < 15) (no : i ≠ 0) : Same (nth s arr i) s y := by
    intro a ha
    have ai := p.input.acc i li
    have aib : (nth s arr i).toNat < 2 ^ 62 := ai.2
    have ais : ACC_MEM_LO.toNat ≤ (nth s arr i).toNat := ai.1
    have ne : nth s arr i ≠ nth s arr 0 := fun q => no (p.distinct i 0 li (by decide) q)
    have far : (nth s arr i).toNat + 10328 ≤ (nth s arr 0).toNat ∨ (nth s arr 0).toNat + 10328 ≤ (nth s arr i).toNat := by
      rcases p.input.apart i 0 li (by decide) with q | q | q
      · exact absurd q ne
      · exact Or.inl q
      · exact Or.inr q
    have h1 := ha.1; have h2 := ha.2.1
    exact all.mem a (by omega) (by omega) (by omega)
  have header (o : UInt64) (l : o.toNat + 32 ≤ 72) : readPubkey y (nth s arr 0 + o) = readPubkey s (nth s arr 0 + o) := by
    have e := off (p := nth s arr 0) (o := o) (n := o.toNat) rfl (by omega)
    exact key_same (by omega) fun a a1 a2 => all.mem a (by omega) (by omega) (by omega)
  have due_is : x11 = due := by
    rw [owed]
    have r1000 : Crv.target.toNat = 176 := rfl
    have e := off (p := nth s arr 0 + 88) (o := Crv.target) (n := 176) rfl (by omega)
    have : s2.readU64 (nth s arr 0 + 88 + Crv.target) = s.readU64 (nth s arr 0 + 88 + Crv.target) :=
      read64_same (by omega) fun a a1 _ => both.mem a (by omega)
    show _ = s.readU64 (nth s arr 0 + 88 + Crv.target) * BUFFER_SEED_BPS / BPS
    rw [this]
  have reserve_is : y.readU64 (nth s arr 0 + 88 + Crv.reserve) = s.readU64 (nth s arr 0 + 88 + Crv.reserve) := by
    have r : Crv.reserve.toNat = 200 := rfl
    have e := off (p := nth s arr 0 + 88) (o := Crv.reserve) (n := 200) rfl (by omega)
    exact read64_same (by omega) fun a a1 a2 => all.mem a (by omega) (by omega) (by omega)
  have held_entry (i : UInt64) (li : i.toNat < 15) (no : i ≠ 0) : held y (nth s arr i) = held s (nth s arr i) :=
    held_same (same_other i li no) (p.input.acc i li)
  rw [names_y 7 (by decide)] at got7
  rw [names_y 4 (by decide)] at left4
  rw [names_y 8 (by decide)] at got8
  rw [names_y 5 (by decide)] at left5
  rw [names_y 6 (by decide)] at supply_end
  rw [reserve_is] at got7 left4
  rw [held_entry 4 (by decide) (by decide)] at left4
  rw [held_entry 5 (by decide) (by decide)] at left5
  rw [due_is] at got8 left5
  have record := kept fun j mj => by
    have lj := written_small j mj
    rw [names_y 0 (by decide), names_y j lj, header 8 (by decide)]
    by_cases z : j = 0
    · subst z; exact absurd mj (by decide)
    · rw [(same_other j lj z).key (p.input.acc j lj) (by decide)]
      exact others j mj
  rw [names_y 0 (by decide)] at record
  have entry : s.readU8 (nth s arr 0 + 88 + Crv.phase) ≤ phaseFrozen := by
    have r : (nth s arr 0 + 88 + Crv.phase).toNat = (nth s arr 0 + 88).toNat + 8 := off rfl (by omega)
    rw [← us1.r8 (p := nth s arr 0 + 88 + Crv.phase) (by omega)]
    exact checks_unstarted q10
  have mark : t.readU8 (nth s arr 0 + 88 + Crv.phase) = phaseHandover := by
    have r : (nth s arr 0 + 88 + Crv.phase).toNat = (nth s arr 0 + 88).toNat + 8 := off rfl (by omega)
    exact (record (nth s arr 0 + 88 + Crv.phase) (by unfold Inside; omega)).trans (record_marks q12)
  refine ⟨got7, left4, got8, left5, supply_end.trans ?_, entry, mark⟩
  have word : t.readU64 (nth s arr 0 + 88 + Crv.supply) = y.readU64 (nth s arr 0 + 88 + Crv.supply) :=
    record.word c0 (by decide)
  rw [word, supply_word, names2 6 (by decide)]
  refine read64_same ?_ fun a a1 a2 => both.mem a ?_
  · have a6 : (nth s arr 6).toNat < 2 ^ 62 := (p.input.acc 6 (by decide)).2
    have e1 := off (p := nth s arr 6) (o := 88) (n := 88) rfl (by omega)
    have e2 := off (p := nth s arr 6 + 88) (o := Mint.supply) (n := 36) rfl (by omega)
    omega
  · have a6b : (nth s arr 6).toNat < 2 ^ 62 := (p.input.acc 6 (by decide)).2
    have a6s : ACC_MEM_LO.toNat ≤ (nth s arr 6).toNat := (p.input.acc 6 (by decide)).1
    have e1 := off (p := nth s arr 6) (o := 88) (n := 88) rfl (by omega)
    have e2 := off (p := nth s arr 6 + 88) (o := Mint.supply) (n := 36) rfl (by omega)
    omega

/-- **An accepted `handover` pays out exactly the two amounts, and leaves the share supply as it was.** From the entry state
    `s`: with the fifteen accounts on the stack, each named once (`Paying`) and beside the others (`Spaced`), if `s` records
    their lengths (`Lengths`) and the curve's key is none of the keys of the accounts that the calls may write (`written`):
    the reserve receiver ends with exactly the curve's reserve and the escrow with that much less; the buffer receiver ends
    with exactly the buffer, `target * 80 / 10000` in 64-bit arithmetic, and the fee escrow with that much less; and the share
    mint's supply at the exit is what it was at the entry. -/
theorem handover_conserves {space : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : handover arr data program s = .ok u t)
    (p : Paying s arr) (room : 101000 ≤ s.stackSp.toNat) (spaced : Spaced space s arr 15) (lens : Lengths space s arr 15)
    (others : ∀ j ∈ written, readPubkey s (nth s arr 0 + 8) ≠ readPubkey s (nth s arr j + 8)) :
    let c := nth s arr 0 + 88
    let due := s.readU64 (c + Crv.target) * BUFFER_SEED_BPS / BPS
    held t (nth s arr 7) = s.readU64 (c + Crv.reserve) ∧
      (held t (nth s arr 4)).toNat + (s.readU64 (c + Crv.reserve)).toNat = (held s (nth s arr 4)).toNat ∧
      held t (nth s arr 8) = due ∧ (held t (nth s arr 5)).toNat + due.toNat = (held s (nth s arr 5)).toNat ∧
      supplyAt t (nth s arr 6) = supplyAt s (nth s arr 6) :=
  let w := handover_whole h p room spaced lens others
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1⟩

/-! ### The receivers -/

instance (p : UInt64) : Reads (tokenKey p) := by unfold tokenKey; infer_instance

/-- A receiver that passes has the length of a token account. -/
theorem receiver_ok {r quote pool err : UInt64} {u : Unit} {s t : SvmState} (h : emptyReceiver r quote pool err s = .ok u t) :
    s.readU64 (r + 80) = tokenSize := by
  unfold emptyReceiver plainAccount tokenAccount isTokenAccount AccountView.dataLen at h
  simp only [bind_assoc, pure_bind] at h
  bx x1 e1 at h
  rw [reads e1] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨len, x2, e2, h⟩ := next
  bx x3 e3 at h
  have q := (require_ok.mp e3).1
  rw [Bool.and_eq_true] at q
  rw [← eq_of_beq q.2]
  exact (raw64_ok.mp e2).1.symm

/-- An accepted `handover` found both receivers with the length of a token account. -/
theorem receivers_sized {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : handover arr data program s = .ok u t)
    (p : Paying s arr) (room : 101000 ≤ s.stackSp.toNat) :
    s.readU64 (nth s arr 7 + 80) = tokenSize ∧ s.readU64 (nth s arr 8 + 80) = tokenSize := by
  have top := p.top
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  -- both are read in a state in which only new stack has been written
  have back {k : Nat} {v : SvmState} (us : Uses k s v) (i : UInt64) (li : i.toNat < 15) {q o e : UInt64} {w : SvmState}
      (r : emptyReceiver (v.readU64 (arr + 8 * i)) q o e v = .ok () w) : s.readU64 (nth s arr i + 80) = tokenSize := by
    have at_ := list_word_at p.input li
    have ai := p.input.acc i li
    have a1 : ACC_MEM_LO.toNat ≤ (nth s arr i).toNat := ai.1
    have a2 : (nth s arr i).toNat < 2 ^ 62 := ai.2
    have e80 : (nth s arr i + 80).toNat = (nth s arr i).toNat + 80 := off rfl (by omega)
    have same : v.readU64 (arr + 8 * i) = nth s arr i := read64_same (by omega) fun z b1 _ => us.mem z (by omega)
    rw [← receiver_ok r, same]
    exact (read64_same (by omega) fun z b1 _ => us.mem z (by omega)).symm
  unfold handover at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  bx x1 q1 at h
  rw [reads q1] at h
  bx x2 q2 at h
  rw [reads q2] at h
  bx x3 q3 at h
  obtain ⟨-, us1, -⟩ := curve_ok q3 (by omega)
  have r1 := us1.room
  bx x4 q4 at h
  rw [reads q4] at h
  bx x5 q5 at h
  rw [reads q5] at h
  bx x6 q6 at h
  rw [reads q6] at h
  bx x7 q7 at h
  rw [reads q7] at h
  bx x8 q8 at h
  rw [reads q8] at h
  bx x9 q9 at h
  rw [reads q9] at h
  bx s2 g at h
  clear h
  unfold handoverChecks at g
  simp only [Curve.acc] at g
  bx a1 q1 at g
  rw [reads q1] at g
  bx a2 q2 at g
  rw [reads q2] at g
  bx a3 q3 at g
  rw [reads q3] at g
  bx a4 q4 at g
  rw [reads q4] at g
  bx a5 q5 at g
  have u1 := release_uses q5 (by omega)
  have r2 := u1.room
  bx a6 q6 at g
  rw [reads q6] at g
  bx a7 q7 at g
  rw [reads q7] at g
  bx a7' q7' at g
  rw [reads q7'] at g
  bx a8 q8 at g
  have us := (us1.trans u1).trans (pool_uses q8 (by omega))
  bx b1 p1 at g
  rw [reads p1] at g
  have next := bind_ok.mp g
  clear g
  obtain ⟨r7, b2, p2, g⟩ := next
  obtain ⟨e7, same⟩ := load64_ok.mp p2
  rw [same] at g
  bx b3 p3 at g
  rw [reads p3] at g
  have next := bind_ok.mp g
  clear g
  obtain ⟨r8, b4, p4, g⟩ := next
  obtain ⟨e8, same⟩ := load64_ok.mp p4
  rw [same] at g
  bx b5 p5 at g
  rw [e7] at p3
  rw [e8] at p5
  exact ⟨back us 7 (by decide) p3, back us 8 (by decide) p5⟩

/-- Fifteen accounts `0x10000` apart, listed at `0x300000000`, the curve's with another key than those that the calls
    write. -/
def paying : List (UInt64 × UInt64) :=
  (List.range 15).map (fun k => (0x300000000 + 8 * UInt64.ofNat k, 0x400000000 + 0x10000 * UInt64.ofNat k)) ++
    GraduationMoney.empty 15 ++
    [(0x400000008, 1), (0x400040008, 2), (0x400050008, 2), (0x400060008, 2), (0x400070008, 2), (0x400080008, 2)]

/-- **The premises of `handover_conserves` hold together** in one memory with a called program that changes nothing, so
    they do not contradict each other. That the program accepts a run is what the harness shows. -/
theorem handover_premises_met (base : SvmState) : ∃ (space : UInt64 → Nat) (s : SvmState) (arr : UInt64), Paying s arr ∧
    101000 ≤ s.stackSp.toNat ∧ Spaced space s arr 15 ∧
    Lengths space s arr 15 ∧
    ∀ j ∈ written, readPubkey s (nth s arr 0 + 8) ≠ readPubkey s (nth s arr j + 8) := by
  have listed : ∀ k : Fin 15, (still base paying).readU64 (0x300000000 + 8 * UInt64.ofNat k.val) =
      0x400000000 + 0x10000 * UInt64.ofNat k.val :=
    fun k => GraduationProofs.word (by revert k; decide) (by revert k; decide) (by decide)
  have at_ (i : UInt64) (l : i.toNat < 15) : nth (still base paying) 0x300000000 i = 0x400000000 + 0x10000 * i := by
    have := listed ⟨i.toNat, l⟩
    simpa using this
  have bare : ∀ k : Fin 15, (still base paying).readU64 (0x400000000 + 0x10000 * UInt64.ofNat k.val + 80) = 0 :=
    fun k => GraduationProofs.word (by revert k; decide) (by revert k; decide) (by decide)
  have sp := (still_keeps base paying).1
  refine ⟨fun _ => 10240, still base paying, 0x300000000, ?_, by rw [sp]; decide,
    fun i j li lj => ?_, fun i li => ?_, fun j mj => ?_⟩
  · refine ⟨⟨by rw [sp]; decide, by decide, fun i l => ?_, fun i j li lj => ?_⟩, fun i j li lj q => ?_,
      by rw [sp]; decide, by rw [sp]; decide⟩
    · show Account (nth (still base paying) 0x300000000 i)
      rw [at_ i l]
      exact row_account (by omega)
    · show Aside (nth (still base paying) 0x300000000 i) (nth (still base paying) 0x300000000 j)
      rw [at_ i li, at_ j lj]
      exact (row_beside (room := fun _ => 10240) (by omega) (by omega) (by decide)).1
    · change nth (still base paying) 0x300000000 i = nth (still base paying) 0x300000000 j at q
      rw [at_ i li, at_ j lj] at q
      rcases row_apart (i := i) (j := j) (by omega) (by omega) with r | r
      · exact r.2
      · have := congrArg UInt64.toNat q
        have := r.2
        omega
  · show Beside _ (nth (still base paying) 0x300000000 i) (nth (still base paying) 0x300000000 j)
    rw [at_ i li, at_ j lj]
    exact row_beside (by omega) (by omega) (by decide)
  · show Sized _ (still base paying) (nth (still base paying) 0x300000000 i)
    rw [at_ i li]
    exact still_sized (Nat.le_refl _) (by simpa using bare ⟨i.toNat, li⟩)
  · have one : (still base paying).readU64 (0x400000000 + 0x10000 * 0 + 8) = 1 := GraduationProofs.word (by decide)
    have two : (still base paying).readU64 (0x400000000 + 0x10000 * j + 8) = 2 := by
      simp only [written, List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl | rfl | rfl | rfl <;> exact GraduationProofs.word (by decide)
    rw [at_ 0 (by decide), at_ j (written_small j mj)]
    intro q
    have first := congrArg Pubkey.w0 q
    simp only [readPubkey] at first
    rw [one, two] at first
    exact absurd first (by decide)

end PerpUpG0004.HandoverMoney
