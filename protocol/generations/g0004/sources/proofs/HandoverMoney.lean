/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `Curve.handover` moves: exactly the reserve out of the curve's escrow and exactly the buffer out of
  its fee escrow, each into its receiver, whatever the Token program does with the calls, under `CallFrame.Unlisted`.
-/
import PerpUpG0004.CurveHandlers
import PerpUpG0004.CallFrame

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.HandoverMoney

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
  PerpUpG0004.CurveHandlers PerpUpG0004.CallFrame

/-- The transfer out of an escrow is framed by its four accounts. -/
theorem transfer_frame {token source dest curve args : UInt64} {u : Unit} {s t : SvmState} (room : 528 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account curve)
    (h : transferByCurve token source dest curve args s = .ok u t) :
    Frame (fun y => y ∈ [source, s.readU64 args, dest, curve]) 528 s t := by
  unfold transferByCurve at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := handler_ok al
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
  refine send_frame (b := buf) (i := 104) (cnt := 4) (n := 328) us e top f4 r hh rfl (by simp) h fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact ⟨by simp, a1⟩
  · exact ⟨by simp, a2⟩
  · exact ⟨by simp, a3⟩
  · exact ⟨by simp, a4⟩

theorem give_frame {token mint curve authority : UInt64} {u : Unit} {s t : SvmState} (room : 424 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account mint) (a2 : Account curve)
    (h : giveMintByCurve token mint curve authority s = .ok u t) : Frame (fun y => y ∈ [mint, curve]) 424 s t := by
  unfold giveMintByCurve at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨buf, s0, al, h⟩ := next
  have hh := handler_ok al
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
  refine send_frame (b := buf) (i := 72) (cnt := 2) (n := 184) us e top f2 r hh rfl (by simp) h fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ⟨by simp, a1⟩
  · exact ⟨by simp, a2⟩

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
  have frame := transfer_frame room top arg a1 a2 a3 (inp.acc 0 (by decide)) pay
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
  refine ⟨frame, eq_of_beq q1, le, ?_⟩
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

/-- From the state in which the quote mint's address and the amount are on the stack. -/
theorem payments {arr args err1 err2 due : UInt64} {u v : Unit} {w m1 m2 n : SvmState} (p : Input w arr 15)
    (distinct : ∀ i j : UInt64, i.toNat < 15 → j.toNat < 15 → nth w arr i = nth w arr j → i = j)
    (room : 90000 ≤ w.stackSp.toNat) (top : w.stackSp.toNat < ACC_MEM_LO.toNat)
    (arg : w.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat) (below : args.toNat + 16 ≤ arr.toNat) (quote : w.readU64 args = nth w arr 9)
    (rule : ∀ x : UInt64, Account x → Unlisted w x)
    (first : handOut arr args (nth w arr 4) (nth w arr 7) err1 w = .ok u m1) (store : storeU64 args 8 due m1 = .ok () m2)
    (second : handOut arr args (nth w arr 5) (nth w arr 8) err2 m2 = .ok v n) :
    held n (nth w arr 7) = w.readU64 (args + 8) ∧
      (held n (nth w arr 4)).toNat + (w.readU64 (args + 8)).toNat = (held w (nth w arr 4)).toNat ∧
      held n (nth w arr 8) = due ∧ (held n (nth w arr 5)).toNat + due.toNat = (held w (nth w arr 5)).toNat ∧
      Same (nth w arr 6) w n ∧ n.stackSp.toNat ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ n.stackSp.toNat + 1056 ∧
      n.cpiHandler = w.cpiHandler ∧ (∀ i : UInt64, i.toNat < 15 → nth n arr i = nth w arr i) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have acc (i : UInt64) (li : i.toNat < 15) : Account (nth w arr i) := p.acc i li
  have apart (l : List UInt64) (i : UInt64) (li : i.toNat < 15) (no : i ∉ l) (small : ∀ j ∈ l, j.toNat < 15) :
      ∀ y, y ∈ l.map (nth w arr) → y ≠ nth w arr i ∧ Aside y (nth w arr i) := by
    intro y my
    obtain ⟨j, mj, rfl⟩ := List.mem_map.mp my
    exact ⟨fun q => no (distinct j i (small j mj) li q ▸ mj), p.apart j i (small j mj) li⟩
  have h9 : Account (w.readU64 args) := by rw [quote]; exact acc 9 (by decide)
  obtain ⟨f1, got1, le1, left1⟩ := hand_out (by omega) top arg p (acc 4 (by decide)) h9 (acc 7 (by decide)) first
  rw [quote] at f1
  have names1 (i : UInt64) (li : i.toNat < 15) : nth m1 arr i = nth w arr i :=
    f1.word (list_word_at p li).1 (list_word_at p li).2
  have wrote : Wrote (args.toNat + 8) 8 m1 m2 := by
    obtain rfl := store64_ok.mp store
    have e8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
    rw [← e8]; exact wrote64 m1 (by omega)
  have handled2 : m2.cpiHandler = m1.cpiHandler := handler_ok store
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
  obtain ⟨f2, got2, le2, left2⟩ := hand_out (s := m2) (by rw [wrote.sp]; omega) (by rw [wrote.sp]; omega)
    (by rw [wrote.sp]; exact ⟨Nat.le_trans low1 arg.1, arg.2⟩) inp2 (acc 5 (by decide)) h9' (acc 8 (by decide)) second
  have zero2 : m2.readU64 (arr + 8 * 0) = nth w arr 0 := names2 0 (by decide)
  rw [quote2, zero2] at f2
  rw [due2] at got2 le2 left2
  have rule1 (x : UInt64) (ax : Account x) : Unlisted m2 x := (rule x ax).of (handled2.trans f1.handler)
  have kept1 (i : UInt64) (li : i.toNat < 15) (no : i ∉ [4, 9, 7, 0]) : Same (nth w arr i) w m1 :=
    f1.keeps _ (acc i li) (apart [4, 9, 7, 0] i li no (small4 (by decide) (by decide) (by decide) (by decide))) (rule _ (acc i li))
  have kept2 (i : UInt64) (li : i.toNat < 15) (no : i ∉ [5, 9, 8, 0]) : Same (nth w arr i) m2 n :=
    f2.keeps _ (acc i li) (apart [5, 9, 8, 0] i li no (small4 (by decide) (by decide) (by decide) (by decide))) (rule1 _ (acc i li))
  have fee : held m2 (nth w arr 5) = held w (nth w arr 5) :=
    held_same ((kept1 5 (by decide) (by decide)).trans (keeps2 _ (acc 5 (by decide)))) (acc 5 (by decide))
  have receiver : held n (nth w arr 7) = held m1 (nth w arr 7) :=
    held_same ((keeps2 _ (acc 7 (by decide))).trans (kept2 7 (by decide) (by decide))) (acc 7 (by decide))
  have escrow : held n (nth w arr 4) = held m1 (nth w arr 4) :=
    held_same ((keeps2 _ (acc 4 (by decide))).trans (kept2 4 (by decide) (by decide))) (acc 4 (by decide))
  rw [fee] at le2 left2
  have low2 := f2.low
  have room2 := f2.room
  refine ⟨receiver.trans got1, by rw [escrow]; omega, got2, by omega,
    ((kept1 6 (by decide) (by decide)).trans (keeps2 _ (acc 6 (by decide)))).trans (kept2 6 (by decide) (by decide)),
    by rw [wrote.sp] at low2; omega, by rw [wrote.sp] at room2; omega, f2.handler.trans (handled2.trans f1.handler),
    fun i li => ?_⟩
  exact (f2.word (by rw [wrote.sp]; exact Nat.le_trans low1 (list_word_at p li).1) (list_word_at p li).2).trans (names2 i li)

/-- **What an accepted `handover` moves.** Let `y` be the state in which the curve record is written and the payments
    begin. If the program's accounts are each named once, called programs change no account they are not given
    (`Unlisted`), then at the end:

    the reserve receiver holds exactly the curve's reserve and its escrow that much less; the buffer receiver holds
    exactly the buffer that was due and the fee escrow that much less; and the share mint's supply is the number the
    curve's record holds. -/
theorem handover_money {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : handover arr data program s = .ok u t) :
    ∃ (c due : UInt64) (x y : SvmState), bufferDue c x = .ok due x ∧ handoverRecord arr c due x = .ok () y ∧
      (Paying y arr → c = nth y arr 0 + 88 → (∀ z : UInt64, Account z → Unlisted y z) →
        held t (nth y arr 7) = y.readU64 (c + Crv.reserve) ∧
        (held t (nth y arr 4)).toNat + (y.readU64 (c + Crv.reserve)).toNat = (held y (nth y arr 4)).toNat ∧
        held t (nth y arr 8) = due ∧ (held t (nth y arr 5)).toNat + due.toNat = (held y (nth y arr 5)).toNat ∧
        supplyAt t (nth y arr 6) = t.readU64 (c + Crv.supply)) := by
  unfold handover at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨c, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, _, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, x, _, h⟩ := next
  have next := bind_ok.mp h
  clear h
  obtain ⟨due, x', owed, h⟩ := next
  have read : x' = x := by
    have q := owed
    unfold bufferDue at q
    have next := bind_ok.mp q
    clear q
    obtain ⟨_, _, l, q⟩ := next
    obtain ⟨-, rfl⟩ := load64_ok.mp l
    exact (pure_ok.mp q).2
  rw [read] at owed h
  have next := bind_ok.mp h
  clear h
  obtain ⟨_, y, record, h⟩ := next
  refine ⟨c, due, x, y, owed, record, fun p curve rule => ?_⟩
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := p.top
  have room := p.room
  have next := bind_ok.mp h
  clear h
  obtain ⟨args, a0, al, h⟩ := next
  have handled0 := handler_ok al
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
  have handled : w.cpiHandler = y.cpiHandler := (handler_ok store8).trans ((handler_ok store0).trans handled0)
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
  have rule_w (z : UInt64) (az : Account z) : Unlisted w z := (rule z az).of handled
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
  obtain ⟨r7, r4, r8, r5, mint, low_n, room_n, handled_n, names_n⟩ := payments inp distinct (by omega) (by omega)
    ⟨wsp_args, by omega⟩ (by omega) quoted rule_w first' store second
  have next := bind_ok.mp h
  clear h
  obtain ⟨v6, c0, l6, h⟩ := next
  obtain ⟨e6, q⟩ := load64_ok.mp l6
  subst c0
  have next := bind_ok.mp h
  clear h
  obtain ⟨v10, c1, l10, h⟩ := next
  obtain ⟨-, q⟩ := load64_ok.mp l10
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
  rw [e6', e0'] at give
  rw [e6'] at h
  have f3 := give_frame (by omega) (by omega) (inp.acc 6 (by decide)) (inp.acc 0 (by decide)) give
  have kept (i : UInt64) (li : i.toNat < 15) (no : i ∉ [6, 0]) : Same (nth w arr i) n g := by
    refine f3.keeps _ (inp.acc i li) (fun y my => ?_) ((rule_w _ (inp.acc i li)).of handled_n)
    have : y ∈ [6, 0].map (nth w arr) := my
    obtain ⟨j, mj, rfl⟩ := List.mem_map.mp this
    have lj : j.toNat < 15 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl <;> decide
    exact ⟨fun q => no (distinct j i lj li q ▸ mj), inp.apart j i lj li⟩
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
  rw [← names 4 (by decide), ← names 5 (by decide), ← names 6 (by decide), ← names 7 (by decide), ← names 8 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [final 7 (by decide) (by decide), r7]; exact amount
  · rw [final 4 (by decide) (by decide), ← amount, r4]
    exact congrArg UInt64.toNat (held_same (same _ (p.input.acc 4 (by decide))) (p.input.acc 4 (by decide))
      |> fun q => by rw [names 4 (by decide)]; exact q)
  · rw [final 8 (by decide) (by decide)]; exact r8
  · rw [final 5 (by decide) (by decide), r5]
    exact congrArg UInt64.toNat (by rw [names 5 (by decide)]; exact held_same (same _ (p.input.acc 5 (by decide))) (p.input.acc 5 (by decide)))
  · unfold supplyAt
    exact e4.symm.trans ((eq_of_beq q6).trans e7)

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

end PerpUpG0004.HandoverMoney
