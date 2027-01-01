/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `Curve.handover` moves, from its entry to its exit: exactly the reserve out of the curve's escrow and
  exactly buffer, pot and part of the pool out of its fee escrow, into the two receivers, with the share mint's supply as it was, whatever the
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

/-- The positions of the accounts that the calls of a handover may write: both escrows, the share mint and both
    receivers. -/
def written : List UInt64 := [4, 5, 6, 7, 8]

theorem written_small : ∀ j ∈ written, j.toNat < 15 := by
  intro j m
  simp only [written, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A `moveExactly` that succeeds moved exactly the amount:** the receiver has that much more, and the escrow that much
    less, than when the payment began. -/
theorem moved_exactly {token source dest curve args : UInt64} {u : Unit} {s t : SvmState} (room : 528 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (arg : s.stackSp.toNat ≤ args.toNat ∧ args.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (a1 : Account source) (a2 : Account (s.readU64 args)) (a3 : Account dest) (a4 : Account curve)
    (h : moveExactly token source dest curve args s = .ok u t) :
    Frame (fun y => y ∈ [source, s.readU64 args, dest, curve]) 528 s t ∧
      Spared (fun y => y ∈ [source, s.readU64 args, dest, curve]) (fun y => y ∈ [source, dest]) s t ∧
      (held t dest).toNat = (held s dest).toNat + (s.readU64 (args + 8)).toNat ∧
      (held t source).toNat + (s.readU64 (args + 8)).toNat = (held s source).toNat := by
  unfold moveExactly at h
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
  obtain ⟨_, s3, e3, h⟩ := next
  obtain ⟨enough, rfl⟩ := require_ok.mp e3
  have next := bind_ok.mp h
  clear h
  obtain ⟨had, s4, e4, h⟩ := next
  obtain ⟨rfl, rfl⟩ := balance_ok e4
  have next := bind_ok.mp h
  clear h
  obtain ⟨after, s5, e5, h⟩ := next
  have sum : after.toNat = (held s5 dest).toNat + (s5.readU64 (args + 8)).toNat ∧ s4 = s5 := by
    have q := e5
    steps [Curve.add] at q
    obtain ⟨g, rfl, rfl⟩ := q
    exact ⟨CurveRecord.sum_ok g, rfl⟩
  obtain ⟨sum, rfl⟩ := sum
  have enough := UInt64.le_iff_toNat_le.mp (of_decide_eq_true enough)
  have tail {m : SvmState} (h : (balance source >>= fun x => SolanaM.require (x == held s4 source - s4.readU64 (args + 8)) errLedger >>= fun _ =>
      balance dest >>= fun x => SolanaM.require (x == after) errLedger) m = .ok u t) : t = m ∧
      (held t dest).toNat = (held s4 dest).toNat + (s4.readU64 (args + 8)).toNat ∧
      (held t source).toNat + (s4.readU64 (args + 8)).toNat = (held s4 source).toNat := by
    obtain ⟨_, _, e5, h⟩ := bind_ok.mp h
    obtain ⟨rfl, q⟩ := balance_ok e5
    obtain rfl := q.symm
    obtain ⟨_, _, e6, h⟩ := bind_ok.mp h
    obtain ⟨q1, q⟩ := require_ok.mp e6
    obtain rfl := q.symm
    obtain ⟨_, _, e7, h⟩ := bind_ok.mp h
    obtain ⟨rfl, q⟩ := balance_ok e7
    obtain rfl := q.symm
    obtain ⟨q2, q⟩ := require_ok.mp h
    obtain rfl := q.symm
    refine ⟨rfl, by rw [eq_of_beq q2]; exact sum, ?_⟩
    rw [eq_of_beq q1, CurveRecord.sub_ok enough]
    omega
  dsimp only at h
  split at h
  · have next := bind_ok.mp h
    clear h
    obtain ⟨_, m, pay, h⟩ := next
    have both := transfer_frame room top arg a1 a2 a3 a4 pay
    obtain ⟨rfl, got, left⟩ := tail h
    exact ⟨both.1, both.2, got, left⟩
  · obtain ⟨rfl, got, left⟩ := tail h
    exact ⟨(Frame.refl _ _).more (Nat.zero_le _), fun _ _ _ _ _ _ => Same.refl _ _, got, left⟩

/-- Where the payments of a handover stand, seen from the state `y` in which they begin: the accounts have their places, the
    list of the accounts and the address of the quote mint are on the stack, and the curve account is as it was. -/
structure Stage (space : UInt64 → Nat) (arr args : UInt64) (k : Nat) (y w : SvmState) : Prop where
  names : ∀ i : UInt64, i.toNat < 15 → nth w arr i = nth y arr i
  low : w.stackSp.toNat ≤ args.toNat
  room : y.stackSp.toNat ≤ w.stackSp.toNat + k
  quote : w.readU64 args = nth y arr 9
  rule : Housed space (Slots y arr 15) w
  keys : ∀ i : UInt64, i.toNat < 15 → readPubkey w (nth y arr i + 8) = readPubkey y (nth y arr i + 8)
  curve : Same (nth y arr 0) y w

section
variable {space : UInt64 → Nat} {arr args : UInt64} {k : Nat} {y w t : SvmState}

theorem Stage.input (g : Stage space arr args k y w) (p : Paying y arr) (below : args.toNat + 16 ≤ arr.toNat) : Input w arr 15 where
  low := by have := g.low; omega
  high := p.input.high
  acc i li := by
    show Account (nth w arr i)
    rw [g.names i li]; exact p.input.acc i li
  apart i j li lj := by
    show Aside (nth w arr i) (nth w arr j)
    rw [g.names i li, g.names j lj]; exact p.input.apart i j li lj

/-- The next amount goes into the block. -/
theorem Stage.stored (g : Stage space arr args k y w) (p : Paying y arr) (below : args.toNat + 16 ≤ arr.toNat) {v : UInt64} {u : Unit}
    (h : storeU64 args 8 v w = .ok u t) :
    Stage space arr args k y t ∧ t.readU64 (args + 8) = v ∧ ∀ x, Account x → Same x w t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have high := p.input.high
  have e8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
  have set := setting_ok h
  obtain rfl := store64_ok.mp h
  have wr := wrote64 w (p := args + 8) (v := v) (by omega)
  have same (x : UInt64) (ax : Account x) : Same x w (w.writeU64 (args + 8) v) := fun a ha =>
    wr.mem a (by have := ax.1; have := ha.1; omega)
  refine ⟨⟨fun i li => ?_, by rw [wr.sp]; exact g.low, by rw [wr.sp]; exact g.room, ?_, g.rule.low set fun a l => wr.mem a (by omega),
    fun i li => ?_, g.curve.trans (same _ (p.input.acc 0 (by decide)))⟩, SvmState.readU64_writeU64_same .., same⟩
  · have at_ := list_word_at p.input li
    have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
    exact (wr.r64 (by omega) (by omega)).trans (g.names i li)
  · exact (wr.r64 (by omega) (by omega)).trans g.quote
  · exact ((same _ (p.input.acc i li)).key (p.input.acc i li) (by decide)).trans (g.keys i li)

/-- One payment, from the account at position `i` to that at position `j`. Every other account keeps its bytes. -/
theorem Stage.paid (g : Stage space arr args k y w) (p : Paying y arr) (spaced : Spaced space y arr 15)
    (below : args.toNat + 16 ≤ arr.toNat)
    (others : ∀ j ∈ written, readPubkey y (nth y arr 0 + 8) ≠ readPubkey y (nth y arr j + 8)) {i j : UInt64}
    (wi : i ∈ written) (wj : j ∈ written)
    (f : Frame (fun z => z ∈ [nth y arr i, w.readU64 args, nth y arr j, nth y arr 0]) 528 w t)
    (q : Spared (fun z => z ∈ [nth y arr i, w.readU64 args, nth y arr j, nth y arr 0]) (fun z => z ∈ [nth y arr i, nth y arr j]) w t) :
    Stage space arr args (k + 528) y t ∧ ∀ x : UInt64, x.toNat < 15 → x ∉ [i, 9, j, 0] → Same (nth y arr x) w t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have li := written_small i wi
  have lj := written_small j wj
  have low := g.low; have room := g.room
  have fl := f.low; have fr := f.room
  have high := p.input.high
  rw [g.quote] at f q
  have small := small4 li (show (9 : UInt64).toNat < 15 by decide) lj (show (0 : UInt64).toNat < 15 by decide)
  have among : ∀ z, z ∈ [nth y arr i, nth y arr 9, nth y arr j, nth y arr 0] → Slots y arr 15 z := by
    intro z m
    have : z ∈ [i, 9, j, 0].map (nth y arr) := m
    obtain ⟨n, mn, rfl⟩ := List.mem_map.mp this
    exact ⟨n, small n mn, rfl⟩
  have beside (x : UInt64) (lx : x.toNat < 15) : ∀ z, z ∈ [nth y arr i, nth y arr 9, nth y arr j, nth y arr 0] → Beside space z (nth y arr x) := by
    intro z m
    obtain ⟨n, ln, rfl⟩ := among z m
    exact spaced n x ln lx
  have key (x : UInt64) (lx : x.toNat < 15) : readPubkey t (nth y arr x + 8) = readPubkey w (nth y arr x + 8) :=
    f.key (p.input.acc x lx) (beside x lx) (g.rule.sub among)
  have curve : Same (nth y arr 0) w t := q space _ (p.input.acc 0 (by decide)) (beside 0 (by decide)) (g.rule.sub among) fun z m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [g.keys 0 (by decide), g.keys i li]; exact others i wi
    · rw [g.keys 0 (by decide), g.keys j lj]; exact others j wj
  refine ⟨⟨fun x lx => ?_, by omega, by omega, ?_, f.housed among g.rule, fun x lx => (key x lx).trans (g.keys x lx), g.curve.trans curve⟩,
    fun x lx no => f.keeps _ (p.input.acc x lx) (fun z m => ⟨fun e => ?_, beside x lx z m⟩) (g.rule.sub among)⟩
  · have at_ := list_word_at p.input lx
    have e1 : (8 * x).toNat = 8 * x.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * x).toNat = arr.toNat + 8 * x.toNat := by rw [plus (by omega), e1]
    exact (f.word (by omega) at_.2).trans (g.names x lx)
  · exact (f.word low (by omega)).trans g.quote
  · have : z ∈ [i, 9, j, 0].map (nth y arr) := m
    obtain ⟨n, mn, en⟩ := List.mem_map.mp this
    exact no (p.distinct n x (small n mn) lx (en.trans e) ▸ mn)

end

/-- What `handover` does after the curve record is written: the reserve, what the pot and the part of the pool add to it, and
    the rest of the counted fees. -/
def payOut (arr c : Ptr) (extra : UInt64) : SolanaM Unit := do
  let args ← stackAlloc 16
  storeU64 args 0 (← Curve.acc arr 9)
  storeU64 args 8 (← loadU64 c Crv.reserve)
  handOut arr args (← Curve.acc arr 4) (← Curve.acc arr 7) errReserveMoved
  storeU64 args 8 extra
  moveExactly (← Curve.acc arr 10) (← Curve.acc arr 5) (← Curve.acc arr 7) (← Curve.acc arr 0) args
  storeU64 args 8 (← loadU64 c Crv.bufferPaid)
  handOut arr args (← Curve.acc arr 5) (← Curve.acc arr 8) errBufferMoved
  let mint ← Curve.acc arr 6
  giveMintByCurve (← Curve.acc arr 10) mint (← Curve.acc arr 0) (← keyAt arr 3)
  requireMintAuthority mint (← Curve.acc arr 3) errHandoverAuthority
  SolanaM.require ((← supply mint) == (← loadU64 c Crv.supply)) errHandoverSupply

/-- One step of a program, and one that reads a word. -/
macro "bx " x:ident e:ident " at " h:ident : tactic =>
  `(tactic| (have next := bind_ok.mp $h; clear $h; obtain ⟨_, $x, $e, $h⟩ := next))
macro "lx " v:ident e:ident " at " h:ident : tactic =>
  `(tactic| (have next := bind_ok.mp $h; clear $h; obtain ⟨$v, _, q, $h⟩ := next; have $e := (load64_ok.mp q).1; rw [(load64_ok.mp q).2] at $h:ident; clear q))

/-- The payments of a handover, from the state `y` in which they begin. -/
theorem paid_out {space : UInt64 → Nat} {arr c extra : UInt64} {u : Unit} {y t : SvmState} (run : payOut arr c extra y = .ok u t) (p : Paying y arr)
    (curve : c = nth y arr 0 + 88) (spaced : Spaced space y arr 15) (rule : Housed space (Slots y arr 15) y)
    (others : ∀ j ∈ written, readPubkey y (nth y arr 0 + 8) ≠ readPubkey y (nth y arr j + 8)) :
    (held t (nth y arr 7)).toNat = (y.readU64 (c + Crv.reserve)).toNat + extra.toNat ∧
      (held t (nth y arr 4)).toNat + (y.readU64 (c + Crv.reserve)).toNat = (held y (nth y arr 4)).toNat ∧
      held t (nth y arr 8) = y.readU64 (c + Crv.bufferPaid) ∧
      (held t (nth y arr 5)).toNat + (y.readU64 (c + Crv.bufferPaid)).toNat + extra.toNat = (held y (nth y arr 5)).toNat ∧
      supplyAt t (nth y arr 6) = t.readU64 (c + Crv.supply) ∧ Same (nth y arr 0) y t := by
  have h := run
  unfold payOut at h
  simp only [Curve.acc, keyAt, bind_assoc, pure_bind] at h
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := p.top
  have room := p.room
  have acc (i : UInt64) (li : i.toNat < 15) : Account (nth y arr i) := p.input.acc i li
  have a0 := acc 0 (by decide)
  have next := bind_ok.mp h
  clear h
  obtain ⟨args, x0, al, h⟩ := next
  have handled0 := setting_ok al
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (show (16 : UInt64).toNat ≤ y.stackSp.toNat by
    show 16 ≤ y.stackSp.toNat
    omega)
  have n16 : (16 : UInt64).toNat = 16 := rfl
  rw [n16] at e us
  have low := p.input.low
  have high := p.input.high
  have below : args.toNat + 16 ≤ arr.toNat := by omega
  lx quote eq at h
  bx x1 store0 at h
  have set1 := setting_ok store0
  have est0 := store64_ok.mp store0
  rw [UInt64.add_zero] at est0
  have wr : Wrote args.toNat 8 x0 x1 := by rw [est0]; exact wrote64 x0 (by omega)
  have mem1 (b : UInt64) (l : y.stackSp.toNat ≤ b.toNat) : x1.mem b = y.mem b := (wr.mem b (by omega)).trans (us.mem b l)
  have same1 (x : UInt64) (ax : Account x) : Same x y x1 := fun b hb => mem1 b (by have := ax.1; have := hb.1; omega)
  have g1 : Stage space arr args 16 y x1 := by
    refine ⟨fun i li => ?_, by rw [wr.sp, sp]; omega, by rw [wr.sp, sp]; omega, ?_, ?_, fun i li => (same1 _ (acc i li)).key (acc i li) (by decide), same1 _ a0⟩
    · have at_ := list_word_at p.input li
      exact read64_same (by omega) fun b l _ => mem1 b (by omega)
    · have at_ := list_word_at p.input (i := 9) (by decide)
      rw [est0, SvmState.readU64_writeU64_same, eq]
      exact us.r64 at_.1 (by omega)
    · exact rule.low (set1.trans handled0) fun b l => mem1 b (by omega)
  lx reserve er at h
  bx x2 store1 at h
  obtain ⟨g2, amt1, same2⟩ := g1.stored p below store1
  lx a4 e4 at h
  lx a7 e7 at h
  bx x3 pay1 at h
  rw [show a4 = nth y arr 4 from e4.trans (g2.names 4 (by decide)), show a7 = nth y arr 7 from e7.trans (g2.names 7 (by decide))] at pay1
  have rs : reserve = y.readU64 (c + Crv.reserve) := by rw [er, curve]; exact (same1 _ a0).word a0 (by decide)
  have quoted {k : Nat} {w : SvmState} (g : Stage space arr args k y w) : Account (w.readU64 args) := by rw [g.quote]; exact acc 9 (by decide)
  have l2 := g2.low; have r2 := g2.room
  obtain ⟨f1, q1, got1, le1, left1⟩ := hand_out (by omega) (by omega) ⟨l2, by omega⟩ (g2.input p below) (acc 4 (by decide)) (quoted g2) (acc 7 (by decide)) pay1
  rw [show x2.readU64 (arr + 8 * 0) = nth y arr 0 from g2.names 0 (by decide)] at f1 q1
  obtain ⟨g3, kept3⟩ := g2.paid p spaced below others (i := 4) (j := 7) (by decide) (by decide) f1 q1
  bx x4 store2 at h
  obtain ⟨g4, amt2, same4⟩ := g3.stored p below store2
  lx b10 _e10 at h
  lx b5 e5 at h
  lx b7 e7' at h
  lx b0 e0 at h
  bx x5 pay2 at h
  rw [show b5 = nth y arr 5 from e5.trans (g4.names 5 (by decide)), show b7 = nth y arr 7 from e7'.trans (g4.names 7 (by decide)),
    show b0 = nth y arr 0 from e0.trans (g4.names 0 (by decide))] at pay2
  have l4 := g4.low; have r4 := g4.room
  obtain ⟨f2, q2, got2, left2⟩ := moved_exactly (by omega) (by omega) ⟨l4, by omega⟩ (acc 5 (by decide)) (quoted g4) (acc 7 (by decide)) a0 pay2
  obtain ⟨g5, kept5⟩ := g4.paid p spaced below others (i := 5) (j := 7) (by decide) (by decide) f2 q2
  lx due ed at h
  bx x6 store3 at h
  obtain ⟨g6, amt3, same6⟩ := g5.stored p below store3
  have ds : due = y.readU64 (c + Crv.bufferPaid) := by rw [ed, curve]; exact g5.curve.word a0 (by decide)
  lx c5 e5' at h
  lx c8 e8 at h
  bx n pay3 at h
  rw [show c5 = nth y arr 5 from e5'.trans (g6.names 5 (by decide)), show c8 = nth y arr 8 from e8.trans (g6.names 8 (by decide))] at pay3
  have l6 := g6.low; have r6 := g6.room
  obtain ⟨f3, q3, got3, le3, left3⟩ := hand_out (by omega) (by omega) ⟨l6, by omega⟩ (g6.input p below) (acc 5 (by decide)) (quoted g6) (acc 8 (by decide)) pay3
  rw [show x6.readU64 (arr + 8 * 0) = nth y arr 0 from g6.names 0 (by decide)] at f3 q3
  obtain ⟨g7, kept7⟩ := g6.paid p spaced below others (i := 5) (j := 8) (by decide) (by decide) f3 q3
  lx d6 e6 at h
  lx d10 _e10' at h
  lx d0 e0' at h
  lx d3 _e3 at h
  bx g give at h
  rw [show d6 = nth y arr 6 from e6.trans (g7.names 6 (by decide)), show d0 = nth y arr 0 from e0'.trans (g7.names 0 (by decide))] at give
  rw [show d6 = nth y arr 6 from e6.trans (g7.names 6 (by decide))] at h
  have l7 := g7.low; have r7 := g7.room
  have both := give_frame (by omega) (by omega) (acc 6 (by decide)) a0 give
  have inner : ∀ z, z ∈ [nth y arr 6, nth y arr 0] → Slots y arr 15 z := fun z m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ⟨6, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  have kept (i : UInt64) (li : i.toNat < 15) (no : i ∉ [6, 0]) : Same (nth y arr i) n g := by
    refine both.1.keeps _ (acc i li) (fun z m => ?_) (g7.rule.sub inner)
    have : z ∈ [6, 0].map (nth y arr) := m
    obtain ⟨j, mj, rfl⟩ := List.mem_map.mp this
    have lj : j.toNat < 15 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl <;> decide
    exact ⟨fun q => no (p.distinct j i lj li q ▸ mj), spaced j i lj li⟩
  have last : Same (nth y arr 0) n g := by
    refine both.2 space _ a0 (fun z m => ?_) (g7.rule.sub inner) fun z m => ?_
    · obtain ⟨j, lj, rfl⟩ := inner z m
      exact spaced j 0 lj (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      subst m
      rw [g7.keys 0 (by decide), g7.keys 6 (by decide)]
      exact others 6 (by decide)
  lx d3' _e3' at h
  bx d1 authority at h
  have auth : d1 = g := by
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
  lx s6 e6' at h
  lx sc ec at h
  obtain ⟨q6, last_⟩ := require_ok.mp h
  subst last_
  have still (i : UInt64) (li : i.toNat < 15) {a b : SvmState} (m : Same (nth y arr i) a b) : held b (nth y arr i) = held a (nth y arr i) :=
    held_same m (acc i li)
  have st (i : UInt64) (li : i.toNat < 15) {a b : SvmState} (m : ∀ x, Account x → Same x a b) := still i li (m _ (acc i li))
  -- the four balances, from the entry to the exit
  have h7 : held t (nth y arr 7) = held x5 (nth y arr 7) := by
    rw [still 7 (by decide) (kept 7 (by decide) (by decide)), still 7 (by decide) (kept7 7 (by decide) (by decide)), st 7 (by decide) same6]
  have h4 : held t (nth y arr 4) = held x3 (nth y arr 4) := by
    rw [still 4 (by decide) (kept 4 (by decide) (by decide)), still 4 (by decide) (kept7 4 (by decide) (by decide)), st 4 (by decide) same6,
      still 4 (by decide) (kept5 4 (by decide) (by decide)), st 4 (by decide) same4]
  have h8 : held t (nth y arr 8) = held n (nth y arr 8) := still 8 (by decide) (kept 8 (by decide) (by decide))
  have h5 : held t (nth y arr 5) = held n (nth y arr 5) := still 5 (by decide) (kept 5 (by decide) (by decide))
  have m5 : held x4 (nth y arr 5) = held y (nth y arr 5) := by
    rw [st 5 (by decide) same4, still 5 (by decide) (kept3 5 (by decide) (by decide)), st 5 (by decide) same2, still 5 (by decide) (same1 _ (acc 5 (by decide)))]
  have m5' : held x6 (nth y arr 5) = held x5 (nth y arr 5) := st 5 (by decide) same6
  have m4 : held x2 (nth y arr 4) = held y (nth y arr 4) := by
    rw [st 4 (by decide) same2, still 4 (by decide) (same1 _ (acc 4 (by decide)))]
  have m7 : held x4 (nth y arr 7) = held x3 (nth y arr 7) := st 7 (by decide) same4
  rw [amt1, rs] at got1 le1 left1
  rw [amt2] at got2 left2
  rw [amt3, ds] at got3 le3 left3
  rw [m4] at le1 left1
  rw [m5] at left2
  rw [m5'] at le3 left3
  rw [m7, got1] at got2
  refine ⟨by rw [h7]; exact got2, by rw [h4]; omega, h8.trans got3, by rw [h5]; omega, ?_, g7.curve.trans last⟩
  unfold supplyAt
  exact e6'.symm.trans ((eq_of_beq q6).trans ec)

/-! ### From the entry to the payments: nothing is called -/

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

instance (a : UInt64) : Reads (requireVault a) := by only_reads [requireVault, tokenKey]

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
  bx m1 n1 at h
  rw [reads n1] at h
  bx m2 n2 at h
  rw [reads n2] at h
  bx m3 n3 at h
  rw [reads n3] at h
  bx m4 n4 at h
  rw [reads n4] at h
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
  rw [reads r6] at h
  bx c7 r7 at h
  rw [reads r7] at h
  bx c8 r8 at h
  rw [reads r8] at h
  bx c9 r9 at h
  rw [reads r9] at h
  bx c10 r10 at h
  have u4 := evidence_uses r10 (by have := u1.room; have := u2.room; have := u3.room; omega)
  rw [reads h]
  exact ((u1.trans u2).trans u3).trans u4

/-! ### The record a handover writes -/

/-- From `s` to `t` the stack in use keeps its bytes, and so does everything but the phase of the record at `c` and its
    bytes from `lo` to `hi`. -/
structure Into (c : UInt64) (lo hi k : Nat) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → ¬ (c.toNat + 8 ≤ a.toNat ∧ a.toNat < c.toNat + 9) →
    ¬ (c.toNat + lo ≤ a.toNat ∧ a.toNat < c.toNat + hi) → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k

theorem Into.trans {c : UInt64} {lo hi j k : Nat} {s t u : SvmState} (a : Into c lo hi j s t) (b : Into c lo hi k t u) : Into c lo hi (j + k) s u :=
  ⟨fun x h y z => (b.mem x (Nat.le_trans a.low h) y z).trans (a.mem x h y z), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega⟩

theorem Into.wide {c : UInt64} {lo hi lo' hi' k : Nat} {s t : SvmState} (a : Into c lo hi k s t) (h : lo' ≤ lo ∧ hi ≤ hi') : Into c lo' hi' k s t :=
  ⟨fun x l y z => a.mem x l y (by omega), a.low, a.room⟩

theorem Into.of_uses {c : UInt64} {lo hi k : Nat} {s t : SvmState} (u : Uses k s t) : Into c lo hi k s t :=
  ⟨fun a h _ _ => u.mem a h, u.low, u.room⟩

theorem Into.of_wrote {c : UInt64} {a n lo hi : Nat} {s t : SvmState} (w : Wrote a n s t)
    (h : c.toNat + lo ≤ a ∧ a + n ≤ c.toNat + hi ∨ c.toNat + 8 ≤ a ∧ a + n ≤ c.toNat + 9) : Into c lo hi 0 s t :=
  ⟨fun x _ y z => w.mem x (by omega), by rw [w.sp]; exact Nat.le_refl _, by rw [w.sp]; exact Nat.le_refl _⟩

theorem evidence_into {acc c : UInt64} {u : Unit} {s t : SvmState} (q8 : evidenceCommitment acc (c + Crv.evidence) s = .ok u t)
    (room : 56 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) (w : c.toNat + 648 < 2 ^ 64) :
    Into c 312 576 56 s t := by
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
  have out := Into.of_wrote (c := c) (lo := 312) (hi := 576) (sha_wrote sha (by omega)) (Or.inl (by omega))
  rw [reads q8]
  exact (Into.of_uses us).trans out

theorem data_into {acc c : UInt64} {u : Unit} {s t : SvmState} (p2 : dataCommitment acc (c + Crv.preState) s = .ok u t)
    (room : 16 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ ACC_MEM_LO.toNat) (w : c.toNat + 648 < 2 ^ 64) :
    Into c 312 576 16 s t := by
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
  have out := Into.of_wrote (c := c) (lo := 312) (hi := 576) (sha_wrote sha (by omega)) (Or.inl (by omega))
  rw [reads p2]
  exact (Into.of_uses us).trans out

/-- What the counters say after a handover: the capital paid is the reserve and `extra`, the buffer paid is the rest of
    buffer, pot and part of the pool, none of the three is left, and the protocol's part and the ownerless money stay for the
    next sweep. -/
structure Paid (s t : SvmState) (x extra : UInt64) : Prop where
  capital : CurveRecord.at_ t x Crv.capitalPaid = CurveRecord.at_ s x Crv.reserve + extra.toNat
  whole : CurveRecord.at_ t x Crv.capitalPaid + CurveRecord.at_ t x Crv.bufferPaid = CurveRecord.at_ s x Crv.reserve + CurveRecord.kept s x
  none : CurveRecord.kept t x = 0
  protocol : CurveRecord.at_ t x Crv.protocol = CurveRecord.at_ s x Crv.protocol
  ownerless : CurveRecord.at_ t x Crv.ownerlessHeld = CurveRecord.at_ s x Crv.ownerlessHeld

/-- `recordPaid` writes the five words of the money and nothing else. -/
theorem paid_into {x extra : UInt64} {u : Unit} {s t : SvmState} (a : Account x) (h : recordPaid (x + 88) extra s = .ok u t) :
    Into (x + 88) 264 648 0 s t ∧ t.readU64 (x + 88 + Crv.supply) = s.readU64 (x + 88 + Crv.supply) := by
  have big := a.2
  have cn : (x + 88).toNat = x.toNat + 88 := off rfl (by omega)
  have each (s : SvmState) {o v : UInt64} (l : 264 ≤ o.toNat ∧ o.toNat + 8 ≤ 648) : Into (x + 88) 264 648 0 s (s.writeU64 (x + 88 + o) v) := by
    have e := CurveRecord.field_at a (o := o) (by omega)
    exact Into.of_wrote (wrote64 s (p := x + 88 + o) (v := v) (by omega)) (.inl (by omega))
  steps [recordPaid, feesKept, Curve.add] at h
  obtain ⟨-, -, -, rfl⟩ := h
  refine ⟨((((each _ (by decide)).trans (each _ (by decide))).trans (each _ (by decide))).trans (each _ (by decide))).trans (each _ (by decide)), ?_⟩
  simp (discharger := decide) only [CurveRecord.other_word a]

/-- What the record write leaves: every byte but its own, the reserve and target, the supply of the mint, and the counters
    as `Paid` says. -/
theorem record_writes {arr c extra : UInt64} {u : Unit} {s t : SvmState} (h : handoverRecord arr c extra s = .ok u t)
    (p : Paying s arr) (curve : c = nth s arr 0 + 88) (le : extra.toNat ≤ CurveRecord.kept s (nth s arr 0)) :
    Into c 264 648 72 s t ∧ t.readU64 (c + Crv.supply) = supplyAt s (nth s arr 6) ∧ Paid s t (nth s arr 0) extra := by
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
  have copy {o src : UInt64} {n : Nat} {x y : SvmState} {v : Unit} (e : o.toNat = n) (l : 312 ≤ n ∧ n + 32 ≤ 576)
      (d : pubkeyCopy (c + o) src x = .ok v y) : Into c 312 576 0 x y := by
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
  have i4 : Into c 312 576 56 s ev := i3.trans (evidence_into q8 (by have := i3.room; omega) (by have := i3.low; omega) w)
  bx b1 p1 at h
  rw [reads p1] at h
  bx pre p2 at h
  have i5 : Into c 312 576 72 s pre := i4.trans (data_into p2 (by have := i4.room; omega) (by have := i4.low; omega) w)
  have keeps (x o : UInt64) (ax : Account x) (l : o.toNat ≤ 4096) (ne : Aside x (nth s arr 0)) (nz : x ≠ nth s arr 0)
      {k : Nat} {z : SvmState} (i : Into c 312 576 k s z) : z.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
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
  have i8 := i7.trans (Into.of_wrote (c := c) (lo := 312) (hi := 576) w4 (Or.inl (by omega)))
  have sup3 : v3.readU64 (c + Crv.supply) = c4 := by rw [w4.r64 (by omega) (by omega), sup2]
  bx v4 s5 at h
  have at8 := into Crv.phase 8 rfl (by omega)
  have w7 := stored8 h
  have c0' : Account (nth s arr 0) := c0
  rw [curve] at s5
  obtain ⟨i9, sup4⟩ := paid_into c0' s5
  -- the counters are as they were until `recordPaid`
  have word (o : UInt64) (l : o.toNat + 8 ≤ 312 ∧ 9 ≤ o.toNat ∨ 576 ≤ o.toNat ∧ o.toNat + 8 ≤ 648) :
      v3.readU64 (nth s arr 0 + 88 + o) = s.readU64 (nth s arr 0 + 88 + o) := by
    have e := CurveRecord.field_at c0' (o := o) (by omega)
    exact read64_same (by omega) fun y l1 l2 => i8.mem y (by omega) (by omega) (by omega)
  have kept3 : CurveRecord.kept v3 (nth s arr 0) = CurveRecord.kept s (nth s arr 0) := by
    unfold CurveRecord.kept CurveRecord.at_
    rw [word _ (by decide), word _ (by decide), word _ (by decide)]
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := CurveRecord.paid_recorded c0' (by rw [kept3]; exact le) s5
  have after (o : UInt64) (l : 9 ≤ o.toNat ∧ o.toNat ≤ 640) : t.readU64 (nth s arr 0 + 88 + o) = v4.readU64 (nth s arr 0 + 88 + o) := by
    have e := CurveRecord.field_at c0' (o := o) l.2
    exact w7.r64 (by omega) (by omega)
  have to3 (o : UInt64) (l : o.toNat + 8 ≤ 312 ∧ 9 ≤ o.toNat ∨ 576 ≤ o.toNat ∧ o.toNat + 8 ≤ 648) :
      CurveRecord.at_ v3 (nth s arr 0) o = CurveRecord.at_ s (nth s arr 0) o := congrArg UInt64.toNat (word o l)
  have tot (o : UInt64) (l : 9 ≤ o.toNat ∧ o.toNat ≤ 640) : CurveRecord.at_ t (nth s arr 0) o = CurveRecord.at_ v4 (nth s arr 0) o :=
    congrArg UInt64.toNat (after o l)
  rw [← curve] at i9
  refine ⟨((i8.wide (by omega)).trans i9).trans (Into.of_wrote w7 (Or.inr (by omega))), ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [curve, after Crv.supply (by decide), sup4, ← curve, sup3, value]
  · rw [tot _ (by decide), p1, to3 _ (by decide)]
  · rw [tot _ (by decide), tot _ (by decide), p2, to3 _ (by decide), kept3]
  · unfold CurveRecord.kept at p3 ⊢
    rw [tot _ (by decide), tot _ (by decide), tot _ (by decide)]; exact p3
  · rw [tot _ (by decide), p4, to3 _ (by decide)]
  · rw [tot _ (by decide), p5, to3 _ (by decide)]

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

/-- What an accepted handover asks of the supply, and what `extraCapital` computes. -/
theorem checks_supply {arr data c program : UInt64} {u : Unit} {s t : SvmState} (h : handoverChecks arr data c program s = .ok u t) :
    (s.readU64 (c + Crv.target)).toNat ≤ (supplyAt s (nth s arr 6)).toNat := by
  unfold handoverChecks at h
  simp only [Curve.acc, supply] at h
  bx a1 q1 at h
  rw [reads q1] at h
  bx a2 q2 at h
  rw [reads q2] at h
  bx a3 q3 at h
  rw [reads q3] at h
  bx a4 q4 at h
  rw [reads q4] at h
  lx m e at h
  lx have_ e1 at h
  lx target e2 at h
  bx a5 q5 at h
  have q := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (require_ok.mp q5).1)
  rw [e1, e2, e] at q
  exact q

/-- The most that the fees add to the capital: all of them behind a bonding curve, the fee rate of the target after a fair
    launch. -/
def capitalOf (s : SvmState) (c : UInt64) : UInt64 :=
  if s.readU8 (c + Crv.kind) = kindFair then
    UInt64.ofNat ((s.readU64 (c + Crv.target)).toNat * (s.readU64 (c + Crv.feeBps)).toNat / BPS.toNat)
  else s.readU64 (c + Crv.pot) + s.readU64 (c + Crv.poolPart)

/-- What pot and part of the pool add to the capital: all of it that the kind allows, up to the shares above the target. -/
def extraOf (s : SvmState) (arr : UInt64) : UInt64 :=
  min (min (s.readU64 (nth s arr 0 + 88 + Crv.pot) + s.readU64 (nth s arr 0 + 88 + Crv.poolPart)) (capitalOf s (nth s arr 0 + 88)))
    (supplyAt s (nth s arr 6) - s.readU64 (nth s arr 0 + 88 + Crv.target))

/-- The same bound as a number. -/
def capitalNat (s : SvmState) (curve : UInt64) : Nat :=
  if s.readU8 (curve + 88 + Crv.kind) = kindFair then
    (s.readU64 (curve + 88 + Crv.target)).toNat * (s.readU64 (curve + 88 + Crv.feeBps)).toNat / 10000
  else CurveRecord.at_ s curve Crv.pot + CurveRecord.at_ s curve Crv.poolPart

open LeanSVM.Math LeanSVM.Verify.DslArith in
/-- `capitalLimit` computes `capitalOf`, or stops where the number does not fit in 64 bits. -/
theorem capital_ok {c v : UInt64} {s t : SvmState} (h : capitalLimit c (s.readU64 (c + Crv.pot) + s.readU64 (c + Crv.poolPart)) s = .ok v t) :
    t = s ∧ v = capitalOf s c ∧ (s.readU8 (c + Crv.kind) = kindFair →
      v.toNat = (s.readU64 (c + Crv.target)).toNat * (s.readU64 (c + Crv.feeBps)).toNat / 10000) := by
  unfold capitalLimit at h
  unfold capitalOf
  obtain ⟨k, _, h0, k0⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := load8_ok.mp h0
  obtain rfl := q.symm
  split at k0
  · rename_i f
    obtain ⟨_, _, h1, k1⟩ := bind_ok.mp k0
    obtain ⟨rfl, rfl⟩ := load64_ok.mp h1
    obtain ⟨_, _, h2, k2⟩ := bind_ok.mp k1
    obtain ⟨rfl, rfl⟩ := load64_ok.mp h2
    obtain ⟨fit, hq, rfl⟩ := (mulDiv64_ok_iff ..).mp k2
    refine ⟨rfl, ?_, fun _ => ?_⟩
    · rw [ite_eq_left (eq_of_beq f), ← hq, UInt64.ofNat_toNat]
    · have b : BPS.toNat = 10000 := rfl
      rw [b] at hq
      exact hq
  · rename_i f
    have other : s.readU8 (c + Crv.kind) ≠ kindFair := fun e => f (by rw [e]; exact beq_self_eq_true _)
    obtain ⟨rfl, rfl⟩ := pure_ok.mp k0
    exact ⟨rfl, by rw [ite_eq_right other], fun e => absurd e other⟩

theorem min_nat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  unfold min instMinUInt64 minOfLe instMinNat minOfLe
  simp only [UInt64.le_iff_toNat_le]
  split <;> rfl

theorem extra_ok {arr v : UInt64} {s t : SvmState} (h : extraCapital arr (nth s arr 0 + 88) s = .ok v t) :
    t = s ∧ v = extraOf s arr ∧ v.toNat = min (min (CurveRecord.at_ s (nth s arr 0) Crv.pot + CurveRecord.at_ s (nth s arr 0) Crv.poolPart)
      (capitalNat s (nth s arr 0))) (supplyAt s (nth s arr 6) - s.readU64 (nth s arr 0 + 88 + Crv.target)).toNat := by
  unfold extraCapital at h
  simp only [Curve.acc, supply] at h
  lx pot e1 at h
  lx part e2 at h
  have next := bind_ok.mp h
  clear h
  obtain ⟨sum, x, q, h⟩ := next
  have both : sum = pot + part ∧ sum.toNat = pot.toNat + part.toNat ∧ x = s := by
    steps [Curve.add] at q
    obtain ⟨g, rfl, rfl⟩ := q
    exact ⟨rfl, CurveRecord.sum_ok g, rfl⟩
  obtain ⟨sw, sn, same⟩ := both
  rw [same] at q h
  obtain ⟨lim, y, q, h⟩ := bind_ok.mp h
  rw [sw, e1, e2] at q
  obtain ⟨kept, lw, lf⟩ := capital_ok q
  rw [kept] at h
  lx m e3 at h
  lx have_ e4 at h
  lx target e5 at h
  obtain ⟨rfl, final⟩ := pure_ok.mp h
  rw [final]
  have v : have_ = supplyAt s (nth s arr 6) := by rw [e4, e3]; rfl
  have lim_nat : lim.toNat = capitalNat s (nth s arr 0) ∨
      (lim.toNat = (s.readU64 (nth s arr 0 + 88 + Crv.pot) + s.readU64 (nth s arr 0 + 88 + Crv.poolPart)).toNat ∧
        capitalNat s (nth s arr 0) = CurveRecord.at_ s (nth s arr 0) Crv.pot + CurveRecord.at_ s (nth s arr 0) Crv.poolPart) := by
    unfold capitalNat
    by_cases f : s.readU8 (nth s arr 0 + 88 + Crv.kind) = kindFair
    · exact .inl (by rw [ite_eq_left f]; exact lf f)
    · refine .inr ⟨by rw [lw]; unfold capitalOf; rw [ite_eq_right f], by rw [ite_eq_right f]⟩
  have pots : (pot + part).toNat = CurveRecord.at_ s (nth s arr 0) Crv.pot + CurveRecord.at_ s (nth s arr 0) Crv.poolPart := by
    rw [← sw, sn, e1, e2]; rfl
  refine ⟨rfl, by rw [sw, e1, e2, v, e5, lw]; rfl, ?_⟩
  rw [min_nat, min_nat, v, e5, sw, pots]
  rcases lim_nat with e | ⟨e, c⟩
  · rw [e]
  · rw [e, c, ← e1, ← e2, pots]

/-! ### The handover from its entry to its exit -/

/-- `handover_conserves` below, with the phase of the curve before and after the run. -/
theorem handover_whole {space : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : handover arr data program s = .ok u t)
    (p : Paying s arr) (room : 101000 ≤ s.stackSp.toNat) (spaced : Spaced space s arr 15) (lens : Lengths space s arr 15)
    (others : ∀ j ∈ written, readPubkey s (nth s arr 0 + 8) ≠ readPubkey s (nth s arr j + 8)) :
    let c := nth s arr 0 + 88
    let extra := extraOf s arr
    extra.toNat = min (min (CurveRecord.at_ s (nth s arr 0) Crv.pot + CurveRecord.at_ s (nth s arr 0) Crv.poolPart)
        (capitalNat s (nth s arr 0))) ((supplyAt s (nth s arr 6)).toNat - (s.readU64 (c + Crv.target)).toNat) ∧
      (s.readU64 (c + Crv.target)).toNat ≤ (supplyAt s (nth s arr 6)).toNat ∧
      (held t (nth s arr 7)).toNat = (s.readU64 (c + Crv.reserve)).toNat + extra.toNat ∧
      (held t (nth s arr 4)).toNat + (s.readU64 (c + Crv.reserve)).toNat = (held s (nth s arr 4)).toNat ∧
      (held t (nth s arr 8)).toNat + extra.toNat = CurveRecord.kept s (nth s arr 0) ∧
      (held t (nth s arr 5)).toNat + CurveRecord.kept s (nth s arr 0) = (held s (nth s arr 5)).toNat ∧
      supplyAt t (nth s arr 6) = supplyAt s (nth s arr 6) ∧ Paid s t (nth s arr 0) extra ∧
      s.readU8 (c + Crv.phase) ≤ phaseFrozen ∧ t.readU8 (c + Crv.phase) = phaseHandover := by
  intro c extra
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
  have both := us1.trans us2
  have names2 (i : UInt64) (li : i.toNat < 15) : nth s2 arr i = nth s arr i :=
    read64_same (by have := list_word_at p.input li; omega) fun z a1 _ => both.mem z (by have := list_word_at p.input li; omega)
  have h10 := setting_ok q10
  have next := bind_ok.mp h
  clear h
  obtain ⟨x11, s3, q11, h⟩ := next
  have same_state : s3 = s2 := by
    have q := q11
    rw [← names2 0 (by decide)] at q
    exact (extra_ok q).1
  rw [same_state] at h
  bx y q12 at h
  have h12 := setting_ok q12
  have to_y : settingOf y = settingOf s := h12.trans (h10.trans h3)
  have st2 : Into (nth s arr 0 + 88) 264 648 544 s s2 := Into.of_uses both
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
  -- what the checks and the counters read is as at the entry
  have entry_word (o : UInt64) (l : o.toNat ≤ 640) : s2.readU64 (nth s arr 0 + 88 + o) = s.readU64 (nth s arr 0 + 88 + o) := by
    have e := CurveRecord.field_at c0 (o := o) l
    have e : (nth s arr 0 + 88 + o).toNat = (nth s arr 0).toNat + 88 + o.toNat := e
    exact read64_same (by omega) fun a a1 _ => both.mem a (by omega)
  have entry_kind : s2.readU8 (nth s arr 0 + 88 + Crv.kind) = s.readU8 (nth s arr 0 + 88 + Crv.kind) := by
    have e := CurveRecord.field_at c0 (o := Crv.kind) (by decide)
    have e : (nth s arr 0 + 88 + Crv.kind).toNat = (nth s arr 0).toNat + 88 + Crv.kind.toNat := e
    have t14 : Crv.kind.toNat = 14 := rfl
    exact both.mem _ (by omega)
  have entry_supply : supplyAt s2 (nth s arr 6) = supplyAt s (nth s arr 6) := by
    have a6 : (nth s arr 6).toNat < 2 ^ 62 := (p.input.acc 6 (by decide)).2
    have a6s : ACC_MEM_LO.toNat ≤ (nth s arr 6).toNat := (p.input.acc 6 (by decide)).1
    have e1 := off (p := nth s arr 6) (o := 88) (n := 88) rfl (by omega)
    have e2 := off (p := nth s arr 6 + 88) (o := Mint.supply) (n := 36) rfl (by omega)
    exact read64_same (by omega) fun a a1 _ => both.mem a (by omega)
  have entry_at (o : UInt64) (l : o.toNat ≤ 640) : CurveRecord.at_ s2 (nth s arr 0) o = CurveRecord.at_ s (nth s arr 0) o :=
    congrArg UInt64.toNat (entry_word o l)
  have entry_kept : CurveRecord.kept s2 (nth s arr 0) = CurveRecord.kept s (nth s arr 0) := by
    unfold CurveRecord.kept
    rw [entry_at _ (by decide), entry_at _ (by decide), entry_at _ (by decide)]
  rw [← names2 0 (by decide)] at q11
  obtain ⟨-, extra_word, extra_nat⟩ := extra_ok q11
  have entry_cap : capitalNat s2 (nth s arr 0) = capitalNat s (nth s arr 0) := by
    unfold capitalNat
    rw [entry_kind, entry_word _ (by decide), entry_word _ (by decide), entry_at _ (by decide), entry_at _ (by decide)]
  rw [names2 0 (by decide), names2 6 (by decide), entry_at _ (by decide), entry_at _ (by decide), entry_cap, entry_supply, entry_word _ (by decide)] at extra_nat
  have extra_is : x11 = extra := by
    rw [extra_word]
    show _ = extraOf s arr
    unfold extraOf capitalOf
    rw [names2 0 (by decide), names2 6 (by decide), entry_kind, entry_word Crv.pot (by decide), entry_word Crv.poolPart (by decide),
      entry_word Crv.target (by decide), entry_word Crv.feeBps (by decide), entry_supply]
  have above : (s.readU64 (nth s arr 0 + 88 + Crv.target)).toNat ≤ (supplyAt s (nth s arr 6)).toNat := by
    have q := checks_supply q10
    have e := CurveRecord.field_at c0 (o := Crv.target) (by decide)
    have e : (nth s arr 0 + 88 + Crv.target).toNat = (nth s arr 0).toNat + 88 + Crv.target.toNat := e
    have t176 : Crv.target.toNat = 176 := rfl
    have at6 := list_word_at p.input (i := 6) (by decide)
    have a6 : (nth s arr 6).toNat < 2 ^ 62 := (p.input.acc 6 (by decide)).2
    have a6s : ACC_MEM_LO.toNat ≤ (nth s arr 6).toNat := (p.input.acc 6 (by decide)).1
    have e1 := off (p := nth s arr 6) (o := 88) (n := 88) rfl (by omega)
    have e2 := off (p := nth s arr 6 + 88) (o := Mint.supply) (n := 36) rfl (by omega)
    have n6 : nth x3 arr 6 = nth s arr 6 := us1.r64 at6.1 (by omega)
    rw [n6] at q
    unfold supplyAt at q ⊢
    rwa [us1.r64 (p := nth s arr 0 + 88 + Crv.target) (by omega) (by omega), us1.r64 (p := nth s arr 6 + 88 + Mint.supply) (by omega) (by omega)] at q
  rw [CurveRecord.sub_ok above, extra_is] at extra_nat
  have within : extra.toNat ≤ CurveRecord.kept s (nth s arr 0) := by
    rw [extra_nat]
    unfold CurveRecord.kept
    exact Nat.le_trans (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)) (by omega)
  obtain ⟨into, supply_word, paid2⟩ := record_writes q12 p2 (by rw [names2 0 (by decide)]) (by
    rw [names2 0 (by decide), entry_kept, extra_is]; exact within)
  rw [names2 0 (by decide), extra_is] at paid2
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
  rw [extra_is] at h
  have tail : payOut arr (nth s arr 0 + 88) extra y = .ok u t := by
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
  have reserve_is : y.readU64 (nth s arr 0 + 88 + Crv.reserve) = s.readU64 (nth s arr 0 + 88 + Crv.reserve) := by
    have r : Crv.reserve.toNat = 200 := rfl
    have e := off (p := nth s arr 0 + 88) (o := Crv.reserve) (n := 200) rfl (by omega)
    exact read64_same (by omega) fun a a1 a2 => all.mem a (by omega) (by omega) (by omega)
  have held_entry (i : UInt64) (li : i.toNat < 15) (no : i ≠ 0) : held y (nth s arr i) = held s (nth s arr i) :=
    held_same (same_other i li no) (p.input.acc i li)
  have others_y : ∀ j ∈ written, readPubkey y (nth y arr 0 + 8) ≠ readPubkey y (nth y arr j + 8) := fun j mj => by
    have lj := written_small j mj
    rw [names_y 0 (by decide), names_y j lj, header 8 (by decide)]
    by_cases z : j = 0
    · subst z; exact absurd mj (by decide)
    · rw [(same_other j lj z).key (p.input.acc j lj) (by decide)]
      exact others j mj
  obtain ⟨got7, left4, got8, left5, supply_end, record⟩ := paid_out tail py (by rw [names_y 0 (by decide)]) (spaced.of names_y) rule_y others_y
  rw [names_y 7 (by decide)] at got7
  rw [names_y 4 (by decide)] at left4
  rw [names_y 8 (by decide)] at got8
  rw [names_y 5 (by decide)] at left5
  rw [names_y 6 (by decide)] at supply_end
  rw [reserve_is] at got7 left4
  rw [held_entry 4 (by decide) (by decide)] at left4
  rw [held_entry 5 (by decide) (by decide)] at left5
  rw [names_y 0 (by decide)] at record
  have entry : s.readU8 (nth s arr 0 + 88 + Crv.phase) ≤ phaseFrozen := by
    have r : (nth s arr 0 + 88 + Crv.phase).toNat = (nth s arr 0 + 88).toNat + 8 := off rfl (by omega)
    rw [← us1.r8 (p := nth s arr 0 + 88 + Crv.phase) (by omega)]
    exact checks_unstarted q10
  have mark : t.readU8 (nth s arr 0 + 88 + Crv.phase) = phaseHandover := by
    have r : (nth s arr 0 + 88 + Crv.phase).toNat = (nth s arr 0 + 88).toNat + 8 := off rfl (by omega)
    exact (record (nth s arr 0 + 88 + Crv.phase) (by unfold Inside; omega)).trans (record_marks q12)
  have to_t (o : UInt64) (l : o.toNat ≤ 640) : CurveRecord.at_ t (nth s arr 0) o = CurveRecord.at_ y (nth s arr 0) o :=
    congrArg UInt64.toNat (record.word c0 (by omega))
  have paid : Paid s t (nth s arr 0) extra := by
    obtain ⟨p1, p2, p3, p4, p5⟩ := paid2
    rw [entry_at _ (by decide)] at p1 p2 p4 p5
    rw [entry_kept] at p2
    refine ⟨by rw [to_t _ (by decide)]; exact p1, by rw [to_t _ (by decide), to_t _ (by decide)]; exact p2, ?_, by rw [to_t _ (by decide)]; exact p4,
      by rw [to_t _ (by decide)]; exact p5⟩
    unfold CurveRecord.kept at p3 ⊢
    rw [to_t _ (by decide), to_t _ (by decide), to_t _ (by decide)]; exact p3
  have paid_buffer : (y.readU64 (nth s arr 0 + 88 + Crv.bufferPaid)).toNat + extra.toNat = CurveRecord.kept s (nth s arr 0) := by
    have p1 := paid2.capital; have p2 := paid2.whole
    rw [entry_at _ (by decide)] at p1 p2
    rw [entry_kept] at p2
    have b : CurveRecord.at_ y (nth s arr 0) Crv.bufferPaid = (y.readU64 (nth s arr 0 + 88 + Crv.bufferPaid)).toNat := rfl
    omega
  refine ⟨extra_nat, above, got7, left4, by rw [got8]; exact paid_buffer, by omega, supply_end.trans ?_, paid, entry, mark⟩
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

/-- **An accepted `handover` pays out exactly the reserve and the counted fees, and leaves the share supply as it was.** From
    the entry state `s`: with the fifteen accounts on the stack, each named once (`Paying`) and beside the others (`Spaced`), if
    `s` records their lengths (`Lengths`) and the curve's key is none of the keys of the accounts that the calls may write
    (`written`): the supply is at least the target; the reserve receiver ends with exactly the reserve and `extra`, which is
    pot and part of the pool, but no more than the supply above the target; the buffer receiver ends with exactly the rest of
    buffer, pot and part of the pool; the escrow has the reserve less and the fee escrow the three counters; the share mint's
    supply at the exit is what it was at the entry; and the record says the same (`Paid`). -/
theorem handover_conserves {space : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}
    (h : handover arr data program s = .ok u t)
    (p : Paying s arr) (room : 101000 ≤ s.stackSp.toNat) (spaced : Spaced space s arr 15) (lens : Lengths space s arr 15)
    (others : ∀ j ∈ written, readPubkey s (nth s arr 0 + 8) ≠ readPubkey s (nth s arr j + 8)) :
    let c := nth s arr 0 + 88
    let extra := extraOf s arr
    extra.toNat = min (min (CurveRecord.at_ s (nth s arr 0) Crv.pot + CurveRecord.at_ s (nth s arr 0) Crv.poolPart)
        (capitalNat s (nth s arr 0))) ((supplyAt s (nth s arr 6)).toNat - (s.readU64 (c + Crv.target)).toNat) ∧
      (s.readU64 (c + Crv.target)).toNat ≤ (supplyAt s (nth s arr 6)).toNat ∧
      (held t (nth s arr 7)).toNat = (s.readU64 (c + Crv.reserve)).toNat + extra.toNat ∧
      (held t (nth s arr 4)).toNat + (s.readU64 (c + Crv.reserve)).toNat = (held s (nth s arr 4)).toNat ∧
      (held t (nth s arr 8)).toNat + extra.toNat = CurveRecord.kept s (nth s arr 0) ∧
      (held t (nth s arr 5)).toNat + CurveRecord.kept s (nth s arr 0) = (held s (nth s arr 5)).toNat ∧
      supplyAt t (nth s arr 6) = supplyAt s (nth s arr 6) ∧ Paid s t (nth s arr 0) extra :=
  let w := handover_whole h p room spaced lens others
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1⟩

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
  bx m1 n1 at g
  rw [reads n1] at g
  bx m2 n2 at g
  rw [reads n2] at g
  bx m3 n3 at g
  rw [reads n3] at g
  bx m4 n4 at g
  rw [reads n4] at g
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
