/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The sweep, the handover and its end leave the terms of a curve as they are. In the last of them the call to the Verifier names no
  account as writable, so it changes no byte but new stack.
-/
import PerpUpG0004.CurveKeeps
import PerpUpG0004.FinalizeChecked

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveKeeps

open LeanSVM LeanSVM.Math LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Curve
  PerpUpG0004.CurveHandlers PerpUpG0004.CallFrame
open PerpUpG0004.CallRules (At KeyApart Unwritten Holds Fenced unwritten_slot)
open PerpUpG0004.HandoverMoney (Paying Into payOut paid_out written written_small checks_uses evidence_into data_into extra_ok nth)
open PerpUpG0004.FinalizeChecked (top_uses handover_release commitment_uses)

variable {big : UInt64 → Nat} {arr data program : UInt64} {u : Unit} {s t : SvmState}

/-! ### The sweep and the handover -/

theorem sweep_keeps (inp : Input s arr 7) (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (spaced : Spaced big s arr 7) (lens : Lengths big s arr 7) (keys : KeyApart s arr 0 CurvePhase.swept)
    (h : sweep arr program s = .ok u t) : TermsStay (s.readU64 (arr + 8 * 0)) s t := by
  have small : ∀ j ∈ CurvePhase.swept, j.toNat < 7 := by
    intro j m
    simp only [CurvePhase.swept, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨-, y, plan, g, e⟩ := CurvePhase.sweep_guarded inp room top h
  exact (((Stay.start (unwritten_slot inp spaced lens (by decide) small keys)).guard g).puts top e).terms

/-- A digest written into the record, where no term stands. -/
theorem Stay.into {K W : UInt64 → Prop} {j k : Nat} {x : UInt64} {s t w : SvmState} (h : Stay K W k x s t)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (i : Into (x + 88) 312 576 j t w) (e : settingOf w = settingOf t) : Stay K W (k + j) x s w := by
  have ax := h.free.account
  have a2 := ax.2
  have e88 : (x + 88).toNat = x.toNat + 88 := plus (n := 88) (by simp; omega)
  refine h.step top (fun a l far => i.mem a l (fun q => ?_) fun q => ?_) i.low i.room e
  all_goals
    have small : a.toNat - (x + 88).toNat < 688 := by omega
    have n : (UInt64.ofNat (a.toNat - (x + 88).toNat)).toNat = a.toNat - (x + 88).toNat := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    refine far (UInt64.ofNat (a.toNat - (x + 88).toNat)) ?_ (UInt64.toNat_inj.mp ?_)
    · unfold Own Term; omega
    · rw [spot ax (by omega)]; omega

theorem record_keeps {K W : UInt64 → Prop} {k : Nat} {x extra : UInt64} {v w : SvmState} (y : Stay K W k x s v)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (room : 72 ≤ v.stackSp.toNat) (h : handoverRecord arr (x + 88) extra v = .ok u w) :
    Stay K W (k + 72) x s w := by
  have a2 := y.free.account.2
  have e88 : (x + 88).toNat = x.toNat + 88 := plus (n := 88) (by simp; omega)
  have low := y.ran.low
  unfold handoverRecord at h
  past h
  take_step _a x1 e1 at h
  have i1 v : Puts (x + 88) Own (pubkeyCopy (x + 88 + Crv.pool) v) := puts_key rfl (by decide +kernel)
  have y := y.put top ((i1 _).put _ _ _ e1)
  past h
  take_step _a x2 e2 at h
  have i2 v : Puts (x + 88) Own (pubkeyCopy (x + 88 + Crv.reserveReceiver) v) := puts_key rfl (by decide +kernel)
  have y := y.put top ((i2 _).put _ _ _ e2)
  past h
  take_step _a x3 e3 at h
  have i3 v : Puts (x + 88) Own (pubkeyCopy (x + 88 + Crv.bufferReceiver) v) := puts_key rfl (by decide +kernel)
  have y := y.put top ((i3 _).put _ _ _ e3)
  have sp3 : x3.stackSp = v.stackSp := ((i3 _).put _ _ _ e3).sp.trans (((i2 _).put _ _ _ e2).sp.trans ((i1 _).put _ _ _ e1).sp)
  past h
  take_step _a x4 e4 at h
  have n4 := evidence_into e4 (by rw [sp3]; omega) (by rw [sp3]; omega) (by omega)
  have y := y.into top n4 (setting_ok e4)
  have r4 := n4.room; have l4 := n4.low
  rw [sp3] at r4 l4
  past h
  take_step _a x5 e5 at h
  have y := y.into top (data_into e5 (by omega) (by omega) (by omega)) (setting_ok e5)
  only_reads_left h
  take_step _a x6 e6 at h
  have i6 v : Puts (x + 88) Own (storeU64 (x + 88) Crv.vaultBefore v) := puts64 (UInt64.add_zero _).symm (by decide)
  have y := y.put top ((i6 _).put _ _ _ e6)
  only_reads_left h
  take_step _a x7 e7 at h
  have i7 v : Puts (x + 88) Own (storeU64 (x + 88) Crv.supply v) := puts64 (UInt64.add_zero _).symm (by decide)
  have y := y.put top ((i7 _).put _ _ _ e7)
  only_reads_left h
  take_step _a x8 e8 at h
  have i8 v : Puts (x + 88) Own (storeU64 (x + 88) Crv.escrowAfter v) := puts64 (UInt64.add_zero _).symm (by decide)
  have y := y.put top ((i8 _).put _ _ _ e8)
  take_step _a x9 e9 at h
  have y := y.puts top e9
  have i10 v : Puts (x + 88) Own (storeU8 (x + 88) Crv.phase v) := puts8 (UInt64.add_zero _).symm (by decide)
  exact y.put top ((i10 _).put _ _ _ h)

theorem handover_keeps (p : Paying s arr) (room : 101000 ≤ s.stackSp.toNat) (spaced : Spaced big s arr 15) (lens : Lengths big s arr 15)
    (keys : KeyApart s arr 0 written) (h : handover arr data program s = .ok u t) : TermsStay (s.readU64 (arr + 8 * 0)) s t := by
  have top := p.top
  have inp := p.input
  have y0 := Stay.start (unwritten_slot inp spaced lens (by decide) written_small keys)
  unfold handover at h
  past h
  take_step _a x1 e1 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step _c x2 e2 at h
  obtain ⟨rfl, us, -⟩ := curve_ok e2 (by omega)
  have y1 := y0.uses top us (setting_ok e2)
  have l1 := us.low; have r1 := us.room
  past h
  past h
  past h
  past h
  past h
  past h
  take_step _a x3 e3 at h
  have y2 := y1.uses top (checks_uses e3 (by omega)) (setting_ok e3)
  take_step extra x4 e4 at h
  have N2 (i : UInt64) (l : i.toNat < 15) : x3.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same y2.ran i l
  have q4 := e4
  rw [show s.readU64 (arr + 8 * 0) = nth x3 arr 0 from (N2 0 (by decide)).symm] at q4
  obtain rfl := (extra_ok q4).1.symm
  have l2 := y2.ran.low; have r2 := y2.ran.room
  take_step _a y e5 at h
  have y3 := record_keeps y2 top (by omega) e5
  have l3 := y3.ran.low; have r3 := y3.ran.room
  have N (i : UInt64) (l : i.toNat < 15) : y.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same y3.ran i l
  have py : Paying y arr := ⟨inp.keep y3.ran, fun i j li lj q => p.distinct i j li lj (by rwa [N i li, N j lj] at q), by omega, by omega⟩
  have tail : payOut arr (s.readU64 (arr + 8 * 0) + 88) extra y = .ok u t := h
  obtain ⟨space, housed⟩ := y3.free.fence
  have same_slots {v : UInt64} (m : Slots y arr 15 v) : Slots s arr 15 v := by
    obtain ⟨i, l, rfl⟩ := m; exact ⟨i, l, N i l⟩
  have out := (paid_out (space := space) tail py (by rw [nth, N 0 (by decide)])
    (fun i j li lj => housed.beside _ _ (same_slots ⟨i, li, rfl⟩) (same_slots ⟨j, lj, rfl⟩)) (housed.sub fun _ m => same_slots m)
    fun j m => by
      have lj := written_small j m
      rw [nth, nth, N 0 (by decide), N j lj]
      exact y3.free.other _ ⟨j, m, rfl⟩).2.2.2.2.2
  rw [nth, N 0 (by decide)] at out
  exact fun o m => (out _ (within (inp.acc 0 (by decide)) m)).trans (y3.terms o m)

/-! ### A call that names no account as writable -/

/-- From `s` to `t` no byte from the stack pointer on changed, and at most `k` bytes of stack were taken. Calls may have been made. -/
structure Calm (k : Nat) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  setting : settingOf t = settingOf s

theorem silent_call {ix infos n seeds q rc : UInt64} {v w : SvmState} (h : sysInvokeSignedC ix infos n seeds q v = .ok rc w)
    (none_ : ∀ m ∈ decodeCpiMetas v.mem (callOf v ix infos n seeds q).metasPtr (callOf v ix infos n seeds q).metasLen.toNat,
      m.isWritable = false) : w.mem = v.mem := by
  rw [(call_checked h).2]
  funext a
  rw [List.filterMap_eq_nil_iff.mpr fun info _ => ?_]
  · rfl
  · cases e : cpiWriteWindowOf _ _ _ info _ with
    | none => rfl
    | some win =>
      obtain ⟨m, mine, yes, -⟩ := writable_named (window_of e).1
      rw [none_ m mine] at yes
      cases yes

/-- The first `n` entries of the list of accounts at `b + 40` say read only. -/
def ReadOnly (b : UInt64) (n : Nat) (v : SvmState) : Prop := ∀ j < n, v.mem (b + UInt64.ofNat (48 + 16 * j)) = 0

theorem entries_read_only {m : UInt64 → UInt8} {n : Nat} : ∀ {p : UInt64}, (∀ j < n, m (p + UInt64.ofNat (8 + 16 * j)) = 0) →
    ∀ w ∈ decodeCpiMetas m p n, w.isWritable = false := by
  induction n with
  | zero => intro _ _ w mine; cases mine
  | succ n ih =>
    intro p z w mine
    simp only [decodeCpiMetas, List.mem_cons] at mine
    rcases mine with rfl | mine
    · have := z 0 (by omega)
      simpa using this
    · refine ih (p := p + 16) (fun j l => ?_) w mine
      have := z (j + 1) (by omega)
      rw [UInt64.add_assoc]
      rwa [show 8 + 16 * (j + 1) = 16 + (8 + 16 * j) by omega, UInt64.ofNat_add] at this

/-- The bytes before `n`, and the `n` bytes from `o` on. -/
def Below (n : Nat) (o : UInt64) : Prop := o.toNat < n
def Span (o : UInt64) (n : Nat) (q : UInt64) : Prop := o.toNat ≤ q.toNat ∧ q.toNat < o.toNat + n
instance (n : Nat) : DecidablePred (Below n) := fun o => by unfold Below; infer_instance
instance (o : UInt64) (n : Nat) : DecidablePred (Span o n) := fun q => by unfold Span; infer_instance

theorem ReadOnly.keep {b : UInt64} {n : Nat} {P : UInt64 → Prop} {v w : SvmState} (h : ReadOnly b n v) (p : Put b P v w)
    (off : ∀ j < n, ¬ P (UInt64.ofNat (48 + 16 * j))) : ReadOnly b n w := fun j l =>
  (p.mem _ fun o q e => off j l (by rw [UInt64.add_right_inj] at e; rwa [e])).trans (h j l)

theorem nat_off (i : Nat) (l : i < 4096) : (UInt64.ofNat i).toNat = i := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

theorem span_low {o : UInt64} {n : Nat} (k i : Nat) (l : k + i < n) (z : o.toNat + n < 2 ^ 64) (small : n < 4096) :
    Span o n (o + UInt64.ofNat k + UInt64.ofNat i) := by
  have e1 := nat_off k (by omega)
  have e2 := nat_off i (by omega)
  have p1 : (o + UInt64.ofNat k).toNat = o.toNat + k := by rw [plus (by omega), e1]
  have p2 : (o + UInt64.ofNat k + UInt64.ofNat i).toNat = o.toNat + k + i := by rw [plus (by omega), p1, e2]
  unfold Span; omega

theorem entry_put {b o a : UInt64} {v w : SvmState} (h : readOnlyMeta (b + o) a v = .ok u w) (z : o.toNat + 16 < 2 ^ 64) :
    Put b (Span o 16) v w ∧ w.mem (b + (o + 8)) = 0 := by
  unfold readOnlyMeta at h
  obtain ⟨_, x, e1, e2⟩ := bind_ok.mp h
  have i1 : Puts b (Span o 16) (storeU64 (b + o) 0 (AccountView.keyPtr a)) :=
    puts64 rfl fun k => span_low 0 k.val (by omega) z (by decide)
  have i2 : Puts b (Span o 16) (storeU64 (b + o) 8 0) := puts64 rfl fun k => span_low 8 k.val (by omega) z (by decide)
  refine ⟨(i1.put _ _ _ e1).trans (i2.put _ _ _ e2), ?_⟩
  have e := store64_ok.mp e2
  have r : w.readU64 (b + o + 8) = 0 := by rw [e]; exact SvmState.readU64_writeU64_same ..
  rw [← UInt64.add_assoc, e]
  generalize b + o + 8 = p
  simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem info_put {b i a : UInt64} {v w : SvmState} (h : writeAccountInfo (b + i) a v = .ok u w) (z : i.toNat + 56 < 2 ^ 64) :
    Put b (Span i 56) v w := by
  have q (o x : UInt64) (l : o.toNat + 8 ≤ 56) : Puts b (Span i 56) (storeU64 (b + i) o x) := puts64 rfl fun j => by
    have := span_low (o := i) (n := 56) o.toNat j.val (by omega) z (by decide)
    rwa [UInt64.ofNat_toNat] at this
  have r (o : UInt64) (x : UInt8) (l : o.toNat < 56) : Puts b (Span i 56) (storeU8 (b + i) o x) := puts8 rfl (by
    have := span_low (o := i) (n := 56) o.toNat 0 (by omega) z (by decide)
    rwa [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this)
  have whole : Puts b (Span i 56) (writeAccountInfo (b + i) a) := by
    unfold writeAccountInfo
    repeat' first
      | with_reducible refine puts_bind ?_ fun _ => ?_
      | (with_reducible refine q _ _ ?_; decide)
      | (with_reducible refine r _ _ ?_; decide)
      | infer_instance
  exact whole.put _ _ _ h

/-- One more entry, and with it the info of the account behind all entries. -/
theorem entry_more {b a o : UInt64} {n : Nat} {v w : SvmState} (h : readOnlyMeta (b + o) a v = .ok u w) (z : ReadOnly b n v)
    (e : o.toNat = 40 + 16 * n) (l : n ≤ 20) : ReadOnly b (n + 1) w ∧ Put b (Below 2752) v w := by
  obtain ⟨p, zero⟩ := entry_put h (by omega)
  refine ⟨fun j lj => ?_, p.mono fun q m => by unfold Below; unfold Span at m; omega⟩
  by_cases last : j = n
  · subst last
    rw [show UInt64.ofNat (48 + 16 * j) = o + 8 from UInt64.toNat_inj.mp (by
      rw [nat_off _ (by omega), plus (p := o) (n := 8) (by simp; omega), e]; simp; omega)]
    exact zero
  · exact z.keep p (fun i li q => by unfold Span at q; rw [nat_off _ (by omega)] at q; omega) j (by omega)

theorem tail_more {b slot o i : UInt64} {n : Nat} {v w : SvmState} (h : tailEntry slot (b + o) (b + i) v = .ok u w) (z : ReadOnly b n v)
    (e : o.toNat = 40 + 16 * n) (l : n ≤ 20) (li : 376 ≤ i.toNat ∧ i.toNat ≤ 2168) : ReadOnly b (n + 1) w ∧ Put b (Below 2752) v w := by
  unfold tailEntry at h
  past h
  take_step _a x e1 at h
  past h
  obtain ⟨z1, p1⟩ := entry_more e1 z e l
  have p2 := info_put h (by omega)
  exact ⟨z1.keep p2 fun j lj q => by unfold Span at q; rw [nat_off _ (by omega)] at q; omega,
    p1.trans (p2.mono fun q m => by unfold Below; unfold Span at m; omega)⟩

section
variable {b i j : UInt64} {P : UInt64 → Prop}
theorem behind64 {v : UInt64} (h : ∀ k : Fin 8, P (i + j + UInt64.ofNat k.val)) : Puts b P (storeU64 (b + i) j v) := puts64 rfl h
theorem behind16 {v : UInt16} (h : P (i + j) ∧ P (i + j + 1)) : Puts b P (storeU16 (b + i) j v) := puts16 rfl h
theorem behind8 {v : UInt8} (h : P (i + j)) : Puts b P (storeU8 (b + i) j v) := puts8 rfl h
theorem behind_key {q : UInt64} (h : ∀ k : Fin 32, P (i + j + UInt64.ofNat k.val)) : Puts b P (pubkeyCopy (b + i + j) q) :=
  puts_key (UInt64.add_assoc _ _ _) h
end

/-- The same as `puts` for functions that write a buffer at a fixed distance behind the block. -/
macro "puts_behind" " [" ds:ident,* "]" : tactic => `(tactic| (
  unfold $[$ds]*
  repeat' (first
    | with_reducible refine puts_bind ?_ (fun _ => ?_)
    | (with_reducible refine behind64 ?_; decide +kernel)
    | (with_reducible refine behind_key ?_; decide +kernel)
    | (with_reducible refine behind8 ?_; decide +kernel)
    | (with_reducible refine behind16 ?_; decide +kernel)
    | infer_instance)))

/-- What a list of entries for the tail does: `n` entries behind the five of the prefix. -/
def TailPut (b : UInt64) (n : Nat) (f : SolanaM Unit) : Prop :=
  ∀ v w, ReadOnly b 5 v → f v = .ok () w → ReadOnly b (5 + n) w ∧ Put b (Below 2752) v w

theorem tail_start {b : UInt64} : TailPut b 2 (tail2 arr b) := fun v w z h => by
  unfold tail2 at h
  obtain ⟨_, x, e1, e2⟩ := bind_ok.mp h
  obtain ⟨z1, p1⟩ := tail_more e1 z rfl (by decide) (by decide)
  obtain ⟨z2, p2⟩ := tail_more e2 z1 rfl (by decide) (by decide)
  exact ⟨z2, p1.trans p2⟩
theorem tail_next {b slot o i : UInt64} {n : Nat} {f : SolanaM Unit} (t : TailPut b n f) (e : o.toNat = 40 + 16 * (5 + n)) (l : n ≤ 15)
    (li : 376 ≤ i.toNat ∧ i.toNat ≤ 2168) : TailPut b (n + 1) (f >>= fun _ => tailEntry slot (b + o) (b + i)) := fun v w z h => by
  obtain ⟨_, x, e1, e2⟩ := bind_ok.mp h
  obtain ⟨z1, p1⟩ := t v x z e1
  obtain ⟨z2, p2⟩ := tail_more e2 z1 e (by omega) li
  exact ⟨z2, p1.trans p2⟩

section
variable {b : UInt64}
theorem tail3_put : TailPut b 3 (tail3 arr b) := tail_next tail_start rfl (by decide) (by decide)
theorem tail4_put : TailPut b 4 (tail4 arr b) := tail_next tail3_put rfl (by decide) (by decide)
theorem tail5_put : TailPut b 5 (tail5 arr b) := tail_next tail4_put rfl (by decide) (by decide)
theorem tail6_put : TailPut b 6 (tail6 arr b) := tail_next tail5_put rfl (by decide) (by decide)
theorem tail7_put : TailPut b 7 (tail7 arr b) := tail_next tail6_put rfl (by decide) (by decide)
theorem tail8_put : TailPut b 8 (tail8 arr b) := tail_next tail7_put rfl (by decide) (by decide)
theorem tail9_put : TailPut b 9 (tail9 arr b) := tail_next tail8_put rfl (by decide) (by decide)
theorem tail10_put : TailPut b 10 (tail10 arr b) := tail_next tail9_put rfl (by decide) (by decide)
theorem tail11_put : TailPut b 11 (tail11 arr b) := tail_next tail10_put rfl (by decide) (by decide)
theorem tail12_put : TailPut b 12 (tail12 arr b) := tail_next tail11_put rfl (by decide) (by decide)
theorem tail13_put : TailPut b 13 (tail13 arr b) := tail_next tail12_put rfl (by decide) (by decide)
theorem tail14_put : TailPut b 14 (tail14 arr b) := tail_next tail13_put rfl (by decide) (by decide)
theorem tail15_put : TailPut b 15 (tail15 arr b) := tail_next tail14_put rfl (by decide) (by decide)
theorem tail16_put : TailPut b 16 (tail16 arr b) := tail_next tail15_put rfl (by decide) (by decide)

theorem copy_put {o src n : UInt64} (ok : ∀ x : UInt64, x.toNat < 256 → Below 2752 (o + x)) (k : Nat) : ∀ (i : UInt64) (v w : SvmState),
    (n - i).toNat = k → copyBytes (b + o) src i n v = .ok u w → Put b (Below 2752) v w := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i v w e h
    rw [copyBytes] at h
    split at h
    · rename_i l
      past h
      take_step _a x e1 at h
      have i1 v : Puts b (Below 2752) (storeU8 (b + o) (i &&& 255) v) := puts8 rfl (ok _ (by
        rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)))
      exact ((i1 _).put _ _ _ e1).trans (ih _ (e ▸ loop_step l) (i + 1) x w rfl h)
    · obtain rfl := (pure_ok.mp h).2
      exact .refl ..
instance (src i n : UInt64) : Puts b (Below 2752) (copyBytes (b + 2224 + 271) src i n) := ⟨fun v a w h => by
  rw [UInt64.add_assoc] at h
  refine copy_put (u := a) (o := 2224 + 271) (fun x l => ?_) _ i v w rfl h
  unfold Below
  rw [plus (by have : (2224 + 271 : UInt64).toNat = 2495 := rfl; omega)]
  have : (2224 + 271 : UInt64).toNat = 2495 := rfl
  omega⟩
theorem infos_put : Puts b (Below 2752) (prefixInfos arr b) := by
  have q (o a : UInt64) (l : o.toNat ≤ 1272) : Puts b (Below 2752) (writeAccountInfo (b + o) a) := ⟨fun _ _ _ h =>
    (info_put h (by omega)).mono fun q m => by unfold Below; unfold Span at m; omega⟩
  unfold prefixInfos
  repeat' first
    | with_reducible refine puts_bind ?_ fun _ => ?_
    | (with_reducible refine q _ _ ?_; decide)
    | infer_instance
theorem data_put : Puts b (Below 2752) (graduationData arr data (b + 2224)) := by puts_behind [graduationData]

theorem graduation_call {v w : SvmState} (h : graduationCall arr data b v = .ok u w) : ReadOnly b 5 w ∧ Put b (Below 2752) v w := by
  unfold graduationCall at h
  take_step _a x1 e1 at h
  take_step _a x2 e2 at h
  have p := (infos_put.put _ _ _ e1).trans (data_put.put _ _ _ e2)
  past h
  take_step _a x3 e3 at h
  obtain ⟨z3, p3⟩ := entry_more (n := 0) e3 (fun _ l => absurd l (by omega)) rfl (by decide)
  past h
  take_step _a x4 e4 at h
  obtain ⟨z4, p4⟩ := entry_more e4 z3 rfl (by decide)
  past h
  take_step _a x5 e5 at h
  obtain ⟨z5, p5⟩ := entry_more e5 z4 rfl (by decide)
  past h
  take_step _a x6 e6 at h
  obtain ⟨z6, p6⟩ := entry_more e6 z5 rfl (by decide)
  past h
  obtain ⟨z7, p7⟩ := entry_more h z6 rfl (by decide)
  exact ⟨z7, (((((p.trans p3).trans p4).trans p5).trans p6).trans p7)⟩
end

/-- **The call to the Verifier changes no account**, whatever the program behind it does: its list names none as writable. -/
theorem verifier_calm {infos metas : UInt64} {n : Nat} {tail : UInt64 → SolanaM Unit} (put : ∀ b, TailPut b n (tail b))
    (count : metas.toNat = 5 + n) (few : n ≤ 16) (room : 2752 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (h : (stackAlloc graduationBuffer >>= fun b => graduationCall arr data b >>= fun _ => tail b >>= fun _ =>
      callVerifier arr data b infos metas) s = .ok u t) : Calm 2752 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  take_step b x1 al at h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (show graduationBuffer.toNat ≤ s.stackSp.toNat from room)
  have n0 : graduationBuffer.toNat = 2752 := rfl
  rw [n0] at e us
  take_step _a x2 e2 at h
  obtain ⟨z2, p2⟩ := graduation_call e2
  take_step _a x3 e3 at h
  obtain ⟨z3, p3⟩ := put b _ _ z2 e3
  unfold callVerifier at h
  past h
  past h
  take_step _a x4 e4 at h
  obtain ⟨head, w4⟩ := head_ok e4 (by omega)
  have i4 : Put b (Below 40) x3 x4 := by
    have i k d : Puts b (Below 40) (writeInstruction b k (b + 40) metas (b + 2224) d) := by puts [writeInstruction]
    exact (i _ _).put _ _ _ e4
  have z4 : ReadOnly b (5 + n) x4 := z3.keep i4 fun j _ q => by
    unfold Below at q
    rw [nat_off _ (by omega)] at q
    omega
  take_step rc x5 e5 at h
  obtain rfl := (require_ok.mp h).2
  have calls : t.mem = x4.mem := silent_call e5 (by
    have m1 : (callOf x4 b (b + 376) infos 0 0).metasPtr = b + 40 := head.2.1
    have m2 : (callOf x4 b (b + 376) infos 0 0).metasLen = metas := head.2.2.1
    rw [m1, m2, count]
    refine entries_read_only fun j l => ?_
    have := z4 j l
    rwa [show 48 + 16 * j = 40 + (8 + 16 * j) by omega, UInt64.ofNat_add, ← UInt64.add_assoc] at this)
  have all := (p2.trans p3).trans (i4.mono fun q m => by unfold Below at m ⊢; omega)
  have sp5 : t.stackSp = b := ((sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ e5).1).trans (all.sp.trans sp)
  refine ⟨fun a l => ?_, by rw [sp5]; omega, by rw [sp5]; omega, (call_setting e5).trans (all.setting.trans (setting_ok al))⟩
  rw [calls]
  refine (all.mem a fun o m q => ?_).trans (us.mem a l)
  have := congrArg UInt64.toNat q
  unfold Below at m
  rw [plus (by omega)] at this
  omega

theorem one_way {c : Prop} [Decidable c] {f g : SolanaM Unit} {Q : Prop} (h : (if c then f else g) s = .ok u t) (x : f s = .ok u t → Q)
    (y : g s = .ok u t → Q) : Q := by
  by_cases d : c
  · exact x (by rwa [ite_eq_left d] at h)
  · exact y (by rwa [ite_eq_right d] at h)

theorem graduation_calm {count : UInt64} (room : 2752 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (h : assertGraduation arr data count s = .ok u t) : Calm 2752 s t := by
  unfold assertGraduation at h
  refine one_way h (verifier_calm (fun _ => tail_start) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail3_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail4_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail5_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail6_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail7_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail8_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail9_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail10_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail11_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail12_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail13_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail14_put) rfl (by decide) room top) fun h => ?_
  refine one_way h (verifier_calm (fun _ => tail15_put) rfl (by decide) room top) fun h => ?_
  exact verifier_calm (fun _ => tail16_put) rfl (by decide) room top h

/-! ### The call to the Register, and the end -/

local instance (a d o : UInt64) : Silent (commitData a d o) := by silent [commitData]
local instance (a c : UInt64) : Reads (finalizeShares a c) := by only_reads [finalizeShares, requireMintAuthority]
local instance (a c : UInt64) : Reads (finalizeMoney a c) := by only_reads [finalizeMoney]
local instance (a c : UInt64) : Silent (finalizeShares a c) := by silent [finalizeShares, requireMintAuthority]
local instance (a c : UInt64) : Silent (finalizeMoney a c) := by silent [finalizeMoney]
local instance (a c p : UInt64) : Silent (finalizeChecks a c p) := by silent [finalizeChecks]

def commitWrites : List UInt64 := [11, 12, 13]

theorem commit_small : ∀ j ∈ commitWrites, j.toNat < 15 := by
  intro j m
  simp only [commitWrites, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> decide

theorem commit_guard {n : Nat} (inp : Input s arr n) (all : 17 ≤ n) (room : 1000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (h : commitGraduation arr data s = .ok u t) : Guard (Slots s arr n) (At s arr commitWrites) 952 s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have sub : ∀ y, At s arr commitWrites y → Slots s arr n y := by
    rintro _ ⟨j, m, rfl⟩; exact ⟨j, by have := commit_small j m; omega, rfl⟩
  unfold commitGraduation at h
  have hh : settingOf s = settingOf s := rfl
  nx buf s0 al at h hh
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (952 : UInt64).toNat ≤ s.stackSp.toNat by show 952 ≤ _; omega)
  have n0 : (952 : UInt64).toNat = 952 := rfl
  rw [n0] at e us
  have w : buf.toNat + 952 < 2 ^ 64 := by omega
  have N (i : UInt64) (l : i.toNat < 17) : s0.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same us.ran i (by omega)
  take_step curve x1 e1 at h
  obtain ⟨c1, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step payer x1 e1 at h
  obtain ⟨c2, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step config x1 e1 at h
  obtain ⟨c3, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step release x1 e1 at h
  obtain ⟨c4, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step slot x1 e1 at h
  obtain ⟨c5, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step inst x1 e1 at h
  obtain ⟨c6, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step system x1 e1 at h
  obtain ⟨c7, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  clear e1
  rw [N _ (by decide)] at c1 c2 c3 c4 c5 c6 c7
  have f : Filled s0 s0 buf 152 544 [] := .start
  nx _a v m1 at h hh
  nx _a v i1 at h hh
  have f := f.add m1 i1 (a' := curve) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear m1 i1
  nx _a v m1 at h hh
  nx _a v i1 at h hh
  have f := f.add m1 i1 (a' := payer) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear m1 i1
  nx _a v m1 at h hh
  nx _a v i1 at h hh
  have f := f.add m1 i1 (a' := config) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear m1 i1
  nx _a v m1 at h hh
  nx _a v i1 at h hh
  have f := f.add m1 i1 (a' := release) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear m1 i1
  nx _a v m1 at h hh
  nx _a v i1 at h hh
  have f := f.add m1 i1 (a' := slot) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear m1 i1
  nx _a v m1 at h hh
  nx _a v i1 at h hh
  have f := f.add m1 i1 (a' := inst) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear m1 i1
  nx _a v m1 at h hh
  nx _a v7 i1 at h hh
  have f := f.add m1 i1 (a' := system) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  clear m1 i1
  nx _a v8 d1 at h hh
  have r : Rest buf 544 952 v7 v7 := .refl
  have d : Put buf (Span 544 220) v7 v8 := by
    have i : Puts buf (Span 544 220) (commitData arr data (buf + 544)) := by puts_behind [commitData]
    exact i.put _ _ _ d1
  have calls8 : v8.cpiTrace = v7.cpiTrace := (quiet (commitData arr data (buf + 544)) v7).2.1 _ _ d1
  have wd : Wrote (buf.toNat + 544) 220 v7 v8 := ⟨fun a far => d.mem a fun o m q => by
    have q := congrArg UInt64.toNat q
    unfold Span at m
    have n1 : (544 : UInt64).toNat = 544 := rfl
    rw [plus (by omega)] at q
    omega, d.sp, calls8⟩
  have r := r.wrote wd (by omega)
  past h
  nx _a v9 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  nx seeds v10 sg at h hh
  have q2 : (buf + 768).toNat = buf.toNat + 768 := plus (by simp; omega)
  have r := r.wrote (signer_wrote sg (by omega)) (by omega)
  have head := (head_ok hd (by omega)).1.keep (signer_wrote sg (by omega)).touched (by omega) (fun x h => by omega)
  refine send_guard (b := buf) (i := 152) (cnt := 7) (n := 544) us e top f r hh rfl (by simp) h head sub fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  have there (i : UInt64) (l : i.toNat < 17) : Slots s arr n (s.readU64 (arr + 8 * i)) ∧ Account (s.readU64 (arr + 8 * i)) :=
    ⟨⟨i, by omega, rfl⟩, inp.acc i (by omega)⟩
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · subst c1; exact ⟨⟨(there 0 (by decide)).1, fun z => absurd rfl z⟩, (there 0 (by decide)).2⟩
  · subst c2; exact ⟨⟨(there 13 (by decide)).1, fun _ => ⟨13, by decide, rfl⟩⟩, (there 13 (by decide)).2⟩
  · subst c3; exact ⟨⟨(there 1 (by decide)).1, fun z => absurd rfl z⟩, (there 1 (by decide)).2⟩
  · subst c4; exact ⟨⟨(there 2 (by decide)).1, fun z => absurd rfl z⟩, (there 2 (by decide)).2⟩
  · subst c5; exact ⟨⟨(there 11 (by decide)).1, fun _ => ⟨11, by decide, rfl⟩⟩, (there 11 (by decide)).2⟩
  · subst c6; exact ⟨⟨(there 12 (by decide)).1, fun _ => ⟨12, by decide, rfl⟩⟩, (there 12 (by decide)).2⟩
  · subst c7; exact ⟨⟨(there 14 (by decide)).1, fun z => absurd rfl z⟩, (there 14 (by decide)).2⟩

/-- The checks of the end write to new stack only. -/
theorem end_checks_use {c : UInt64} (room : 1000 ≤ s.stackSp.toNat) (h : finalizeChecks arr c program s = .ok u t) : Uses 256 s t := by
  unfold finalizeChecks at h
  past h
  past h
  past h
  take_step _a x1 e1 at h
  have u1 := top_uses e1 (by omega)
  have r1 := u1.room; have l1 := u1.low
  take_step _a x2 e2 at h
  have u2 := u1.trans (handover_release e2 (by omega)).2.2
  have r2 := u2.room; have l2 := u2.low
  only_reads_left h
  take_step hash x3 al at h
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (show (32 : UInt64).toNat ≤ x2.stackSp.toNat by show 32 ≤ _; omega)
  have n32 : (32 : UInt64).toNat = 32 := rfl
  rw [n32] at e us
  have u3 := u2.trans us
  past h
  take_step _a x4 e4 at h
  have u4 := commitment_uses e4 u3 (by rw [sp]; omega) (by omega)
  only_reads_left h
  rw [reads h]
  exact u4.more (by decide)

theorem finalize_keeps {count : UInt64} {n : Nat} (inp : Input s arr n) (all : 17 ≤ n) (room : 100000 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (spaced : Spaced big s arr n) (lens : Lengths big s arr n)
    (keys : KeyApart s arr 0 commitWrites) (h : finalize arr data program count s = .ok u t) :
    TermsStay (s.readU64 (arr + 8 * 0)) s t := by
  have y0 := Stay.start (unwritten_slot inp spaced lens (show (0 : UInt64).toNat < n by show 0 < n; omega)
    (fun j m => by have := commit_small j m; omega) keys)
  unfold finalize at h
  past h
  take_step _a x1 e1 at h
  obtain ⟨rfl, q⟩ := load64_ok.mp e1; obtain rfl := q.symm
  take_step _c x2 e2 at h
  obtain ⟨rfl, us, -⟩ := curve_ok e2 (by omega)
  have y := y0.uses top us (setting_ok e2)
  have l := us.low; have r := us.room
  take_step _a x3 e3 at h
  have y := y.uses top (end_checks_use (by omega) e3) (setting_ok e3)
  past h
  take_step _a x4 e4 at h
  have l := y.ran.low; have r := y.ran.room
  have calm := graduation_calm (by omega) (by omega) e4
  have y := y.step top (fun a l _ => calm.mem a l) calm.low calm.room calm.setting
  take_step _a x5 e5 at h
  have l := y.ran.low; have r := y.ran.room
  have N (i : UInt64) (l : i.toNat < n) : x4.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := inp.same y.ran i l
  have g := (commit_guard (inp.keep y.ran) all (by omega) (by omega) e5).mono (L := Slots s arr n) (V := At s arr commitWrites)
    (by rintro _ ⟨i, l, rfl⟩; exact ⟨i, l, N i l⟩)
    (by rintro _ ⟨i, m, rfl⟩; exact ⟨i, m, N i (by have := commit_small i m; omega)⟩)
    (by rintro _ ⟨j, m, rfl⟩; exact ⟨j, by have := commit_small j m; omega, rfl⟩)
  have y := y.guard g
  have l := y.ran.low; have r := y.ran.room
  take_step _a x6 e6 at h
  have i6 v : Puts (s.readU64 (arr + 8 * 0) + 88) Own (storeU8 (s.readU64 (arr + 8 * 0) + 88) Crv.phase v) :=
    puts8 (UInt64.add_zero _).symm (by decide)
  have y := y.put top ((i6 _).put _ _ _ e6)
  have sp6 := ((i6 _).put _ _ _ e6).sp
  take_step _a x7 e7 at h
  have y := y.uses top (time_ok e7 (by rw [sp6]; omega) (by rw [sp6]; omega)).2 (setting_ok e7)
  take_step _a x8 e8 at h
  have i8 v : Puts (s.readU64 (arr + 8 * 0) + 88) Own (storeU64 (s.readU64 (arr + 8 * 0) + 88) Crv.graduatedAt v) :=
    puts64 (UInt64.add_zero _).symm (by decide)
  have y := y.put top ((i8 _).put _ _ _ e8)
  past h
  take_step _a x9 e9 at h
  have i9 v : Puts (s.readU64 (arr + 8 * 0) + 88) Own (pubkeyCopy (s.readU64 (arr + 8 * 0) + 88 + Crv.market) v) := puts_key rfl (by decide +kernel)
  have y := y.put top ((i9 _).put _ _ _ e9)
  have i10 v : Puts (s.readU64 (arr + 8 * 0) + 88) Own (storeU64 (s.readU64 (arr + 8 * 0) + 88) Crv.reserve v) :=
    puts64 (UInt64.add_zero _).symm (by decide)
  exact (y.put top ((i10 _).put _ _ _ h)).terms

end PerpUpG0004.CurveKeeps
