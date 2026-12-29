-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceLooks

/-!
# When a look is a sample, and what stays pending

`look_is`: a look starts the run again, takes a sample, or waits, and the clocks alone decide which. `waiting_looks`: of
any looks within one interval the nearest to `M` stays pending, in whatever order they came.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

namespace PerpUpG0004.PriceSamples
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceCap PerpUpG0004.PriceHistory
open PerpUpG0004.PriceLooks

/-- The slots since the pending look are more than `gapSlots`: the run ended. -/
def Silence (s : State) (slot : UInt64) : Prop :=
  s.pendingSlot.toNat + (third16 s.timing).toNat < slot.toNat

/-- The run goes on, and the pending look has rested by both clocks: `restSlots` slots, and `restSeconds` seconds of the
cluster's clock, which has not gone back behind the pending look. -/
def Rested (s : State) (slot time : UInt64) : Prop :=
  slot.toNat ≤ s.pendingSlot.toNat + (third16 s.timing).toNat ∧
    s.pendingSlot.toNat + (low16 s.timing).toNat ≤ slot.toNat ∧
    s.pendingTime.toNat + (second16 s.timing).toNat ≤ time.toNat

theorem stale_iff {s : State} {slot : UInt64} (past : s.pendingSlot ≤ slot) : staleAt s slot ≠ 0 ↔ Silence s slot := by
  have le := UInt64.le_iff_toNat_le.mp past
  unfold staleAt lapsed Silence
  split
  · next h =>
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ past] at h
    exact ⟨fun _ => by omega, fun _ => by decide⟩
  · next h =>
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ past] at h
    exact ⟨fun no => absurd rfl no, fun yes => by omega⟩

theorem sample_iff {s : State} {slot time : UInt64} (past : s.pendingSlot ≤ slot) :
    sampleAt s slot time ≠ 0 ↔ Rested s slot time := by
  have le := UInt64.le_iff_toNat_le.mp past
  have stale := stale_iff past
  unfold sampleAt Rested
  by_cases h : staleAt s slot = 0
  · have run : ¬ Silence s slot := fun yes => stale.mpr yes h
    unfold Silence at run
    rw [h]
    change rested slot time s.pendingSlot s.pendingTime (low16 s.timing) (second16 s.timing) ≠ 0 ↔ _
    unfold rested
    split
    · next r =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at r
      obtain ⟨⟨slots, behind⟩, seconds⟩ := r
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ past] at slots
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ behind] at seconds
      have := UInt64.le_iff_toNat_le.mp behind
      exact ⟨fun _ => by omega, fun _ => by decide⟩
    · next r =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at r
      refine ⟨fun no => absurd rfl no, fun yes => absurd ⟨⟨?_, ?_⟩, ?_⟩ r⟩
      · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ past]
        omega
      · rw [UInt64.le_iff_toNat_le]
        omega
      · have behind : s.pendingTime ≤ time := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ behind]
        omega
  · have ended := stale.mp h
    unfold Silence at ended
    rw [show (staleAt s slot != 0) = true from bne_iff_ne.mpr h]
    exact ⟨fun no => absurd rfl no, fun yes => by omega⟩

/-! ### The pending value -/

/-- `a` is at least as near to `mark` as `b`, and if both are as near, `a` is not above `b`. -/
def Nearer (mark a b : UInt64) : Prop :=
  (distance a mark).toNat < (distance b mark).toNat ∨
    (distance a mark).toNat = (distance b mark).toNat ∧ a.toNat ≤ b.toNat

theorem Nearer.refl (mark a : UInt64) : Nearer mark a a := .inr ⟨rfl, Nat.le_refl _⟩

theorem Nearer.trans {mark a b c : UInt64} (h : Nearer mark a b) (k : Nearer mark b c) : Nearer mark a c := by
  unfold Nearer at h k ⊢
  omega

theorem Nearer.antisymm {mark a b : UInt64} (h : Nearer mark a b) (k : Nearer mark b a) : a = b := by
  unfold Nearer at h k
  exact UInt64.toNat_inj.mp (by omega)

theorem nearest_least (pending look mark : UInt64) :
    Nearer mark (nearest pending look mark) pending ∧ Nearer mark (nearest pending look mark) look := by
  unfold nearest Nearer
  split
  · next h =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
      ← UInt64.toNat_inj] at h
    omega
  · next h =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
      ← UInt64.toNat_inj] at h
    omega

/-- The pending value after several looks within one interval, where `M` stays. -/
def waiting (mark pending : UInt64) (looks : List UInt64) : UInt64 :=
  looks.foldl (fun held look => nearest held look mark) pending

/-- **Of all looks within an interval the nearest to `M` stays pending**, and of two at the same distance the lower: the
pending value is one of them or the one that was there, and none of them is nearer. -/
theorem waiting_looks (mark pending : UInt64) (looks : List UInt64) :
    waiting mark pending looks ∈ pending :: looks ∧
      ∀ v ∈ pending :: looks, Nearer mark (waiting mark pending looks) v := by
  induction looks generalizing pending with
  | nil => exact ⟨List.Mem.head _, fun v member => by rw [List.mem_singleton.mp member]; exact .refl _ _⟩
  | cons look rest ih =>
    obtain ⟨among, least_⟩ := ih (nearest pending look mark)
    obtain ⟨old, new⟩ := nearest_least pending look mark
    have first := least_ _ (List.Mem.head _)
    refine ⟨?_, fun v member => ?_⟩
    · change waiting mark (nearest pending look mark) rest ∈ _
      rcases List.mem_cons.mp among with h | h
      · rw [h]
        rcases nearest_among pending look mark with k | k
        · rw [k]
          exact List.Mem.tail _ (List.Mem.head _)
        · rw [k]
          exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.tail _ h)
    · rcases List.mem_cons.mp member with rfl | member
      · exact first.trans old
      · rcases List.mem_cons.mp member with rfl | member
        · exact first.trans new
        · exact least_ v (List.Mem.tail _ member)

/-- The order of the looks does not matter. -/
theorem waiting_order (mark pending : UInt64) {looks others : List UInt64} (same : looks.Perm others) :
    waiting mark pending looks = waiting mark pending others := by
  have both := same.cons pending
  obtain ⟨in₁, least₁⟩ := waiting_looks mark pending looks
  obtain ⟨in₂, least₂⟩ := waiting_looks mark pending others
  exact (least₁ _ (both.mem_iff.mpr in₂)).antisymm (least₂ _ (both.mem_iff.mp in₁))

/-- The value of a sample: `M` if the pending value and the look lie on opposite sides of it, otherwise the nearer of the
two. So it is never further from `M` than either of them. -/
theorem value_is (s : State) (spot : UInt64) :
    ((s.pending.toNat < s.mark.toNat ∧ s.mark.toNat < spot.toNat ∨
        spot.toNat < s.mark.toNat ∧ s.mark.toNat < s.pending.toNat) → valueOf s spot = s.mark) ∧
      (distance (valueOf s spot) s.mark).toNat ≤ (distance s.pending s.mark).toNat ∧
      (distance (valueOf s spot) s.mark).toNat ≤ (distance spot s.mark).toNat := by
  have itself : (distance s.mark s.mark).toNat = 0 := by
    unfold distance
    rw [ite_eq_left (UInt64.le_refl _), UInt64.sub_self]
    rfl
  unfold valueOf closer
  split
  · exact ⟨fun _ => rfl, by omega, by omega⟩
  · next h =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt] at h
    refine ⟨fun sides => absurd ?_ h, ?_⟩
    · omega
    · split
      · next near =>
        rw [UInt64.lt_iff_toNat_lt] at near
        exact ⟨by omega, Nat.le_refl _⟩
      · next far =>
        rw [UInt64.lt_iff_toNat_lt] at far
        exact ⟨Nat.le_refl _, by omega⟩

/-! ### A look of the program -/

variable {op : UInt8} {n : Nat} {d : Attempt entry op (n + 1)} {x : Looked} {r : Price.Step} {most low high : UInt64}

/-- **The three kinds of a look.** The chain's slot is never behind the pending look.

* Silence: more than `gapSlots` slots since the pending look. The run starts again at 0, `M` stays, and this look is
  pending with its own slot and time.
* Rested by both clocks: a sample. This look is pending with its own slot and time.
* Neither: `M` and the run stay, and so do the pending look's slot and time, so that looks cannot push the end of the
  interval away. Only the pending value may change. -/
theorem look_is (h : LookCall d x r most low high) :
    (before d).pendingSlot ≤ d.c.slot ∧
    (Silence (before d) d.c.slot → runIn (after d) = 0 ∧ (after d).mark = (before d).mark ∧
      (after d).pending = x.spot ∧ (after d).pendingSlot = d.c.slot ∧ (after d).pendingTime = d.c.unixTimestamp) ∧
    (Rested (before d) d.c.slot d.c.unixTimestamp →
      (after d).pending = x.spot ∧ (after d).pendingSlot = d.c.slot ∧ (after d).pendingTime = d.c.unixTimestamp) ∧
    (¬ Silence (before d) d.c.slot → ¬ Rested (before d) d.c.slot d.c.unixTimestamp →
      runIn (after d) = runIn (before d) ∧ (after d).mark = (before d).mark ∧
      (after d).pending = nearest (before d).pending x.spot (before d).mark ∧
      (after d).pendingSlot = (before d).pendingSlot ∧ (after d).pendingTime = (before d).pendingTime) := by
  have past := h.sound.past
  have looks := h.looks
  have run : runIn (after d) = runAfter (before d) x.spot d.c.slot d.c.unixTimestamp most := by
    rw [h.state_after]
    exact (word_after looks).2.1
  have stale := stale_iff past
  have sample := sample_iff (time := d.c.unixTimestamp) past
  refine ⟨past, fun silence => ?_, fun rest => ?_, fun talk busy => ?_⟩
  · have ended := stale.mpr silence
    have none : sampleAt (before d) d.c.slot d.c.unixTimestamp = 0 := by
      unfold sampleAt
      rw [show (staleAt (before d) d.c.slot != 0) = true from bne_iff_ne.mpr ended]
      rfl
    have anew : ((staleAt (before d) d.c.slot ||| sampleAt (before d) d.c.slot d.c.unixTimestamp) != 0) = true := by
      rw [none, UInt64.or_zero]
      exact bne_iff_ne.mpr ended
    rw [run, h.state_after]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold runAfter
      rw [show (staleAt (before d) d.c.slot != 0) = true from bne_iff_ne.mpr ended]
      rfl
    · exact (looks.mark.trans (by rw [none]; rfl))
    · exact looks.pending.trans (by rw [anew]; rfl)
    · exact looks.pendingSlot.trans (by rw [anew]; rfl)
    · exact looks.pendingTime.trans (by rw [anew]; rfl)
  · have anew := or_ne_zero (a := staleAt (before d) d.c.slot) (sample.mpr rest)
    rw [h.state_after]
    exact ⟨looks.pending.trans (by rw [anew]; rfl), looks.pendingSlot.trans (by rw [anew]; rfl),
      looks.pendingTime.trans (by rw [anew]; rfl)⟩
  · have goes : staleAt (before d) d.c.slot = 0 := Decidable.byContradiction fun yes => talk (stale.mp yes)
    have none : sampleAt (before d) d.c.slot d.c.unixTimestamp = 0 :=
      Decidable.byContradiction fun yes => busy (sample.mp yes)
    rw [run, h.state_after]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold runAfter
      rw [goes, none]
      rfl
    · exact looks.mark.trans (by rw [none]; rfl)
    · exact looks.pending.trans (by rw [goes, none]; rfl)
    · exact looks.pendingSlot.trans (by rw [goes, none]; rfl)
    · exact looks.pendingTime.trans (by rw [goes, none]; rfl)

/-- The interval between two samples in a row is at least one slot: `Init` accepts no `restSlots` of 0, and none that
reaches `gapSlots`. `restSeconds` may be 0. -/
theorem interval_is_there (h : LookCall d x r most low high) :
    1 ≤ (low16 (before d).timing).toNat ∧ (low16 (before d).timing).toNat < (third16 (before d).timing).toNat :=
  ⟨(fit_of h.sound.params).rest, (fit_of h.sound.params).gap⟩

end PerpUpG0004.PriceSamples
