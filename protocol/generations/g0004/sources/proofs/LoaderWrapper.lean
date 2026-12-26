/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The Wrapper from the loader's state: its dispatch by the first byte of the instruction data, and what its two walks over the
  accounts accept, `collect` for lists without a repeated account and `collectPaired` for lists with permitted pairs.
-/
import PerpUpG0004.LoaderEntry
import PerpUpG0004.Wrapper.Program

set_option autoImplicit false

namespace PerpUpG0004.Loader.Wrapper

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Wrapper

variable {x : Instr}

/-! ### The dispatch -/

/-- What the Wrapper runs for each first byte of the instruction data. -/
def dispatch (input : UInt64) (op : UInt8) : SolanaM Unit :=
  if op == 1 then runIdentity input
  else if op == 6 then runGraduate input
  else if op == 24 then runReserveMarket input
  else runLp input op.toUInt64

/-- **The Wrapper's dispatch.** From the state that the loader makes, a run of the entry point is refused, or the instruction
    has data and the run is the one of the function that `dispatch` names for its first byte. That function gets five words on
    the stack: the number of accounts, the first account, the data, its length and the program's id. -/
theorem dispatched (b : x.Small) : Refused (entrypoint ACC_MEM_LO x.state) ∨ ∃ input s, Block x s input 40 ∧ 1 ≤ x.data.size ∧
    entrypoint ACC_MEM_LO x.state = dispatch input (byteArrayRead x.data 0) s := opened b errMalformed dispatch

/-! ### The walk without a repeated account -/

theorem collect_loop (b : x.Small) {cur arr i count : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collectLoop cur arr i count s = .ok u t) (one : 1 ≤ i.toNat) (le : i.toNat ≤ count.toNat)
    (at_ : cur = x.slot (i.toNat - 1)) (few : count.toNat ≤ x.metas.length) (room : arr.toNat + 8 * count.toNat ≤ TOP)
    (H : Handed x s arr i.toNat used) (d : Different x i.toNat) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧
      Different x count.toNat := by
  rw [collectLoop] at h
  split at h
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    obtain ⟨next, _, h1, h⟩ := bind_ok.mp h
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [at_, step, Nat.sub_add_cancel one] at h1
    cases h1
    obtain ⟨m, _, h2, h⟩ := bind_ok.mp h
    cases h2
    obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
    obtain ⟨c, e3⟩ := require_ok.mp h3
    rw [e3] at h
    obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
    rw [store64_ok.mp h4] at h
    have f : x.First i.toNat := by
      rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨-, f⟩ | ⟨n, -⟩
      · exact f
      · exact absurd (eq_of_beq c) n
    have p := place l' room
    have ix := step_index l' (Nat.le_trans few b.few)
    obtain ⟨H', w⟩ := H.push (v := x.slot i.toNat) (by omega) (by omega) p ⟨_, Nat.le_refl _, rfl, f, rfl⟩
    obtain ⟨w', r⟩ := collect_loop b h (by omega) (by omega) (by rw [ix]; rfl) few room (ix ▸ H') (ix ▸ d.next f)
    exact ⟨(w.wide (by omega) (by omega)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩
  · rename_i l
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    have e : i.toNat = count.toNat := by have : ¬ i.toNat < count.toNat := fun q => l (UInt64.lt_iff_toNat_lt.mpr q); omega
    exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, e ▸ H, e ▸ d⟩
termination_by (count - i).toNat
decreasing_by exact loop_step (by assumption)

/-- **The Wrapper's `collect`.** An accepted walk over `count` accounts of the instruction leaves the list of these accounts at
    `arr`, writes nothing else, and has found `count` different accounts. -/
theorem collected (b : x.Small) {arr count : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collect (x.slot 0) arr count s = .ok u t) (one : 1 ≤ count.toNat) (few : count.toNat ≤ x.metas.length)
    (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr 0 used) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧ Different x count.toNat := by
  unfold collect at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [store64_ok.mp h1] at h
  obtain ⟨H1, w⟩ := H.start (by omega) (by omega)
  obtain ⟨w', r⟩ := collect_loop b h (Nat.le_refl _) one before_one few room H1 different_one
  exact ⟨(w.wide (Nat.le_refl _) (Nat.add_le_add_left (Nat.mul_le_mul_left 8 one) _)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩

/-! ### The walk with permitted pairs -/

/-- Each of the first `n` positions names an account that no earlier one names, or the pair in `aliases` allows it to repeat
    the position `twin aliases i`, and it names the key of that one. -/
def Paired (x : Instr) (aliases : UInt64) (n : Nat) : Prop := ∀ i : UInt64, i.toNat < n → x.First i.toNat ∨
  ((twin aliases i).toNat < i.toNat ∧ x.First (twin aliases i).toNat ∧ x.key (twin aliases i).toNat = x.key i.toNat)

theorem masked (a : UInt64) : a &&& 0xf &&& 0xf = a &&& 0xf := by rw [UInt64.and_assoc]; rfl

theorem twin_small {aliases i : UInt64} (h : twin aliases i ≠ 0xff) : twin aliases i &&& 0xf = twin aliases i := by
  unfold twin at h ⊢
  split
  · exact masked _
  · split
    · exact masked _
    · rename_i h1 h2; simp [h1, h2] at h

theorem paired_loop (b : x.Small) {cur arr i count aliases : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collectPairedLoop cur arr i count aliases s = .ok u t) (one : 1 ≤ i.toNat) (le : i.toNat ≤ count.toNat)
    (at_ : cur = x.slot (i.toNat - 1)) (few : count.toNat ≤ x.metas.length) (room : arr.toNat + 8 * count.toNat ≤ TOP)
    (H : Handed x s arr i.toNat used) (d : Paired x aliases i.toNat) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧ Paired x aliases count.toNat := by
  rw [collectPairedLoop] at h
  split at h
  · rename_i l
    have l' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp l
    obtain ⟨next, _, h1, h⟩ := bind_ok.mp h
    have step := H.keeps.next b (i := i.toNat - 1) (by omega)
    rw [at_, step, Nat.sub_add_cancel one] at h1
    cases h1
    obtain ⟨m, _, h2, h⟩ := bind_ok.mp h
    cases h2
    have p := place l' room
    have ix := step_index l' (Nat.le_trans few b.few)
    have grow (q : x.First i.toNat ∨ ((twin aliases i).toNat < i.toNat ∧ x.First (twin aliases i).toNat ∧
        x.key (twin aliases i).toNat = x.key i.toNat)) : Paired x aliases (i + 1).toNat := fun j lj => by
      rcases Nat.lt_or_ge j.toNat i.toNat with lt | ge
      · exact d j lt
      · rw [show j = i from UInt64.toNat_inj.mp (by omega)]; exact q
    split at h
    · rename_i c
      obtain ⟨_, _, h4, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h4] at h
      have f : x.First i.toNat := by
        rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨-, f⟩ | ⟨n, -⟩
        · exact f
        · exact absurd (eq_of_beq c) n
      obtain ⟨H', w⟩ := H.push (v := x.slot i.toNat) (by omega) (by omega) p ⟨_, Nat.le_refl _, rfl, f, rfl⟩
      obtain ⟨w', r⟩ := paired_loop b h (by omega) (by omega) (by rw [ix]; rfl) few room (ix ▸ H') (grow (.inl f))
      exact ⟨(w.wide (by omega) (by omega)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩
    · rename_i c
      dsimp only at h
      obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
      obtain ⟨e, e3⟩ := require_ok.mp h3
      rw [e3] at h
      obtain ⟨v, _, h4, h⟩ := bind_ok.mp h
      obtain ⟨ev, e4⟩ := load64_ok.mp h4
      rw [e4] at h
      obtain ⟨_, _, h5, h⟩ := bind_ok.mp h
      rw [store64_ok.mp h5] at h
      obtain ⟨j, lj, mj, fj, kj⟩ : ∃ j < i.toNat, _ := by
        rcases H.keeps.mark b (i := i.toNat) (by omega) with ⟨m, -⟩ | ⟨-, q⟩
        · exact absurd (beq_iff_eq.mpr m) c
        · exact q
      have few' := b.few
      have tw : (twin aliases i).toNat = j := by
        rw [← eq_of_beq e, mj, UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have ne : twin aliases i ≠ 0xff := fun q => by
        have := congrArg UInt64.toNat q
        rw [tw] at this
        have : (0xff : UInt64).toNat = 255 := rfl
        omega
      rw [twin_small ne] at ev
      obtain ⟨j', -, ej, fj', kj'⟩ := H.list (twin aliases i) (by omega)
      rw [tw] at kj'
      have entry : ∃ q ≤ i.toNat, v = x.slot q ∧ x.First q ∧ x.key q = x.key i.toNat :=
        ⟨j, Nat.le_of_lt lj, by rw [ev, ej, first_same fj' fj kj'], fj, kj⟩
      obtain ⟨H', w⟩ := H.push (by omega) (by omega) p entry
      obtain ⟨w', r⟩ := paired_loop b h (by omega) (by omega) (by rw [ix]; rfl) few room (ix ▸ H')
        (grow (.inr ⟨by omega, by rw [tw]; exact fj, by rw [tw]; exact kj⟩))
      exact ⟨(w.wide (by omega) (by omega)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩
  · rename_i l
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    have e : i.toNat = count.toNat := by have : ¬ i.toNat < count.toNat := fun q => l (UInt64.lt_iff_toNat_lt.mpr q); omega
    exact ⟨⟨fun _ _ => rfl, rfl, rfl⟩, e ▸ H, e ▸ d⟩
termination_by (count - i).toNat
decreasing_by all_goals exact loop_step (by assumption)

/-- **The Wrapper's `collectPaired`.** An accepted walk leaves the list of the instruction's accounts at `arr` and writes nothing
    else. An account is repeated only at a position for which `aliases` names a pair, and only from the other position of it. -/
theorem collected_paired (b : x.Small) {arr count aliases : UInt64} {used : Nat} {u : Unit} {s t : SvmState}
    (h : collectPaired (x.slot 0) arr count aliases s = .ok u t) (one : 1 ≤ count.toNat) (few : count.toNat ≤ x.metas.length)
    (room : arr.toNat + 8 * count.toNat ≤ TOP) (H : Handed x s arr 0 used) :
    Wrote arr.toNat (8 * count.toNat) s t ∧ Handed x t arr count.toNat used ∧ Paired x aliases count.toNat := by
  unfold collectPaired at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  rw [store64_ok.mp h1] at h
  obtain ⟨H1, w⟩ := H.start (by omega) (by omega)
  obtain ⟨w', r⟩ := paired_loop b h (Nat.le_refl _) one before_one few room H1 fun q l => .inl (different_one _ l)
  exact ⟨(w.wide (Nat.le_refl _) (Nat.add_le_add_left (Nat.mul_le_mul_left 8 one) _)).trans w' (Nat.le_refl _) (Nat.le_refl _), r⟩

end PerpUpG0004.Loader.Wrapper
