/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The hypotheses of RegisterRefines.lean can be met together: the input layout, the runtime rule about the system program,
  a reachable model state and its agreement with the accounts, for a first reservation and for the graduation of the curve
  that holds a slot. That the two handlers succeed is executed by the simulator cases in `harness/tests/register`, not
  here.
-/
import PerpUpG0003.RegisterRefines

namespace PerpUpG0003.RegisterChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0003.Register PerpUpG0003.RegisterSteps
  PerpUpG0003.RegisterHandlers PerpUpG0003.RegisterCommit PerpUpG0003.RegisterRefines

def arr : UInt64 := 0x200002000
def data : UInt64 := 0x400030000
def prog : UInt64 := 0x400031000

/-- The account at position `i`. -/
def base (i : UInt64) : UInt64 := 0x400000000 + 0x3000 * i

def put (s : SvmState) : List (UInt64 × UInt64) → SvmState
  | [] => s
  | (p, v) :: r => put (s.writeU64 p v) r

/-- The account list, the config with head version 1, the key of the signing curve and of account 5. -/
def common : List (UInt64 × UInt64) :=
  [(arr, base 0), (arr + 8, base 1), (arr + 16, base 2), (arr + 24, base 3), (arr + 32, base 4), (arr + 40, base 5), (arr + 48, base 6),
   (base 0 + 8, 1), (base 2 + 176, 1), (base 2 + 208, 1), (base 5 + 8, 2)]

/-- The state of a first reservation: the accounts 3 and 5 do not exist. -/
def reserving : SvmState :=
  put { mem := fun _ => 0, stackSp := 0x200001000, cpiHandler := fun m _ => (0, m) } common

/-- The state of a graduation: release 1 is activated, and the slot of the mint names the signing curve. -/
def graduating : SvmState :=
  put reserving [(base 3 + 96, 1), (base 3 + 112, 0x200), (base 4 + 88, slotMagic), (base 4 + 136, 1), (data + 36, 1)]

def names : Names := { curveOf := fun _ => (0, 0), marketEpoch := fun _ => 0 }

def released : List RegisterModel.Instr := [.proposeRelease 9 0, .wait 60, .activateRelease 9 1]

theorem index_cases {i : UInt64} {n : Nat} (l : i.toNat < n) (h : n ≤ 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  have c : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 := by omega
  have back (k : UInt64) (e : i.toNat = k.toNat) : i = k := UInt64.toNat_inj.mp e
  rcases c with c | c | c | c | c | c | c
  · exact Or.inl (back 0 c)
  · exact Or.inr (Or.inl (back 1 c))
  · exact Or.inr (Or.inr (Or.inl (back 2 c)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (back 3 c))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (back 4 c)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (back 5 c))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (back 6 c))))))

theorem base_at {i : UInt64} (l : i.toNat < 7) : (base i).toNat = 0x400000000 + 0x3000 * i.toNat := by
  rcases index_cases l (Nat.le_refl _) with h | h | h | h | h | h | h <;> subst h <;> rfl

/-- The entry conditions, from the account list the state holds. -/
theorem entry (s : SvmState) (sp : s.stackSp.toNat = 0x200001000) (list : ∀ i : UInt64, i.toNat < 7 → s.readU64 (arr + 8 * i) = base i)
    (n len : Nat) (hn : n ≤ 7) (hl : len ≤ 220) : Given s arr data prog n len := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a : arr.toNat = 0x200002000 := rfl
  have d : data.toNat = 0x400030000 := rfl
  have p : prog.toNat = 0x400031000 := rfl
  have at' (i : UInt64) (l : i.toNat < n) : s.readU64 (arr + 8 * i) = base i := list i (by omega)
  have out (q : UInt64) (k : Nat) (above : 0x400030000 ≤ q.toNat) (small : q.toNat + k < 2 ^ 63) : Outside s arr n q k := by
    refine ⟨by omega, small, fun i l x c _ hit => ?_⟩
    have b := base_at (i := i) (by omega)
    have e : Acc s arr i = base i := at' i l
    rw [e] at hit
    simp only [extent] at hit
    omega
  refine ⟨⟨by omega, by omega, fun i l => ?_, fun i j li lj => ?_⟩, by omega, out data len (by omega) (by omega), out prog 32 (by omega) (by omega)⟩
  · rw [at' i l]
    have b := base_at (i := i) (by omega)
    unfold Account; omega
  · rw [at' i li, at' j lj]
    have bi := base_at (i := i) (by omega)
    have bj := base_at (i := j) (by omega)
    by_cases h : i = j
    · exact Or.inl (by rw [h])
    · have ne : i.toNat ≠ j.toNat := fun c => h (UInt64.toNat_inj.mp c)
      exact Or.inr (by simp only [extent]; omega)

theorem reserving_list (i : UInt64) (l : i.toNat < 7) : reserving.readU64 (arr + 8 * i) = base i := by
  rcases index_cases l (Nat.le_refl _) with h | h | h | h | h | h | h <;> subst h <;> decide

theorem graduating_list (i : UInt64) (l : i.toNat < 7) : graduating.readU64 (arr + 8 * i) = base i := by
  rcases index_cases l (Nat.le_refl _) with h | h | h | h | h | h | h <;> subst h <;> decide

/-- Writes that stay outside `[first, last)` leave a byte of it as it was. -/
theorem put_blank {s : SvmState} {l : List (UInt64 × UInt64)} {x : UInt64} {first last : Nat} (z : s.mem x = 0)
    (low : first ≤ x.toNat) (high : x.toNat < last)
    (away : ∀ w ∈ l, w.1.toNat + 8 < 2 ^ 64 ∧ (w.1.toNat + 8 ≤ first ∨ last ≤ w.1.toNat)) : (put s l).mem x = 0 := by
  induction l generalizing s with
  | nil => exact z
  | cons w r ih =>
    obtain ⟨p, v⟩ := w
    have a := away (p, v) List.mem_cons_self
    refine ih ?_ (fun w h => away w (List.mem_cons_of_mem _ h))
    refine ((wrote64 s (p := p) (v := v) a.1).mem x ?_).trans z
    rcases a.2 with c | c
    · exact Or.inr (by simp only at c ⊢; omega)
    · exact Or.inl (by simp only at c ⊢; omega)

theorem reserving_blank3 : Blank reserving (base 3) 160 := by
  intro x a b
  have n : (base 3).toNat = 0x400009000 := rfl
  exact put_blank (first := 0x400009058) (last := 0x4000090f8) rfl (by omega) (by omega) (by decide)

theorem reserving_blank5 : Blank reserving (base 5) 320 := by
  intro x a b
  have n : (base 5).toNat = 0x40000f000 := rfl
  exact put_blank (first := 0x40000f058) (last := 0x40000f198) rfl (by omega) (by omega) (by decide)

theorem acc_reserving (i : UInt64) (l : i.toNat < 7) : Acc reserving arr i = base i := reserving_list i l
theorem acc_graduating (i : UInt64) (l : i.toNat < 7) : Acc graduating arr i = base i := graduating_list i l

/-- The hypotheses of `reserveCurve_refines` for the first reservation of a mint. -/
theorem reservation_hypotheses :
    Given reserving arr data prog 6 44 ∧ 8192 ≤ reserving.stackSp.toNat ∧ Acc reserving arr 0 ≠ Acc reserving arr 3 ∧
      SystemLeaves reserving (Acc reserving arr 1) (Acc reserving arr 3) ∧ Absent reserving (Acc reserving arr 3) ∧
      ∃ σ, RegisterModel.Reachable σ ∧ ReserveAgrees names σ reserving arr data prog := by
  have a0 := acc_reserving 0 (by decide); have a1 := acc_reserving 1 (by decide); have a2 := acc_reserving 2 (by decide)
  have a3 := acc_reserving 3 (by decide); have a5 := acc_reserving 5 (by decide)
  refine ⟨entry _ rfl reserving_list 6 44 (by decide) (by decide), by decide, by rw [a0, a3]; decide,
    systemLeaves_of_idle (fun _ _ => rfl) _ _, by rw [a3]; unfold Absent; decide, ?_⟩
  obtain ⟨σ, run, head, free⟩ : ∃ σ, RegisterModel.run (RegisterModel.start 0 9 60) released = some σ ∧ σ.head = 1 ∧
      σ.slot 0 = none := ⟨_, rfl, by decide, rfl⟩
  refine ⟨σ, RegisterModel.run_reachable (.start 0 9 60) released run, ?_⟩
  have facts : σ.head = 1 ∧ σ.slot (mintOf reserving data) = none := by
    have m : mintOf reserving data = 0 := by decide
    rw [m]; exact ⟨head, free⟩
  have absent : ¬ IsRecord reserving (base 5) prog marketSize marketMagic := fun r => by
    have m : reserving.readU64 (base 5 + 88) ≠ marketMagic := by decide
    exact m r.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2, facts.1]; decide
  · rw [a2]; decide
  · rw [a3, facts.2]; unfold slotOf; exact (ite_eq_right (by decide)).symm
  · rw [a0]; decide
  · rw [a0]; decide
  · intro _; rw [a3]; exact reserving_blank3
  · rw [a5]; exact fun r => (absent r).elim
  · rw [a5]; exact fun r => (absent r).elim

/-- The hypotheses of `commitGraduation_refines` for the curve that holds the slot. -/
theorem graduation_hypotheses :
    Given graduating arr data prog 7 220 ∧ 8192 ≤ graduating.stackSp.toNat ∧
      SystemLeaves graduating (Acc graduating arr 1) (Acc graduating arr 5) ∧
      ∃ σ, RegisterModel.Reachable σ ∧ CommitAgrees names σ graduating arr data := by
  have a0 := acc_graduating 0 (by decide); have a2 := acc_graduating 2 (by decide); have a3 := acc_graduating 3 (by decide)
  have a4 := acc_graduating 4 (by decide); have a5 := acc_graduating 5 (by decide)
  refine ⟨entry _ rfl graduating_list 7 220 (by decide) (by decide), by decide, systemLeaves_of_idle (fun _ _ => rfl) _ _, ?_⟩
  obtain ⟨σ, run, head, holder, unmade, active⟩ : ∃ σ,
      RegisterModel.run (RegisterModel.start 0 9 60) (released ++ [.reserveCurve (0, 0) 0 0 0]) = some σ ∧ σ.head = 1 ∧
        σ.slot 0 = some ⟨0, some (0, 0), none, none, 0, 0⟩ ∧ σ.market 0 0 = none ∧
        (σ.release 1).map (·.status) = some .activated := ⟨_, rfl, by decide, rfl, rfl, rfl⟩
  refine ⟨σ, RegisterModel.run_reachable (.start 0 9 60) _ run, ?_⟩
  have facts : σ.head = 1 ∧ σ.slot 0 = some ⟨0, some (0, 0), none, none, 0, 0⟩ ∧ σ.market 0 0 = none ∧
      (σ.release 1).map (·.status) = some .activated := ⟨head, holder, unmade, active⟩
  have m : mintOf graduating data = 0 := by decide
  have e : (graduating.readU16 (data + 33)).toNat = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2, facts.1]; decide
  · rw [a2]; decide
  · have holds : slotOf names graduating (base 4) = some ⟨0, some (0, 0), none, none, 0, 0⟩ := by
      have magic : graduating.readU64 (base 4 + 88) = slotMagic := by decide
      have last : (graduating.readU16 (base 4 + 98)).toNat = 0 := by decide
      have held : readPubkey graduating (base 4 + 136) ≠ Pubkey.zero := by decide
      have recorded : readPubkey graduating (base 4 + 168) = Pubkey.zero := by decide
      have suggested : readPubkey graduating (base 4 + 200) = Pubkey.zero := by decide
      have sequence : (graduating.readU64 (base 4 + 232)).toNat = 0 := by decide
      have count : (graduating.readU32 (base 4 + 100)).toNat = 0 := by decide
      unfold slotOf RegisterRefines.entry
      rw [ite_eq_left magic, last, ite_eq_right held, ite_eq_left recorded, ite_eq_left suggested, sequence, count]
      rfl
    rw [m, a4, facts.2.1, holds]
  · intro _
    have q : (graduating.readU64 (Acc graduating arr 3 + 96)).toNat = 1 := by rw [a3]; decide
    rw [q]
    exact Option.map_eq_some_iff.mp facts.2.2.2
  · rw [m, e, a5, facts.2.2.1]; unfold marketOf; exact (ite_eq_right (by decide)).symm
  · rw [a0, m, e]; rfl
  · rw [a0]; decide
  · rw [e]; rfl
  · rw [a5]; decide
  · intro _ x a b
    rw [a5] at a b
    have n : (base 5).toNat = 0x40000f000 := rfl
    exact put_blank (s := reserving) (first := 0x40000f058) (last := 0x40000f198) (reserving_blank5 x a b) (by omega) (by omega)
      (by decide)

end PerpUpG0003.RegisterChecks
