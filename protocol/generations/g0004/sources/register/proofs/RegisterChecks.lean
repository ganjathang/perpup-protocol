/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Two states, one for a first reservation and one for the graduation of the curve that holds a slot. The theorems below
  prove that each meets the hypotheses of RegisterRefines.lean together with a reachable model state. The `#guard` lines
  run the compiled Lean of the handlers on the same states, with the built-in system program, and both succeed: they are
  tests by evaluation, not proofs.
-/
import PerpUpG0004.RegisterRefines

namespace PerpUpG0004.RegisterChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Register PerpUpG0004.RegisterSteps
  PerpUpG0004.RegisterHandlers PerpUpG0004.RegisterCommit PerpUpG0004.RegisterRefines

def arr : UInt64 := 0x200002000
def data : UInt64 := 0x400030000
def prog : UInt64 := 0x400031000

/-- The account at position `i`. -/
def base (i : UInt64) : UInt64 := 0x400000000 + 0x3000 * i

def put (s : SvmState) : List (UInt64 × UInt64) → SvmState
  | [] => s
  | (p, v) :: r => put (s.writeU64 p v) r

abbrev Words := UInt64 × UInt64 × UInt64 × UInt64

def key (p : UInt64) (k : Words) : List (UInt64 × UInt64) := [(p, k.1), (p + 8, k.2.1), (p + 16, k.2.2.1), (p + 24, k.2.2.2)]

def programKey : Words := (0x1111, 0x2222, 0x3333, 0x4444)
def mintKey : Words := (0x9999, 1, 2, 3)

/- The addresses the programs derive for this program id and this mint at epoch 0. A wrong one makes a `#guard` fail. -/
def configKey : Words := (2698228593438987718, 1995266327714318353, 2997827443089923144, 18304611012882060674)
def curveKey : Words := (17705361423519587787, 11369353748476512046, 13021918049537798962, 7975126946171518014)
def slotKey : Words := (2505646504966813396, 7720578661972919592, 54447866699759217, 8910712339255806628)
def marketKey : Words := (1954822781723397054, 13142747415484549302, 4623733470769168578, 12347471852461985085)
def releaseKey : Words := (9636273382013865565, 6930370687824140623, 9693475076106012819, 8611181837494060293)

/- `curveKey` above is the address under the draft Curve. The handlers derive it under the Curve of the build, so
   their runs below take it from the same hash, computed here. -/
def curveHash : SolanaM Words := do
  let s ← stackAlloc 232
  storeU32 s 0 curveTag
  storeU8 s 4 255
  storeU16 s 6 0
  storeKeyWords (s + 8) CURVE_PROGRAM_0 CURVE_PROGRAM_1 CURVE_PROGRAM_2 CURVE_PROGRAM_3
  storeU64 s 40 0x446d6172676f7250
  storeU64 s 48 0x6441646576697265
  storeU32 s 56 0x73657264
  storeU8 s 60 0x73
  storeKeyWords (s + 64) 0x9999 1 2 3
  part (s + 96) 0 s 4
  part (s + 96) 1 (s + 64) 32
  part (s + 96) 2 (s + 6) 2
  part (s + 96) 3 (s + 4) 1
  part (s + 96) 4 (s + 8) 32
  part (s + 96) 5 (s + 40) 21
  let _ ← sysSha256 (s + 96) 6 (s + 192)
  return (← loadU64 (s + 192) 0, ← loadU64 (s + 192) 8, ← loadU64 (s + 192) 16, ← loadU64 (s + 192) 24)

/- The first word of a serialized account: the signer flag is byte 1, the writable flag byte 2. -/
def signer : UInt64 := 0x000100
def writable : UInt64 := 0x010000

/-- The account list, the program id, the mint in the data, the signing curve, the payer and the config with head
    version 1. -/
def common : List (UInt64 × UInt64) :=
  [(arr, base 0), (arr + 8, base 1), (arr + 16, base 2), (arr + 24, base 3), (arr + 32, base 4), (arr + 40, base 5),
    (arr + 48, base 6), (base 0, signer), (base 1, signer ||| writable), (base 1 + 72, 1000000000)] ++
  key prog programKey ++ key (data + 1) mintKey ++ key (base 0 + 8) curveKey ++ key (base 2 + 8) configKey ++
  key (base 2 + 40) programKey ++
  [(base 2 + 80, configSize), (base 2 + 88, configMagic), (base 2 + 96, 255), (base 2 + 176, 1), (base 2 + 208, 1)]

/-- Nothing in memory, the program running under the id the accounts name, and the built-in system program. -/
def empty : SvmState :=
  let z : SvmState := { mem := fun _ => 0, stackSp := 0x200001000 }
  { z with callerProgramId := (put z (key prog programKey)).readBytes prog 32 }

/-- The state of a first reservation: the accounts 3 and 5 do not exist, account 4 is the system program. The data asks
    for curve bump 255 and funds the slot. -/
def reserving : SvmState :=
  put empty (common ++ [(base 3, writable)] ++ key (base 3 + 8) slotKey ++ [(data + 33, 0xff0000), (data + 36, 2000000)])

/-- The state of a graduation: release 1 is activated, the slot of the mint names the signing curve, account 5 does not
    exist and account 6 is the system program. -/
def graduating : SvmState :=
  put empty (common ++ key (base 3 + 8) releaseKey ++ key (base 3 + 40) programKey ++
    [(base 3 + 80, releaseSize), (base 3 + 88, releaseMagic), (base 3 + 96, 1), (base 3 + 112, 0x2ff),
      (base 4, writable)] ++ key (base 4 + 8) slotKey ++ key (base 4 + 40) programKey ++
    [(base 4 + 80, slotSize), (base 4 + 88, slotMagic), (base 4 + 96, 0xfeff), (base 5, writable)] ++
    key (base 4 + 104) mintKey ++ key (base 4 + 136) curveKey ++ key (base 5 + 8) marketKey ++
    [(data + 33, 0xff0000), (data + 36, 1), (data + 212, 3000000)])

def theMint : RegisterModel.Mint := keyNat ⟨0x9999, 1, 2, 3⟩

def names : Names := { curveOf := fun _ => (theMint, 0), marketEpoch := fun _ => 0 }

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

theorem put_handler (s : SvmState) (l : List (UInt64 × UInt64)) : (put s l).cpiHandler = s.cpiHandler := by
  induction l generalizing s with
  | nil => rfl
  | cons w r ih => exact ih _

theorem reserving_list (i : UInt64) (l : i.toNat < 7) : reserving.readU64 (arr + 8 * i) = base i := by
  rcases index_cases l (Nat.le_refl _) with h | h | h | h | h | h | h <;> subst h <;> decide +kernel

theorem graduating_list (i : UInt64) (l : i.toNat < 7) : graduating.readU64 (arr + 8 * i) = base i := by
  rcases index_cases l (Nat.le_refl _) with h | h | h | h | h | h | h <;> subst h <;> decide +kernel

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
  exact put_blank (first := 0x400009058) (last := 0x4000090f8) rfl (by omega) (by omega) (by decide +kernel)

theorem graduating_blank5 : Blank graduating (base 5) 320 := by
  intro x a b
  have n : (base 5).toNat = 0x40000f000 := rfl
  exact put_blank (first := 0x40000f058) (last := 0x40000f198) rfl (by omega) (by omega) (by decide +kernel)

theorem acc_reserving (i : UInt64) (l : i.toNat < 7) : Acc reserving arr i = base i := reserving_list i l
theorem acc_graduating (i : UInt64) (l : i.toNat < 7) : Acc graduating arr i = base i := graduating_list i l

/-- The hypotheses of `reserveCurve_refines` for the first reservation of a mint. -/
theorem reservation_hypotheses :
    Given reserving arr data prog 6 44 ∧ 8192 ≤ reserving.stackSp.toNat ∧ Acc reserving arr 0 ≠ Acc reserving arr 3 ∧
      SystemLeaves reserving (Acc reserving arr 1) (Acc reserving arr 3) ∧ Absent reserving (Acc reserving arr 3) ∧
      ∃ σ, RegisterModel.Reachable σ ∧ ReserveAgrees names σ reserving arr data prog := by
  have a0 := acc_reserving 0 (by decide +kernel); have a1 := acc_reserving 1 (by decide +kernel); have a2 := acc_reserving 2 (by decide +kernel)
  have a3 := acc_reserving 3 (by decide +kernel); have a5 := acc_reserving 5 (by decide +kernel)
  refine ⟨entry reserving (by decide +kernel) reserving_list 6 44 (by decide +kernel) (by decide +kernel), by decide +kernel, by rw [a0, a3]; decide +kernel,
    systemLeaves_builtin (s := reserving) (put_handler _ _) _ _, by rw [a3]; unfold Absent; decide +kernel, ?_⟩
  obtain ⟨σ, run, head, free⟩ : ∃ σ, RegisterModel.run (RegisterModel.start 0 9 60) released = some σ ∧ σ.head = 1 ∧
      σ.slot theMint = none := ⟨_, rfl, by decide +kernel, rfl⟩
  refine ⟨σ, RegisterModel.run_reachable (.start 0 9 60) released run, ?_⟩
  have facts : σ.head = 1 ∧ σ.slot (mintOf reserving data) = none := by
    have m : mintOf reserving data = theMint := by decide +kernel
    rw [m]; exact ⟨head, free⟩
  have absent : ¬ IsRecord reserving (base 5) prog marketSize marketMagic := fun r => by
    have m : reserving.readU64 (base 5 + 88) ≠ marketMagic := by decide +kernel
    exact m r.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2, facts.1]; decide +kernel
  · rw [a2]; decide +kernel
  · rw [a3, facts.2]; unfold slotOf; exact (ite_eq_right (by decide +kernel)).symm
  · rw [a0]; decide +kernel
  · rw [a0]; decide +kernel
  · intro _; rw [a3]; exact reserving_blank3
  · rw [a5]; exact fun r => (absent r).elim
  · rw [a5]; exact fun r => (absent r).elim

/-- The hypotheses of `commitGraduation_refines` for the curve that holds the slot. -/
theorem graduation_hypotheses :
    Given graduating arr data prog 7 220 ∧ 8192 ≤ graduating.stackSp.toNat ∧
      SystemLeaves graduating (Acc graduating arr 1) (Acc graduating arr 5) ∧
      ∃ σ, RegisterModel.Reachable σ ∧ CommitAgrees names σ graduating arr data := by
  have a0 := acc_graduating 0 (by decide +kernel); have a2 := acc_graduating 2 (by decide +kernel); have a3 := acc_graduating 3 (by decide +kernel)
  have a4 := acc_graduating 4 (by decide +kernel); have a5 := acc_graduating 5 (by decide +kernel)
  refine ⟨entry graduating (by decide +kernel) graduating_list 7 220 (by decide +kernel) (by decide +kernel), by decide +kernel, systemLeaves_builtin (s := graduating) (put_handler _ _) _ _, ?_⟩
  obtain ⟨σ, run, head, holder, unmade, active⟩ : ∃ σ,
      RegisterModel.run (RegisterModel.start 0 9 60) (released ++ [.reserveCurve (theMint, 0) theMint 0 0]) = some σ ∧
        σ.head = 1 ∧ σ.slot theMint = some ⟨0, some (theMint, 0), none, 0, 0⟩ ∧ σ.market theMint 0 = none ∧
        (σ.release 1).map (·.status) = some .activated := ⟨_, rfl, by decide +kernel, rfl, rfl, rfl⟩
  refine ⟨σ, RegisterModel.run_reachable (.start 0 9 60) _ run, ?_⟩
  have facts : σ.head = 1 ∧ σ.slot theMint = some ⟨0, some (theMint, 0), none, 0, 0⟩ ∧ σ.market theMint 0 = none ∧
      (σ.release 1).map (·.status) = some .activated := ⟨head, holder, unmade, active⟩
  have m : mintOf graduating data = theMint := by decide +kernel
  have e : (graduating.readU16 (data + 33)).toNat = 0 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2, facts.1]; decide +kernel
  · rw [a2]; decide +kernel
  · have holds : slotOf names graduating (base 4) = some ⟨0, some (theMint, 0), none, 0, 0⟩ := by
      have magic : graduating.readU64 (base 4 + 88) = slotMagic := by decide +kernel
      have last : (graduating.readU16 (base 4 + 98)).toNat = 0 := by decide +kernel
      have held : readPubkey graduating (base 4 + 136) ≠ Pubkey.zero := by decide +kernel
      have recorded : readPubkey graduating (base 4 + 168) = Pubkey.zero := by decide +kernel
      have sequence : (graduating.readU64 (base 4 + 232)).toNat = 0 := by decide +kernel
      have count : (graduating.readU32 (base 4 + 100)).toNat = 0 := by decide +kernel
      unfold slotOf RegisterRefines.entry
      rw [ite_eq_left magic, last, ite_eq_right held, ite_eq_left recorded, sequence, count]
      rfl
    rw [m, a4, facts.2.1, holds]
  · intro _
    have q : (graduating.readU64 (Acc graduating arr 3 + 96)).toNat = 1 := by rw [a3]; decide +kernel
    rw [q]
    exact Option.map_eq_some_iff.mp facts.2.2.2
  · rw [m, e, a5, facts.2.2.1]; unfold marketOf; exact (ite_eq_right (by decide +kernel)).symm
  · rw [a0, m, e]; rfl
  · rw [a0]; decide +kernel
  · rw [e]; rfl
  · rw [a5]; decide +kernel
  · intro _; rw [a5]; exact graduating_blank5

/-! ### The handlers succeed on these states -/

def after (r : SvmStep Unit) (check : SvmState → Bool) : Bool :=
  match r with
  | .ok _ t => check t
  | .err _ _ => false

def builtCurve : Words :=
  match curveHash empty with
  | .ok k _ => k
  | .err _ _ => (0, 0, 0, 0)

def reservingHere : SvmState := put reserving (key (base 0 + 8) builtCurve)
def graduatingHere : SvmState := put graduating (key (base 0 + 8) builtCurve ++ key (base 4 + 136) builtCurve)

/- The reservation creates the slot: the payer pays, the slot gets its magic and the signing curve. -/
#guard after (reserveCurve arr data prog reservingHere) fun t =>
  t.readU64 (base 3 + 88) == slotMagic && decide (readPubkey t (base 3 + 136) = readPubkey reservingHere (base 0 + 8)) &&
    t.readU64 (base 3 + 72) == 2000000 && t.readU64 (base 3 + 80) == slotSize && t.readU64 (base 1 + 72) == 998000000

/- The graduation creates the market record and frees the slot. -/
#guard after (commitGraduation arr data prog graduatingHere) fun t =>
  t.readU64 (base 5 + 88) == marketMagic && decide (readPubkey t (base 4 + 136) = Pubkey.zero) &&
    t.readU32 (base 4 + 100) == 1 && t.readU64 (base 5 + 72) == 3000000 && t.readU64 (base 5 + 80) == marketSize

end PerpUpG0004.RegisterChecks
