/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The statements about the Register's functions, joined to its entry point: what the entry point hands over meets the premises
  about where the accounts, the data and the program's id lie. What a statement assumes of the System program stays a premise.
-/
import PerpUpG0004.LoaderRegister
import PerpUpG0004.RegisterCommit
import PerpUpG0004.RegisterEmptied

set_option autoImplicit false

namespace PerpUpG0004.Loader.Register

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment
open PerpUpG0004.Loader PerpUpG0004.Register PerpUpG0004.RegisterSteps
open PerpUpG0004.RegisterHandlers (Acc Outside)

variable {x : Instr}

/-- **The premise of the statements about the Register's functions.** What the entry point hands to a function is laid out as
    `RegisterHandlers.Given` asks, with far more than 8,192 bytes of stack. -/
theorem premises (b : x.Small) {s : SvmState} {arr alias : UInt64} {n size : Nat} (g : Given x s arr n size alias) :
    RegisterHandlers.Given s arr x.dataAt x.programAt n size ∧ 8192 ≤ s.stackSp.toNat := by
  have deep := g.handed.deep
  have low := g.handed.low
  have high := g.handed.high
  have top : TOP = 0x300000000 := rfl
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨d1, d2, d3⟩ := data_place b
  have len := g.size
  have before (i : UInt64) (l : i.toNat < n) : (Acc s arr i).toNat + extent ≤ x.dataAt.toNat := by
    have q : (Acc s arr i).toNat + 88 + CallFrame.roomOf s (Acc s arr i) ≤ x.dataAt.toNat := g.handed.before_data b i l
    have big : 10240 ≤ CallFrame.roomOf s (Acc s arr i) := Nat.le_add_left _ _
    have e : extent = 10328 := rfl
    omega
  have out (p : UInt64) (m : Nat) (a : x.dataAt.toNat ≤ p.toNat) (z : p.toNat + m < 2 ^ 63) : Outside s arr n p m :=
    ⟨by omega, z, fun i l y y1 _ => by have := before i l; omega⟩
  exact ⟨⟨g.handed.input b, by omega, out _ _ (Nat.le_refl _) (by omega), out _ _ (by omega) (by omega)⟩, by omega⟩

/-- **The Register's accepted instructions, from the loader's state.** If the entry point accepts an instruction whose input is
    `Small`, the run was the one of a function of `Served`. It got the instruction's `n` accounts, laid out as `Laid` and as
    `RegisterHandlers.Given` ask, and `size` bytes of data. -/
theorem accepted_given (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) :
    Served x (.ok () t) ∧ ∃ s arr n size alias, Given x s arr n size alias ∧ Laid x s arr n ∧
      RegisterHandlers.Given s arr x.dataAt x.programAt n size ∧ 8192 ≤ s.stackSp.toNat := by
  rcases from_loader b with r | r
  · exact absurd h (r () t)
  refine ⟨h ▸ r, ?_⟩
  generalize entrypoint ACC_MEM_LO x.state = run at r
  cases r <;> exact ⟨_, _, _, _, _, by assumption, (by assumption : Given _ _ _ _ _ _).handed.laid b (by decide)
    (by assumption : Given _ _ _ _ _ _).all, premises b (by assumption)⟩

/-- **An accepted `ReserveCurve`, from the loader's state.** The run was the one of `reserveCurve`, with the six accounts that the
    instruction names; its premises hold, but for the rule about the System program, which is needed if the slot account does not
    exist yet; and with this rule the run has checked and written what `Reserved` says. -/
theorem reserve_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 8) : ∃ s arr, Given x s arr 6 44 aliasNoLastMarket ∧
      reserveCurve arr x.dataAt x.programAt s = .ok u t ∧ Acc s arr 0 ≠ Acc s arr 3 ∧
      ((Absent s (Acc s arr 3) → SystemLeaves s (Acc s arr 1) (Acc s arr 3)) →
        RegisterHandlers.Reserved s t arr x.dataAt x.programAt) := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @reserveCurve s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    have apart : Acc s arr 0 ≠ Acc s arr 3 := fun q =>
      g.permitted.keys (i := 3) (j := 0) (by decide) (by decide) (by decide) (by decide)
        ((g.handed.same_iff b 0 3 (by decide) (by decide)).mp q).symm
    exact ⟨s, arr, g, h, apart, RegisterHandlers.reserveCurve_writes h e deep apart⟩
  | _ o => rw [op] at o; exact absurd o (by decide)

/-- **An accepted `CommitGraduation`, from the loader's state**, in the same way: the run was the one of `commitGraduation`, with
    seven different accounts, and with the rule about the System program it has checked and written what `Committed` says. -/
theorem commit_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 9) : ∃ s arr, Given x s arr 7 220 noAlias ∧
      commitGraduation arr x.dataAt x.programAt s = .ok u t ∧
      (SystemLeaves s (Acc s arr 1) (Acc s arr 5) → RegisterCommit.Committed s t arr x.dataAt x.programAt) := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @commitGraduation s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    exact ⟨s, arr, g, h, RegisterCommit.commitGraduation_writes h e deep⟩
  | _ o => rw [op] at o; exact absurd o (by decide)

/-- **An accepted `MarkEmptied`, from the loader's state.** The market record, account 1, names release, market, pool and share
    mint by the keys that the instruction gives at the positions 3 to 6, account 2 has the key that the release names as its
    Verifier, and the Register's call of this program with exactly these accounts succeeded before the flag was written. -/
theorem emptied_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 13) : ∃ s arr, Given x s arr 7 1 noAlias ∧ markEmptied arr x.programAt s = .ok u t ∧
      (x.key 3 = readPubkey s (Acc s arr 1 + 88 + Mkt.release) ∧ s.readU8 (Acc s arr 3 + 88 + Rel.status) = statusActivated ∧
        x.key 2 = readPubkey s (Acc s arr 3 + 88 + Rel.verifier) ∧ x.key 4 = readPubkey s (Acc s arr 1 + 88 + Mkt.market) ∧
        x.key 5 = readPubkey s (Acc s arr 1 + 88 + Mkt.pool) ∧ x.key 6 = readPubkey s (Acc s arr 1 + 88 + Mkt.shareMint)) ∧
      ∃ buf v w z, sysInvokeSignedC buf (buf + 184) 4 0 0 v = .ok 0 w ∧
        RegisterEmptied.Asked v buf (Acc s arr 2) (Acc s arr 3) (Acc s arr 4) (Acc s arr 5) (Acc s arr 6) ∧
        storeU8 (Acc s arr 1 + 88) Mkt.emptied 1 w = .ok () z := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @markEmptied s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    obtain ⟨⟨k3, act, k2, k4, k5, k6⟩, call⟩ := RegisterEmptied.mark_asks h e.input (by omega)
    have key (i : UInt64) (l : i.toNat < 7) : x.key i.toNat = readPubkey s (Acc s arr i + 8) := (g.handed.shows b i l).key.symm
    exact ⟨s, arr, g, h, ⟨(key 3 (by decide)).trans k3, act, (key 2 (by decide)).trans k2, (key 4 (by decide)).trans k4,
      (key 5 (by decide)).trans k5, (key 6 (by decide)).trans k6⟩, call⟩
  | _ o => rw [op] at o; exact absurd o (by decide)

end PerpUpG0004.Loader.Register
