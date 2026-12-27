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

/-- The number of components that a `ProposeRelease` names. -/
def components (x : Instr) : UInt64 := (byteArrayRead x.data Prop5.count.toNat).toUInt64

/-- The function of each operation, by the first byte of the data, with the data and the program's id of the instruction. -/
def functionOf (x : Instr) (arr : UInt64) : SolanaM Unit :=
  match byteArrayRead x.data 0 with
  | 0 => initializeConfig arr x.dataAt x.programAt
  | 1 => setParams arr x.dataAt x.programAt
  | 2 => proposeOperator arr x.dataAt x.programAt
  | 3 => acceptOperator arr x.programAt
  | 4 => cancelOperator arr x.programAt
  | 5 => proposeRelease arr x.dataAt x.programAt (components x)
  | 6 => activateRelease arr x.programAt
  | 7 => cancelRelease arr x.programAt
  | 8 => reserveCurve arr x.dataAt x.programAt
  | 9 => commitGraduation arr x.dataAt x.programAt
  | 10 => markResolved arr x.programAt
  | 11 => recommendMarket arr x.programAt
  | 12 => clearRecommendation arr x.programAt
  | 13 => markEmptied arr x.programAt
  | _ => SolanaM.fail 0

/-- The first byte, the count of accounts, the length of the data and the permitted pair of each operation. -/
def operations (x : Instr) : List (UInt8 × Nat × Nat × UInt64) :=
  [(0, 3, 65, noAlias), (1, 2, 25, noAlias), (2, 2, 41, noAlias), (3, 3, 1, noAlias), (4, 2, 1, noAlias),
    (5, 15 + 2 * (components x).toNat, Prop5.length.toNat, aliasOperatorPays), (6, 3, 1, noAlias), (7, 3, 1, noAlias),
    (8, 6, 44, aliasNoLastMarket), (9, 7, 220, noAlias), (10, 6, 1, noAlias), (11, 13, 1, noAlias), (12, 3, 1, noAlias),
    (13, 7, 1, noAlias)]

/-- **The Register's accepted instructions, from the loader's state.** If the entry point accepts an instruction whose input is
    `Small`, the run was the one of the function of its first byte (`functionOf`), from a state `s` with the list `arr`: the
    accounts and the length of data that `operations` names, laid out as `Laid` and as `RegisterHandlers.Given` ask. -/
theorem accepted_given (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t) :
    ∃ s arr n size alias, functionOf x arr s = .ok () t ∧ (byteArrayRead x.data 0, n, size, alias) ∈ operations x ∧
      Given x s arr n size alias ∧ Laid x s arr n ∧
      RegisterHandlers.Given s arr x.dataAt x.programAt n size ∧ 8192 ≤ s.stackSp.toNat := by
  rcases from_loader b with r | r
  · exact absurd h (r () t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | proposeRelease op count few g =>
    subst count
    exact ⟨_, _, _, _, _, by rw [functionOf, op]; exact h, by rw [op]; simp [operations, components], g,
      g.handed.laid b (by decide) g.all, premises b g⟩
  | _ op g =>
    exact ⟨_, _, _, _, _, by rw [functionOf, op]; exact h, by rw [op]; simp [operations], g,
      g.handed.laid b (by decide) g.all, premises b g⟩

/-- **An accepted `ReserveCurve`, from the loader's state.** The run was the one of `reserveCurve`, with the six accounts that the
    instruction names; its premises hold, but for the rule about the System program, which is needed if the slot address is
    System-owned and has zero data length (`Absent`); and with this rule the run has checked and written what `Reserved` says.
    The mint and the epoch that `Reserved` reads from the data are those of the instruction. -/
theorem reserve_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 8) : ∃ s arr, Given x s arr 6 44 aliasNoLastMarket ∧
      reserveCurve arr x.dataAt x.programAt s = .ok u t ∧ Acc s arr 0 ≠ Acc s arr 3 ∧
      readPubkey s (x.dataAt + 1) = byteArrayReadPubkey x.data 1 ∧ s.readU16 (x.dataAt + 33) = byteArrayReadU16 x.data 33 ∧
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
    have k := g.handed.keeps
    exact ⟨s, arr, g, h, apart, k.data_key b (by rw [g.size]; decide), k.data_half b (by rw [g.size]; decide),
      RegisterHandlers.reserveCurve_writes h e deep apart⟩
  | _ o => rw [op] at o; exact absurd o (by decide)

/-- **An accepted `CommitGraduation`, from the loader's state**, in the same way: the run was the one of `commitGraduation`, with
    seven different accounts, and with the rule about the System program it has checked and written what `Committed` says.
    What `Committed` reads from the data is what the instruction names there: the mint, the epoch, the sequence of the release, the
    unit and the five keys from byte 52 on. -/
theorem commit_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 9) : ∃ s arr, Given x s arr 7 220 noAlias ∧
      commitGraduation arr x.dataAt x.programAt s = .ok u t ∧
      (readPubkey s (x.dataAt + 1) = byteArrayReadPubkey x.data 1 ∧ s.readU16 (x.dataAt + 33) = byteArrayReadU16 x.data 33 ∧
        (∀ o ∈ [(36 : UInt64), 44], s.readU64 (x.dataAt + o) = byteArrayReadU64 x.data o.toNat) ∧
        ∀ o ∈ [(52 : UInt64), 84, 116, 148, 180], readPubkey s (x.dataAt + o) = byteArrayReadPubkey x.data o.toNat) ∧
      (SystemLeaves s (Acc s arr 1) (Acc s arr 5) → RegisterCommit.Committed s t arr x.dataAt x.programAt) := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @commitGraduation s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    have k := g.handed.keeps
    have among {l : List UInt64} {n : Nat} (q : l.all (fun o => decide (o.toNat + n ≤ 220)) = true) :
        ∀ o ∈ l, o.toNat + n ≤ x.data.size := fun o m => g.size ▸ of_decide_eq_true (List.all_eq_true.mp q o m)
    exact ⟨s, arr, g, h, ⟨k.data_key b (by rw [g.size]; decide), k.data_half b (by rw [g.size]; decide),
      fun o m => k.data_word b (among (by decide) o m), fun o m => k.data_key b (among (by decide) o m)⟩,
      RegisterCommit.commitGraduation_writes h e deep⟩
  | _ o => rw [op] at o; exact absurd o (by decide)

/-- **An accepted `MarkEmptied`, from the loader's state.** The market record, account 1, names release, market, pool and share
    mint by the keys that the instruction gives at the positions 3 to 6, account 2 has the key that the release names as its
    Verifier. The Register's call of this program with exactly these accounts succeeded: in the state `v` of the call the accounts
    that it names still carry the keys of the instruction. The flag was written behind the call, and at the end it is 1. In the
    state `z` with the flag the slot, account 0, has a recommendation. It is zero at the end if it was the key that account 1 has
    in `z`, and stays if not, and nothing else is written after `z`. The statement does not tie this call to the one that the
    runtime records. -/
theorem emptied_from_loader (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 13) : ∃ s arr, Given x s arr 7 1 noAlias ∧ markEmptied arr x.programAt s = .ok u t ∧
      (x.key 3 = readPubkey s (Acc s arr 1 + 88 + Mkt.release) ∧ s.readU8 (Acc s arr 3 + 88 + Rel.status) = statusActivated ∧
        x.key 2 = readPubkey s (Acc s arr 3 + 88 + Rel.verifier) ∧ x.key 4 = readPubkey s (Acc s arr 1 + 88 + Mkt.market) ∧
        x.key 5 = readPubkey s (Acc s arr 1 + 88 + Mkt.pool) ∧ x.key 6 = readPubkey s (Acc s arr 1 + 88 + Mkt.shareMint)) ∧
      (∃ buf v w z, sysInvokeSignedC buf (buf + 184) 4 0 0 v = .ok 0 w ∧
        RegisterEmptied.Asked v buf (Acc s arr 2) (Acc s arr 3) (Acc s arr 4) (Acc s arr 5) (Acc s arr 6) ∧
        (∀ i : UInt64, i.toNat < 7 → readPubkey v (Acc s arr i + 8) = x.key i.toNat) ∧
        storeU8 (Acc s arr 1 + 88) Mkt.emptied 1 w = .ok () z ∧
        (∀ p : UInt64, p.toNat < (Acc s arr 0).toNat + 200 ∨ (Acc s arr 0).toNat + 232 ≤ p.toNat → t.mem p = z.mem p) ∧
        readPubkey t (Acc s arr 0 + 200) = if readPubkey z (Acc s arr 0 + 200) = readPubkey z (Acc s arr 1 + 8) then Pubkey.zero
          else readPubkey z (Acc s arr 0 + 200)) ∧
      t.readU8 (Acc s arr 1 + 88 + Mkt.emptied) = 1 := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | @markEmptied s arr _ g =>
    obtain ⟨e, deep⟩ := premises b g
    obtain ⟨⟨k3, act, k2, k4, k5, k6⟩, buf, v, w, z, still, call, list, flag, rest, now, one⟩ :=
      RegisterEmptied.mark_asks h e.input (by omega)
    have key (i : UInt64) (l : i.toNat < 7) : x.key i.toNat = readPubkey s (Acc s arr i + 8) := (g.handed.shows b i l).key.symm
    refine ⟨s, arr, g, h, ⟨(key 3 (by decide)).trans k3, act, (key 2 (by decide)).trans k2, (key 4 (by decide)).trans k4,
      (key 5 (by decide)).trans k5, (key 6 (by decide)).trans k6⟩, ⟨buf, v, w, z, call, list, fun i l => ?_, flag, rest, now⟩, one⟩
    have a := e.input.acc i l
    have a1 := a.1
    have a2 := a.2
    have far : (Acc s arr i + 8).toNat = (Acc s arr i).toNat + 8 := plus (by unfold RegisterHandlers.Acc; simp; omega)
    have low := e.input.low
    have high := e.input.high
    rw [key i l]
    exact key_same (by unfold RegisterHandlers.Acc at far ⊢; omega) fun p q _ =>
      still p (by unfold RegisterHandlers.Acc at far q; omega)
  | _ o => rw [op] at o; exact absurd o (by decide)

end PerpUpG0004.Loader.Register
