/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted request takes from its user (`LpTaken`), from the loader's state on.
-/
import PerpUpG0004.LoaderWrapperUses
import PerpUpG0004.LpTaken

set_option autoImplicit false

namespace PerpUpG0004.Loader.Wrapper

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Wrapper
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (roomOf)
open PerpUpG0004.LpAsked (Zeroes)

variable {x : Instr} {t : SvmState}

/-- **An accepted `RequestDeposit`** ordered one transfer from the user's account into the deposit escrow, for exactly the word at
    byte 1 of the instruction's data (`Taken`). -/
theorem deposit_takes_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 12) : ∃ s arr, Placed x s arr 11 ∧ requestDeposit arr x.dataAt x.programAt s = .ok () t ∧
      LpTaken.Taken (requestDeposit arr x.dataAt x.programAt) (LpTaken.depositFirst arr x.dataAt x.programAt) s t arr 9 8 10
        (byteArrayReadU64 x.data 1) := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    rw [functionOf, op] at run
    rw [op] at o all
    simp at o
    obtain ⟨rfl, size, rfl, rfl⟩ := o
    replace all : x.metas.length = 11 := all.resolve_right fun q => absurd q.1 (by decide)
    have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
    have room := l.room
    have k := LpTaken.deposit_takes l.input l.program (by omega) run l.spaced l.lengths l.data
      (l.apart all none (by decide) (by decide)) (l.apart all none (by decide) (by decide))
      (l.apart all none (by decide) (by decide))
    rw [l.keeps.data_word b (by rw [size]; decide)] at k
    exact ⟨s, arr, l, run, k⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `RequestRedeem`** ordered one transfer from the user's account into the share escrow, for exactly the word at byte 1
    of the instruction's data (`Taken`). With a lot, the premise about the System program is that of `redeem_asked`. -/
theorem redeem_takes_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 16) : ∃ s arr, Placed x s arr 11 ∧ requestRedeem arr x.dataAt x.programAt s = .ok () t ∧
      ((x.metas.length = 11 → Zeroes (roomOf s) s arr x.programAt 11 9 10) →
        LpTaken.Taken (requestRedeem arr x.dataAt x.programAt) (LpTaken.redeemFirst arr x.dataAt x.programAt) s t arr 8 7 9
          (byteArrayReadU64 x.data 1)) := by
  cases accepted_ready b h with
  | @redeeming s arr o run a l keys =>
    have size : x.data.size = 50 := o.elim (·.2.1.bytes) (·.2.bytes)
    have room := l.room
    obtain ⟨-, d2, d3⟩ := data_place b
    refine ⟨s, arr, l, run, fun zero => ?_⟩
    have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
    have many : 10 ≤ x.metas.length := o.elim (fun q => Nat.le_of_eq q.2.1.accounts.symm) fun q => by rw [q.2.accounts]; decide
    -- Among the first ten all keys differ, and position 10 is either the eleventh account or once more the request.
    have low (i j : UInt64) (li : i.toNat < 10) (lj : j.toNat < 10) (ne : i ≠ j) : nameOf s arr i ≠ nameOf s arr j :=
      l.keys i j (by omega) (by omega) ne fun a z => by rw [none] at z; exact absurd z nofun
    have ten (i : UInt64) (li : i.toNat < 10) (ne : i ≠ 4) : nameOf s arr i ≠ nameOf s arr 10 := by
      rcases o with ⟨-, -, e⟩ | ⟨-, o⟩
      · have e : nameOf s arr 10 = nameOf s arr 4 := congrArg (fun y => readPubkey s (y + 8)) e
        rw [e]; exact low i 4 li (by decide) ne
      · exact l.keys i 10 (by omega) (by rw [o.accounts]; decide) (fun e => absurd (congrArg UInt64.toNat e) (by
          have : (10 : UInt64).toNat = 10 := rfl
          omega)) fun a z => by rw [none] at z; exact absurd z nofun
    have k := LpTaken.redeem_takes l.input l.program (by omega) run l.spaced l.lengths (l.outside _ (Nat.le_refl _) (by omega))
      (by
        simp only [KeyApart, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨low 1 0 (by decide) (by decide) (by decide), low 1 4 (by decide) (by decide) (by decide), ten 1 (by decide) (by decide)⟩)
      (fun q =>
        have all := o.elim (fun z => absurd z.1 q) (·.2.accounts)
        ⟨l.apart all none (by decide) (by decide), zero all⟩)
      (by
        simp only [KeyApart, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨low 5 1 (by decide) (by decide) (by decide), low 5 0 (by decide) (by decide) (by decide),
          low 5 4 (by decide) (by decide) (by decide), ten 5 (by decide) (by decide), low 5 7 (by decide) (by decide) (by decide),
          low 5 3 (by decide) (by decide) (by decide)⟩)
      (by
        simp only [KeyApart, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨low 3 1 (by decide) (by decide) (by decide), low 3 0 (by decide) (by decide) (by decide),
          low 3 4 (by decide) (by decide) (by decide), ten 3 (by decide) (by decide), low 3 7 (by decide) (by decide) (by decide)⟩)
    rw [l.keeps.data_word b (by rw [size]; decide)] at k
    exact k
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

end PerpUpG0004.Loader.Wrapper
