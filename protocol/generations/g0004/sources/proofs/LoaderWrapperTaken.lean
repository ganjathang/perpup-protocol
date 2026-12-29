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
open PerpUpG0004.LpAccounts (role nameOf)

variable {x : Instr} {t : SvmState}

/-- **An accepted `RequestDeposit`** ordered one transfer from the user's account into the deposit escrow, for exactly the word at
    byte 1 of the instruction's data (`Taken`). -/
theorem deposit_takes_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 12) : ∃ s arr, Placed x s arr 11 ∧ requestDeposit arr x.dataAt x.programAt s = .ok () t ∧
      LpTaken.Taken (requestDeposit arr x.dataAt x.programAt) (LpTaken.depositFirst arr x.dataAt x.programAt) s t arr 9 8 10
        (byteArrayReadU64 x.data 1) 11 := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    rw [functionOf, op] at run
    rw [op] at o
    simp at o
    obtain ⟨rfl, size, rfl, rfl, rfl⟩ := o
    have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
    have room := l.room
    have k := LpTaken.deposit_takes l.input l.program (by omega) run l.spaced l.lengths l.data
      (l.apart all none (by decide) (by decide)) (l.apart all none (by decide) (by decide))
      (l.apart all none (by decide) (by decide))
    rw [l.keeps.data_word b (by rw [size]; decide)] at k
    exact ⟨s, arr, l, run, k⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | identity o | asserting o | refreshing o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `RequestRedeem`** ordered one transfer from the user's account into the share escrow, for exactly the word at byte 1
    of the instruction's data (`Taken`). -/
theorem redeem_takes_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 16) : ∃ s arr, Placed x s arr 10 ∧ requestRedeem arr x.dataAt x.programAt s = .ok () t ∧
      LpTaken.Taken (requestRedeem arr x.dataAt x.programAt) (LpTaken.redeemFirst arr x.dataAt x.programAt) s t arr 8 7 9
        (byteArrayReadU64 x.data 1) 10 := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    rw [functionOf, op] at run
    rw [op] at o
    simp at o
    obtain ⟨rfl, size, rfl, rfl, rfl⟩ := o
    have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
    have room := l.room
    have k := LpTaken.redeem_takes l.input l.program (by omega) run l.spaced l.lengths l.data
      (l.apart all none (by decide) (by decide)) (l.apart all none (by decide) (by decide))
      (l.apart all none (by decide) (by decide))
    rw [l.keeps.data_word b (by rw [size]; decide)] at k
    exact ⟨s, arr, l, run, k⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | identity o | asserting o | refreshing o | depositing o | returning o => exact (o.other op (by decide)).elim

end PerpUpG0004.Loader.Wrapper
