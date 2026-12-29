/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on LpAsserted.lean, in a state built from bytes: a portfolio with a position in another market at its first place and
  one in this market at its fourth, on a side that was cut, so that 7 units are worth 5 contracts. A run with every condition but
  the second is accepted there (`asserted`), and so is a run with all eight for a market in which the portfolio holds nothing
  (`nothing_there`). With one value wrong, the run is refused with the code of that condition (`refused`). The premises of the
  theorem and of the step hold together (`asserting_met`), and an account always has data that the theorem can speak of
  (`shown`).
-/
import PerpUpG0004.LpAsserted
import PerpUpG0004.LpHistoryQuiet

set_option autoImplicit false

namespace PerpUpG0004.LpAssertedChecks

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpAsserted
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpStored (Bank image)
open PerpUpG0004.LpHistory (Asserting)

/-- The data of the account `x`. -/
def bytes (s : SvmState) (x : UInt64) : ByteArray :=
  ⟨((List.range (s.readU64 (x + 80)).toNat).map fun i => s.mem (x + 88 + UInt64.ofNat i)).toArray⟩

/-- **Every account has data in the sense of `Shown`**, so that `accepted_holds` speaks of every accepted run. -/
theorem shown (s : SvmState) (x : UInt64) : Shown (bytes s x) s x := by
  have size : (bytes s x).size = (s.readU64 (x + 80)).toNat := by simp [bytes, ByteArray.size]
  refine ⟨size, fun i l => ?_⟩
  unfold byteArrayRead
  rw [dite_eq_left (by rw [size]; exact l)]
  simp [bytes, ByteArray.getElem_eq_getElem_data]

def arr : UInt64 := 0x1000
def data : UInt64 := 0x2000
def pfl : UInt64 := 0x400010000
def mkt : UInt64 := 0x400020000

/-- Key, owner, length and first data word of an account of Core, and the DEX at `dex`. -/
def account (x key size mark dex : UInt64) : List (UInt64 × UInt64) :=
  [(x + 8, key), (x + 40, CORE_PROGRAM_0), (x + 48, CORE_PROGRAM_1), (x + 56, CORE_PROGRAM_2), (x + 64, CORE_PROGRAM_3),
    (x + 80, size), (x + 88, mark), (x + 88 + dex, DEX_0), (x + 88 + dex + 8, DEX_1),
    (x + 88 + dex + 16, DEX_2), (x + 88 + dex + 24, DEX_3)]

/-- A place in use: side, number and key of the market, units and gain. -/
def leg (j : Nat) (side number key units gain : UInt64) : List (UInt64 × UInt64) :=
  let p := place pfl j
  [(p, 1 + 256 * side), (p + Leg.marketId, number), (p + Leg.market, key), (p + Leg.raw, units), (p + Leg.profit, gain)]

/-- The instruction's data. Words at odd addresses overlap, so they are written from the first to the last. -/
def says (mask number side raw profit free backing effective : UInt64) : List (UInt64 × UInt64) :=
  [(data, 17 + 256 * mask), (data + 2, number), (data + 10, side), (data + 11, raw), (data + 19, profit), (data + 27, free),
    (data + 35, backing), (data + 43, effective)]

/-- The two accounts, the list and the data `words`. The market has the number 9; its long side has 11 units and 9 contracts. -/
def world (words : List (UInt64 × UInt64)) : SvmState :=
  GraduationProofs.put { mem := fun _ => 0, stackSp := 0x800 } ([(arr, pfl), (arr + 8, mkt)] ++
    account pfl 5 portfolioSize portfolioMagic.toUInt64 Pfl.dex ++ account mkt 6 marketSize marketMagic.toUInt64 Mkt.dex ++
    [(pfl + 88 + Pfl.capital, 100), (pfl + 88 + Pfl.lockedMm, 20), (mkt + 88 + Mkt.marketId, 9), (mkt + 88 + Mkt.rawLong, 11),
      (mkt + 88 + Mkt.oiLong, 9), (mkt + 88 + Mkt.rawShort, 9), (mkt + 88 + Mkt.oiShort, 9)] ++
    leg 0 2 8 4 3 1 ++ words)

/-- The same with the position in this market: 7 units long and a gain of 4. -/
def holding (words : List (UInt64 × UInt64)) : SvmState := world (leg 3 1 9 6 7 4 ++ words)

/-- The code of a run, or nothing if it is accepted. -/
def code (s : SvmState) : Option UInt64 :=
  match assertPortfolio pfl mkt data s with
  | .ok _ _ => none
  | .err e _ => some e

theorem accepted {s : SvmState} (h : code s = none) : assertPortfolio pfl mkt data s = .ok () s := by
  unfold code at h
  split at h
  · rename_i q
    rw [q, LpFounded.asserting_same q]
  · exact absurd h (by simp)

theorem asserted : code (holding (says 0xfd 9 1 7 4 100 120 5)) = none := by decide +kernel

theorem nothing_there : code (world (says 0xff 9 0 0 0 100 120 0)) = none := by decide +kernel

/-- One value off in turn: side, quantity, something to close, gain above, capital below, gain, capital, backing, contracts. Then
    another number, and a second position in the market. -/
theorem refused :
    [says 0xfd 9 2 7 4 100 120 5, says 0xfd 9 1 8 4 100 120 5, says 0xff 9 1 7 4 100 120 5, says 0xfd 9 1 7 3 100 120 5,
      says 0xfd 9 1 7 4 101 120 5, says 0xfd 9 1 7 5 100 120 5, says 0xfd 9 1 7 4 99 120 5, says 0xfd 9 1 7 4 100 121 5,
      says 0xfd 9 1 7 4 100 120 6, says 0xfd 8 1 7 4 100 120 5, says 0xfd 9 1 7 4 100 120 5 ++ leg 7 1 9 6 7 4].map
        (fun words => code (holding words)) =
    [some errSide, some errSide, some errCloseable, some errProfitAbove, some errCapitalBelow, some errProfit, some errCapital,
      some errBacking, some errEffective, some errMarketId, some errPortfolio] := by decide +kernel

/-- The state of `asserted`, and the two accounts as they are stored. -/
def asking : SvmState := holding (says 0xfd 9 1 7 4 100 120 5)

def bank : Bank := fun k => if k = nameOf asking arr 0 then image asking (role asking arr 0) else image asking (role asking arr 1)

/-- **The premises of the theorem and of the step hold together**: an accepted run on two accounts, and its step. -/
theorem asserting_met :
    Account pfl ∧ assertPortfolio pfl mkt data asking = .ok () asking ∧ Asserting bank bank asking asking arr data := by
  have run := accepted asserted
  have a0 : role asking arr 0 = pfl := by decide +kernel
  have a1 : role asking arr 1 = mkt := by decide +kernel
  have ne : nameOf asking arr 1 ≠ nameOf asking arr 0 := by decide +kernel
  have loaded : LpHistory.Loaded bank asking arr 2 := fun i l => by
    have c : i = 0 ∨ i = 1 := by
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1) with q | q
      · exact .inl (UInt64.toNat_inj.mp q)
      · exact .inr (UInt64.toNat_inj.mp q)
    rcases c with rfl | rfl
    · exact (ite_eq_left rfl).symm
    · exact (ite_eq_right ne).symm
  exact ⟨⟨by decide, by decide⟩, run, ⟨by rw [a0, a1]; exact run, loaded, fun i l => (loaded i l).symm, fun _ _ => rfl⟩⟩

/-- What the theorem says there: the position is the one at the fourth place, and it is worth 5 contracts. -/
theorem worth_five : ∃ l, PositionOf (bytes asking pfl) (nameOf asking arr 1) 9 l ∧ l.rawBasis = 7 ∧
    Percolator.Core.Audit.Positions.contracts l (Percolator.Rec.Market.readBytes (bytes asking mkt)) = 5 := by
  obtain ⟨-, -, -, l, at_, h⟩ := accepted_holds asserting_met.2.1 asserting_met.1 (shown _ _) (shown _ _)
  have n : asking.readU64 (data + Said.marketId) = 9 := by decide +kernel
  have k : readPubkey asking (mkt + 8) = nameOf asking arr 1 := by decide +kernel
  rw [n, k] at at_
  exact ⟨l, at_, (h.held (by unfold Selected; decide +kernel)).2.trans (by decide +kernel),
    (h.effective (by unfold Selected; decide +kernel)).trans (by decide +kernel)⟩

end PerpUpG0004.LpAssertedChecks
