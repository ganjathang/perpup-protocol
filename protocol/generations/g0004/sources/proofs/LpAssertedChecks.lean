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

/-- What is written: the two accounts, the list and the data `words`. The market has the number 9; its long side has 11 units and 9 contracts. -/
def written (words : List (UInt64 × UInt64)) : List (UInt64 × UInt64) :=
  [(arr, pfl), (arr + 8, mkt)] ++
    account pfl 5 portfolioSize portfolioMagic.toUInt64 Pfl.dex ++ account mkt 6 marketSize marketMagic.toUInt64 Mkt.dex ++
    [(pfl + 88 + Pfl.capital, 100), (pfl + 88 + Pfl.lockedMm, 20), (mkt + 88 + Mkt.marketId, 9), (mkt + 88 + Mkt.rawLong, 11),
      (mkt + 88 + Mkt.oiLong, 9), (mkt + 88 + Mkt.rawShort, 9), (mkt + 88 + Mkt.oiShort, 9)] ++
    leg 0 2 8 4 3 1 ++ words

def world (words : List (UInt64 × UInt64)) : SvmState := GraduationProofs.put { mem := fun _ => 0, stackSp := 0x800 } (written words)

/-- The same with the position in this market: 7 units long and a gain of 4. -/
def holding (words : List (UInt64 × UInt64)) : SvmState := world (leg 3 1 9 6 7 4 ++ words)

/-! ### The same state, quicker to read

A kernel that evaluates a run reads every byte through all the words that `world` writes, eight comparisons for each. `quick` holds the
words as numbers and compares once for each, so that a checker in a browser has the memory for the runs below. -/

/-- The byte at `a`: from the last word of the list that covers it, else `found`. -/
def seek (a : Nat) : List (Nat × Nat) → UInt8 → UInt8
  | [], found => found
  | (p, v) :: rest, found => seek a rest (if p ≤ a ∧ a < p + 8 then UInt8.ofNat (v / 2 ^ (8 * (a - p))) else found)

def numbers (l : List (UInt64 × UInt64)) : List (Nat × Nat) := l.map fun w => (w.1.toNat, w.2.toNat)

theorem word_mem (s : SvmState) {p v : UInt64} (fits : p.toNat + 8 < 2 ^ 64) (a : UInt64) : (s.writeU64 p v).mem a =
    if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then UInt8.ofNat (v.toNat / 2 ^ (8 * (a.toNat - p.toNat))) else s.mem a := by
  split
  · rename_i h
    obtain ⟨k, small, e⟩ : ∃ k, k < 8 ∧ a.toNat = p.toNat + k := ⟨a.toNat - p.toNat, by omega, by omega⟩
    have at_ : a = p + UInt64.ofNat k := UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega)
    rw [e, Nat.add_sub_cancel_left, at_]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc]
      try (apply UInt8.toNat_inj.mp; simp; omega)
  · rename_i h
    exact (wrote64 s fits).mem a (by omega)

theorem put_seek (l : List (UInt64 × UInt64)) (a : UInt64) (fits : ∀ w ∈ l, w.1.toNat + 8 < 2 ^ 64) :
    ∀ s : SvmState, (GraduationProofs.put s l).mem a = seek a.toNat (numbers l) (s.mem a) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons w rest ih =>
    intro s
    show (GraduationProofs.put (s.writeU64 w.1 w.2) rest).mem a = seek a.toNat (numbers rest) _
    rw [ih (fun v m => fits v (List.mem_cons_of_mem _ m)), word_mem s (fits w List.mem_cons_self)]

theorem put_rest (l : List (UInt64 × UInt64)) : ∀ s : SvmState, GraduationProofs.put s l = { s with mem := (GraduationProofs.put s l).mem } := by
  induction l with
  | nil => exact fun _ => rfl
  | cons w rest ih => exact fun s => ih (s.writeU64 w.1 w.2)

def quick (l : List (Nat × Nat)) : SvmState := { mem := fun a => seek a.toNat l 0, stackSp := 0x800 }

/-- The two states are the same. -/
theorem is_quick {words : List (UInt64 × UInt64)} (fits : (numbers (written words)).all (fun w => w.1 + 8 < 2 ^ 64) = true) :
    world words = quick (numbers (written words)) := by
  unfold world
  rw [put_rest (written words)]
  unfold quick
  congr 1
  funext a
  refine put_seek _ a (fun w m => ?_) _
  have := List.all_eq_true.mp fits (w.1.toNat, w.2.toNat) (List.mem_map.mpr ⟨w, m, rfl⟩)
  simpa using this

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

theorem runs {words : List (UInt64 × UInt64)} {c : Option UInt64} (fits : (numbers (written words)).all (fun w => w.1 + 8 < 2 ^ 64) = true)
    (h : code (quick (numbers (written words))) = c) : code (world words) = c := by rw [is_quick fits, h]

theorem both {α : Type} {a b : α} {l m : List α} (h : a = b) (t : l = m) : a :: l = b :: m := by rw [h, t]

theorem asserted : code (holding (says 0xfd 9 1 7 4 100 120 5)) = none := runs (by decide) (by decide +kernel)

theorem nothing_there : code (world (says 0xff 9 0 0 0 100 120 0)) = none := runs (by decide) (by decide +kernel)

/-- One value off in turn: side, quantity, something to close, gain above, capital below, gain, capital, backing, contracts. Then
    another number, and a second position in the market. -/
theorem refused :
    [says 0xfd 9 2 7 4 100 120 5, says 0xfd 9 1 8 4 100 120 5, says 0xff 9 1 7 4 100 120 5, says 0xfd 9 1 7 3 100 120 5,
      says 0xfd 9 1 7 4 101 120 5, says 0xfd 9 1 7 5 100 120 5, says 0xfd 9 1 7 4 99 120 5, says 0xfd 9 1 7 4 100 121 5,
      says 0xfd 9 1 7 4 100 120 6, says 0xfd 8 1 7 4 100 120 5, says 0xfd 9 1 7 4 100 120 5 ++ leg 7 1 9 6 7 4].map
        (fun words => code (holding words)) =
    [some errSide, some errSide, some errCloseable, some errProfitAbove, some errCapitalBelow, some errProfit, some errCapital,
      some errBacking, some errEffective, some errMarketId, some errPortfolio] :=
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <|
  both (runs (by decide) (by decide +kernel)) <| rfl

/-- The state of `asserted`, and the two accounts as they are stored. -/
def asking : SvmState := holding (says 0xfd 9 1 7 4 100 120 5)

theorem asking_quick : asking = quick (numbers (written (leg 3 1 9 6 7 4 ++ says 0xfd 9 1 7 4 100 120 5))) := is_quick (by decide)

def bank : Bank := fun k => if k = nameOf asking arr 0 then image asking (role asking arr 0) else image asking (role asking arr 1)

/-- **The premises of the theorem and of the step hold together**: an accepted run on two accounts, and its step. -/
theorem asserting_met :
    Account pfl ∧ assertPortfolio pfl mkt data asking = .ok () asking ∧ Asserting bank bank asking asking arr data := by
  have run := accepted asserted
  have a0 : role asking arr 0 = pfl := by rw [asking_quick]; decide +kernel
  have a1 : role asking arr 1 = mkt := by rw [asking_quick]; decide +kernel
  have ne : nameOf asking arr 1 ≠ nameOf asking arr 0 := by rw [asking_quick]; decide +kernel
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
  have n : asking.readU64 (data + Said.marketId) = 9 := by rw [asking_quick]; decide +kernel
  have k : readPubkey asking (mkt + 8) = nameOf asking arr 1 := by rw [asking_quick]; decide +kernel
  rw [n, k] at at_
  exact ⟨l, at_, (h.held (by unfold Selected; rw [asking_quick]; decide +kernel)).2.trans (by rw [asking_quick]; decide +kernel),
    (h.effective (by unfold Selected; rw [asking_quick]; decide +kernel)).trans (by rw [asking_quick]; decide +kernel)⟩

end PerpUpG0004.LpAssertedChecks
