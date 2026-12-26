/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on whom a reserved market serves and how often (MarketUse.lean). The runs are those of LpFoundedChecks.lean: a market is
  reserved and its pool founded, one after the other, in states built from bytes. The `#guard` lines evaluate the addresses, the
  assumption about them for lists of seeds that differ, and what is refused: tests by evaluation, not proofs. That the premises
  about the entry state and the history hold together, apart from the accepted runs, is proved (`use_met`).
-/
import PerpUpG0004.LpFoundedChecks
import PerpUpG0004.MarketUse

set_option autoImplicit false

namespace PerpUpG0004.MarketUseChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpBank PerpUpG0004.LpHistory PerpUpG0004.LpHistoryChecks
open PerpUpG0003.Steps
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.EntryProofs (Laid)
open PerpUpG0004.CurveChecks (arr data prog base)
open PerpUpG0004.LpFoundedChecks PerpUpG0004.MarketUse

/-- The digest of the seeds and a bump: `At` says that a key is one of the 256. -/
def digest (x : List UInt8) (bump : UInt8) : List UInt8 :=
  Sha256.hash (x ++ [bump] ++ pubkeyToBytes (readPubkey graduating prog) ++ pdaMarkerBytes)

/-- Account `i` has the address of the seeds, with the bump at this place of the data of `Graduate`. -/
def isAt (s : SvmState) (x : List UInt8) (bump i : UInt64) : Bool :=
  digest x (graduating.readU8 (data + bump)) == s.readBytes (role s arr i + 8) 32

def poolList (s : SvmState) (curve : UInt64) : List UInt8 :=
  seeds poolTag (coinOf s (role s arr curve)) (epochOf s (role s arr curve))
def marketList (number : UInt64) : List UInt8 := seeds marketTag (nameOf graduating arr 1) (u64ToLeBytes number)

/- What the theorems say of the two accepted runs: the reserved market is account 1 of the one and account 12 of the other, and
   both have the coin, the epoch and the number of the same curve. -/
#guard isAt reserving (marketList (reserving.readU64 (data + 1))) Bump.market 1 &&
  isAt graduating (poolList graduating 24) Bump.pool 1 &&
  isAt graduating (marketList (graduating.readU64 (data + reservationAt))) Bump.market 12 &&
  poolList reserving 5 == poolList graduating 24 && nameOf reserving arr 1 == nameOf graduating arr 12 &&
  readPubkey reserving prog == readPubkey graduating prog

/- The assumption about addresses, for lists that differ: the markets number 3 and 4 of the pool have no address in common. -/
#guard
  let all (number : UInt64) := (List.range 256).map fun b => digest (marketList number) (UInt8.ofNat b)
  let four := all 4
  (all 3).all fun d => !four.contains d

/-- The state in which `Graduate` is accepted, with the pool as that run left it. -/
def again : SvmState :=
  lay ((List.range 32).map fun i => (if i == 1 then final else graduating, base (UInt64.ofNat i))) graduating

/-- What a run refuses with. -/
def refused (r : SvmStep Unit) : Option UInt64 :=
  match r with
  | .ok _ _ => none
  | .err e _ => some e

/- With the pool there, the same run is refused. So is one that names another number than the market has. -/
#guard refused (quick arr data prog again) == some errAddress &&
  refused (quick arr data prog (graduating.writeU64 (data + reservationAt) 4)) == some errAddress

/-- The premises of `pool_starts_once` and `market_starts_once` about the state, the bank and the history hold together. The two
    lists of seeds are the same one here, for which `Apart` holds. -/
theorem use_met : ∃ s : SvmState, Laid s arr ∧ Near s data ∧ Near s prog ∧ Loaded (bank 0) s arr 30 ∧
    readPubkey s prog = wrapperKey ∧ wrapperKey ≠ LpSteps.tokenProgram ∧ Distinct poolKey tillKey ∧
    Fresh wrapperKey poolKey tillKey (bank 0) ∧ History wrapperKey poolKey tillKey (bank 0) (bank 0) ∧
    ∀ x, Apart wrapperKey x x := by
  obtain ⟨s, e, -, -, -, -, id, -, -, far, -, loaded, -⟩ := founding_met
  have l := e.accounts.input.low
  have d : arr.toNat ≤ data.toNat ∧ data.toNat < 2 ^ 63 ∧ arr.toNat ≤ prog.toNat ∧ prog.toNat < 2 ^ 63 := by decide
  exact ⟨s, e, ⟨by omega, d.2.1⟩, ⟨by omega, d.2.2.2⟩, loaded, id, history_met.1, far, history_met.2.2.1, .refl _,
    fun _ _ _ _ => rfl⟩

end PerpUpG0004.MarketUseChecks
