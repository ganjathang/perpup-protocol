/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A pool from before it exists: the accounts of a chain on which there once was no lot of the pool with shares and no record of an
  epoch at one of its addresses (`LpHistory.Before`), an accepted `AssertGraduationV1`, and any history of the pool after it.
-/
import PerpUpG0004.LoaderGraduated
import PerpUpG0004.LpHistoryBefore

set_option autoImplicit false

namespace PerpUpG0004.Loader.Verifier

open LeanSVM LeanSVM.Verify PerpUpG0004.Loader PerpUpG0004.Verifier
open PerpUpG0004.LpBank PerpUpG0004.LpHistory
open PerpUpG0004.LpSteps (tokenProgram)

variable {x : Instr}

/-- **A new pool is a fresh one, if there was no lot and no record of it at some earlier time.** As `graduated_on_chain`, but that no
    lot of the pool holds shares and that no record stands at an address of it is asked only of the accounts at an earlier time, as
    early as one likes (`LpHistory.Before`). From there it stays so through steps on other pools and of other programs, and through
    the instruction that creates the pool. -/
theorem graduated_from_start (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 0) (shares : byteArrayReadPubkey x.data Dat.shareMint.toNat ≠ x.key 12)
    (ne : byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat ≠ tokenProgram)
    (before : Before (byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat) (x.key 2) (bankOf x.chain)) :
    Fresh (byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat) (x.key 2) (x.key 12) (bankOf x.chain) :=
  graduated_on_chain b h op shares (before_clean ne before).lots (before_clean ne before).records

/-- **The holders are covered from the start.** After the assertion and any history of the pool that follows, the balance of the
    release escrow is at least the recorded unpaid amount, and that is at least what the lots of settled epochs can still collect
    together (`history_covered`). -/
theorem covered_from_start (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 0) (shares : byteArrayReadPubkey x.data Dat.shareMint.toNat ≠ x.key 12) {W : Pubkey}
    (wrapper : byteArrayReadPubkey (x.account 0).data Rel.wrapper.toNat = W) (ne : W ≠ tokenProgram)
    (far : Distinct (x.key 2) (x.key 12)) (before : Before W (x.key 2) (bankOf x.chain)) {B : Bank}
    (after : History W (x.key 2) (x.key 12) (bankOf x.chain) B) (ks : List (Pubkey × Pubkey)) (apart : (ks.map Prod.fst).Nodup)
    (each : ∀ y ∈ ks, Settled W (x.key 2) B y.1 y.2) :
    (ks.map fun y => partOf (B y.1) (B y.2)).sum ≤ ((B (x.key 2)).word PerpUpG0004.Wrapper.Pool.settledUnpaid).toNat ∧
      ((B (x.key 2)).word PerpUpG0004.Wrapper.Pool.settledUnpaid).toNat ≤ (amount (B (x.key 12))).toNat := by
  subst wrapper
  exact history_covered ne far (graduated_from_start b h op shares ne before) after ks apart each

end PerpUpG0004.Loader.Verifier
