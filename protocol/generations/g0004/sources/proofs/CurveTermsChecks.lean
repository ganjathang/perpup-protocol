/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the premise about the System program in CurveTerms.lean (`Sizes`). The creation of the curve account is executed in
  states built from bytes, as `Creating` describes them: with the runtime model's own System program the run is accepted and the
  account has the 688 bytes, and with one that accepts and does nothing the run is accepted too and the account stays empty. The
  `#guard` lines are tests by evaluation, not proofs. That the state is one of those that the premise speaks of is proved
  (`creating_met`).
-/
import PerpUpG0004.CurveTerms
import PerpUpG0004.CurveChecks

set_option autoImplicit false

namespace PerpUpG0004.CurveTermsChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Curve PerpUpG0004.CurveChecks

/-- The block that names what a creation needs, above the stack and below the accounts. -/
def new : UInt64 := scratch

/-- A payer, a free curve address that holds `held` lamports, and the System program as account 7. -/
def creating (held : UInt64) : SvmState :=
  let s : SvmState := { mem := fun _ => 0, stackSp := 0x200001000, callerProgramId := programBytes }
  let s := putKey (putKey s prog programId) (new + New.offer) offerKey
  let s := account s 0 1 userKey (0, 0, 0, 0) 0
  let s := (account s 1 0 (derived (curveAddress (new + New.offer)) s) (0, 0, 0, 0) 0).writeU64 (base 1 + 72) held
  let s := account s 7 0 (0, 0, 0, 0) (0, 0, 0, 0) 0
  let s := { s with callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }
  putWords s [(new + New.payer, base 0), (new + New.system, base 7), (new + New.owner, prog), (new + New.program, prog),
    (new + New.rentBase, 1000000), (new + New.rentPerByte, 1000)]

/-- The length of the curve account after an accepted creation. -/
def created (s : SvmState) : Option UInt64 :=
  match createCurve new (base 1) (packIndex curveTag 0) curveBump s with
  | .ok () t => some (t.readU64 (base 1 + 80))
  | .err _ _ => none

/-- The state meets what `Sizes` asks of a state: it is as `Creating` describes, and account 7 has the key of the System program. -/
theorem creating_met : CurveTerms.Creating (creating 5000000) (base 0) (base 7) new (creating 5000000) ∧
    readPubkey (creating 5000000) (base 7 + 8) = Pubkey.zero :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, fun _ _ => rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

-- The address has all, some or none of the lamports: without and with a Transfer in front.
#guard created (creating 5000000) == some curveSize
#guard created (creating 1) == some curveSize
#guard created (creating 0) == some curveSize
-- A System program that does nothing breaks the premise.
#guard created { creating 5000000 with cpiHandler := fun m _ => (0, m) } == some 0

end PerpUpG0004.CurveTermsChecks
