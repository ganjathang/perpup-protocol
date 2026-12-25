-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Lean

/-!
Builds the tables of `Emit.lean` from the declarations themselves. The list of fields of a record and the list of
members of a namespace are upstream's; every value is read from the name in our file, so a missing one stops the build.
-/
set_option autoImplicit false

namespace PerpUpG0004.Emit
open Lean Elab Term Meta

private def ours (name : Name) : TermElabM Ident := do
  discard <| realizeGlobalConstNoOverloadWithInfo (mkIdent name)
  return mkIdent name

private def typeName (projection : Name) : TermElabM String := do
  let .forallE _ _ result _ := (← getConstInfo projection).type | throwError "{projection} is no field"
  match result.getAppFn.constName? with
  | some ``UInt8 => return "u8"
  | some ``UInt16 => return "u16"
  | some ``UInt32 => return "u32"
  | some ``UInt64 => return "u64"
  | some n => if n.getString! == "Pubkey" then return "key" else throwError "{projection}: type {n}"
  | none => throwError "{projection}: unknown type"

private def object (entries : Array (TSyntax `term)) : TermElabM (TSyntax `term) :=
  `(Lean.Json.mkObj [$entries,*])

/-- `layout% Ours Upstream`: size, marker if upstream has one, and every field of the record, as `[type, offset]`. -/
elab "layout% " alias_:ident record:ident : term => do
  let upstream ← realizeGlobalConstNoOverloadWithInfo record
  let fields ← (getStructureFields (← getEnv) upstream).mapM fun field => do
    let offset ← ours (alias_.getId ++ field.appendAfter "Off")
    `(($(quote field.toString), Lean.toJson ($(quote (← typeName (upstream ++ field))), ($offset).toNat)))
  let size ← ours (alias_.getId ++ `size)
  let mut entries := #[← `(("size", Lean.toJson ($size).toNat)), ← `(("fields", $(← object fields)))]
  if (← getEnv).contains (upstream ++ `marker) then
    let marker ← ours (alias_.getId ++ `marker)
    entries := entries.push (← `(("marker", Lean.toJson ($marker).toNat)))
  elabTerm (← object entries) none

private def entry (space : Name) (name : Name) : TermElabM (TSyntax `term) := do
  let value ← ours (space ++ name)
  `(($(quote name.toString), Lean.Json.str (toString $value)))

/-- `values% Ours a b c`: these numbers, as decimal text. -/
elab "values% " space:ident names:ident* : term => do
  let entries ← names.mapM fun n => entry space.getId n.getId
  elabTerm (← object entries) none

/-- `family% Ours Upstream`: every number that upstream declares in its namespace, read from ours. -/
elab "family% " space:ident upstream:ident : term => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun found name info =>
    match name, info with
    | .str parent last, .defnInfo _ => if parent == upstream.getId then found.push (Name.mkSimple last) else found
    | _, _ => found
  let names := names.filter (fun n => !n.isInternalDetail) |>.qsort (·.toString < ·.toString)
  if names.isEmpty then throwError "{upstream.getId} declares nothing"
  let entries ← names.mapM (entry space.getId)
  elabTerm (← object entries) none

end PerpUpG0004.Emit
