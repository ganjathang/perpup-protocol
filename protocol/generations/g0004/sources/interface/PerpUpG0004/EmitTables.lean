-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Lean
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.World

/-!
Builds the tables of `Emit.lean` from the declarations themselves. The list of fields of a record and the list of
members of a namespace are upstream's; every value is read from the name in our file, so a missing one stops the build.
-/
set_option autoImplicit false

namespace PerpUpG0004.Emit
open Lean Elab Term Meta
open LeanSVM LeanSVM.Verify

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

/-- `upstreamAccounts% Table`: the account names of upstream's `accounts Table` declaration, in order. -/
elab "upstreamAccounts% " table:ident : term => do
  let some names := (LeanSVM.Svm.AccountsMacro.accountsExt.getState (← getEnv)).find? table.getId
    | throwError "upstream declares no accounts {table.getId}"
  let literals : Array (TSyntax `term) := names.map fun name => quote name.toString
  elabTerm (← `([$literals,*])) none

def hex (bytes : List UInt8) : String :=
  let digit (n : Nat) := "0123456789abcdef".toList.getD n '0'
  String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- A field of a decoded record as text: a number in decimal, a key as its bytes in hex. -/
class Shown (α : Type) where
  shown : α → String

instance : Shown UInt8 := ⟨fun v => toString v.toNat⟩
instance : Shown UInt16 := ⟨fun v => toString v.toNat⟩
instance : Shown UInt32 := ⟨fun v => toString v.toNat⟩
instance : Shown UInt64 := ⟨fun v => toString v.toNat⟩
instance : Shown Pubkey := ⟨fun k => hex (pubkeyToBytes k)⟩

/-- `decode% Upstream`: upstream's own decoder of the record, as a function from account bytes to every field. -/
elab "decode% " record:ident : term => do
  let upstream ← realizeGlobalConstNoOverloadWithInfo record
  let read := mkIdent (upstream ++ `readBytes)
  let decoded := mkIdent `decoded
  let fields ← (getStructureFields (← getEnv) upstream).mapM fun field => do
    let projection := mkIdent (upstream ++ field)
    `(($(quote field.toString), Lean.Json.str (PerpUpG0004.Emit.Shown.shown ($projection $decoded))))
  elabTerm (← `(fun (bytes : ByteArray) => let $decoded := $read bytes; $(← object fields))) none

end PerpUpG0004.Emit
