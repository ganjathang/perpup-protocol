-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Lean

/-!
`lean --run Definitions.lean <module>` writes a hash of every definition of the proofs that the statements of the theorems
in the module use, directly or through another definition: module, name and hash, sorted. `build.sh` compares the lines
with `proof_definitions.tsv`. A definition that changed can say less under an unchanged statement, so somebody has to read
it before the table takes the new hash.

The definitions of the programs and of upstream are not listed: the statements are about these programs, and upstream is
pinned. The hash is Lean's own hash of the type and the value, without the names of bound variables. It shows a change
that somebody made; it is no protection against one that is made to have the same hash.
-/
open Lean

/-- The modules of the proofs. A program's modules have a part more, like `PerpUpG0004.Curve.Layout`. -/
def isProof (module : Name) : Bool :=
  match module.components with
  | [file] => file.toString.startsWith "Matcher"
  | [line, file] => (line == `PerpUpG0003 || line == `PerpUpG0004) && file != `Policy
  | _ => false

def digest (env : Environment) (info : ConstantInfo) : UInt64 :=
  match info with
  | .inductInfo i => i.ctors.foldl (init := mixHash i.type.hash (hash i.numParams)) fun h ctor =>
      mixHash h (mixHash (hash ctor) ((env.find? ctor).map (·.type.hash)).get!)
  | _ => mixHash info.type.hash ((info.value? (allowOpaque := true)).elim 0 (·.hash))

partial def visit (env : Environment) (name : Name) : StateM (Std.HashMap Name UInt64) Unit := do
  let some info := env.find? name | return
  let some module := env.getModuleIdxFor? name | return
  unless isProof env.header.moduleNames[module.toNat]! do return
  match info with
  | .thmInfo _ => return
  | .ctorInfo c => return ← visit env c.induct
  | .recInfo r => return ← r.all.forM (visit env)
  | _ => pure ()
  if (← get).contains name then return
  modify (·.insert name (digest env info))
  info.type.getUsedConstants.forM (visit env)
  match info with
  | .inductInfo i => i.ctors.forM fun ctor => ((env.find? ctor).get!).type.getUsedConstants.forM (visit env)
  | _ => ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] |>.forM (visit env)

def main (args : List String) : IO UInt32 := do
  let [module] := args | IO.eprintln "usage: lean --run Definitions.lean <module>"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := module.toName}] {}
  let some index := env.getModuleIdx? module.toName | return 1
  let theorems : Array TheoremVal := env.header.moduleData[index.toNat]!.constNames.filterMap fun name =>
    match env.find? name with
    | some (.thmInfo t) => if name.isInternal then none else some t
    | _ => none
  let (_, found) := (theorems.forM fun (t : TheoremVal) => t.type.getUsedConstants.forM (visit env)).run {}
  if found.isEmpty then
    IO.eprintln s!"{module}: no definition"
    return 1
  for line in (found.toArray.map fun (name, h) => s!"{module}\t{name}\t{(Nat.toDigits 16 h.toNat).foldl String.push ""}").qsort (· < ·) do
    IO.println line
  return 0
