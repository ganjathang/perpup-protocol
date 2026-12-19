/-
  SPDX-License-Identifier: Apache-2.0
  The authoritative audit of the Launch proof modules, by environment inspection (imports only Lean).

  `#launch_proof_audit` fails unless, for the module it runs in and every imported `PerpUpCurveFirst.LaunchProofs.*`
  module:
  - membership is exact: the imported proof modules plus the running module are exactly the `.lean` files in
    `PerpUpCurveFirst/LaunchProofs/` of the working directory (check.sh runs Lean from the stage root);
  - every constant's axioms, collected transitively, are within `propext`, `Classical.choice`, `Quot.sound` (this
    rejects `sorryAx`, the `native_decide` axiom and any hidden axiom, also behind instances or definitions);
  - no constant is an `axiom`, an `opaque`, `unsafe`, `@[implemented_by]` or `@[extern]`;
  - no theorem concludes `∃ x, P x → Q x` after its universally quantified premises (the vacuity shape of
    a statement that any x with ¬P x satisfies), detected on the elaborated type, whatever the spelling.
-/
import Lean

open Lean Elab Command Meta

namespace PerpUpCurveFirst.LaunchProofs.AuditCore

def proofPrefix : Name := `PerpUpCurveFirst.LaunchProofs

/-- `∃ x, (P x → Q x)` as the conclusion of `ty` after its ∀-premises. -/
def existsImplication (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ body => do
    let body ← whnfR body
    match body.getAppFnArgs with
    | (``Exists, #[_, f]) =>
      lambdaTelescope f fun _ inner => do
        let inner ← whnfR inner
        return inner.isForall && !inner.bindingBody!.hasLooseBVars
    | _ => return false

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Findings for one constant. -/
def auditConst (env : Environment) (nm : Name) (ci : ConstantInfo) : CommandElabM (Array String) := do
  let mut out : Array String := #[]
  match ci with
  | .axiomInfo _ => out := out.push s!"{nm} is an axiom declaration"
  | .opaqueInfo _ => out := out.push s!"{nm} is an opaque declaration"
  | _ => pure ()
  if ci.isUnsafe then out := out.push s!"{nm} is unsafe"
  if (Compiler.implementedByAttr.getParam? env nm).isSome then out := out.push s!"{nm} has implemented_by"
  if isExtern env nm then out := out.push s!"{nm} is extern"
  let axs ← liftCoreM (collectAxioms nm)
  for a in axs do
    unless allowed.contains a do out := out.push s!"{nm} depends on axiom {a}"
  if let .thmInfo t := ci then
    if ← liftTermElabM (existsImplication t.type) then
      out := out.push s!"{nm} concludes an existential followed by an implication"
  return out

/-- Runs the audit; returns (modules, theorems) or throws. -/
def run : CommandElabM (Nat × Nat) := do
  let env ← getEnv
  let mut findings : Array String := #[]
  let mut imported : Array Name := #[]
  let mut theorems := 0
  -- Imported proof modules.
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless proofPrefix.isPrefixOf mod do continue
    imported := imported.push mod
    for nm in env.header.moduleData[i]!.constNames do
      if let some ci := env.find? nm then
        if ci matches .thmInfo _ then theorems := theorems + 1
        findings := findings ++ (← auditConst env nm ci)
  -- Constants of the running module.
  for (nm, ci) in env.constants.map₂.toList do
    if ci matches .thmInfo _ then theorems := theorems + 1
    findings := findings ++ (← auditConst env nm ci)
  -- Exact membership against the files on disk.
  let dir : System.FilePath := "PerpUpCurveFirst" / "LaunchProofs"
  let entries ← dir.readDir
  let onDisk := entries.filterMap fun e =>
    if e.fileName.endsWith ".lean" then some (proofPrefix ++ Name.mkSimple (e.path.fileStem.getD "")) else none
  let expected := imported.push env.mainModule
  for m in onDisk do
    unless expected.contains m do findings := findings.push s!"proof file {m} is not imported by the audit"
  for m in expected do
    unless onDisk.contains m do findings := findings.push s!"module {m} has no file in {dir}"
  unless findings.isEmpty do
    throwError m!"Launch proof audit failed:\n{String.intercalate "\n" findings.toList}"
  return (expected.size, theorems)

end PerpUpCurveFirst.LaunchProofs.AuditCore

/-- See the module header. Prints one summary line on success. -/
elab "#launch_proof_audit" : command => do
  let (m, t) ← PerpUpCurveFirst.LaunchProofs.AuditCore.run
  logInfo m!"launch proofs: {t} theorems in {m} modules (including generated helper lemmas), axioms within [propext, Classical.choice, Quot.sound], no axiom/opaque/unsafe/implemented_by/extern declarations, no ∃-implication conclusions, module set equals the files on disk"
