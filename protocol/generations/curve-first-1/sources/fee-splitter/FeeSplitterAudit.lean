/-
  SPDX-License-Identifier: Apache-2.0
  Statement audit for the fee-splitter proof modules, run by build.sh. Compiling this module fails when
  any theorem declared in FeeSplitterProofs, FeeSplitterSource or FeeSplitterSanity
  1. depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (this rejects `sorryAx`);
  2. has a statement containing `∃ x, P x → Q x`, also under further `∃` (the vacuous shape of lean-amm #3: the
     witness can be chosen so that `P x` fails);
  3. has a hypothesis that the proof term never uses (a hypothesis that is not needed is either noise or a sign
     that the statement is not the one intended);
  (FeeSplitterRunWitness included when it is compiled) and when a specification theorem of FeeSplitterProofs or
  FeeSplitterSource lacks its sanity entries in
  FeeSplitterSanity: `witness_<name>` if it has a hypothesis (a kernel-checked instance where every hypothesis
  holds) and `negative_<name>` (a perturbed output on a concrete input for which the conclusion fails).
  Step lemmas (namespace `FeeSplitterSource.Step`) need a witness but no negative control: they restate one
  monadic step and are not specifications.
-/
import PerpUpCurveFirst.FeeSplitterSanity
import Lean

namespace PerpUpCurveFirst.FeeSplitterAudit

open Lean Meta Elab Command

def auditedModules : List Name :=
  [`PerpUpCurveFirst.FeeSplitterProofs, `PerpUpCurveFirst.FeeSplitterSource, `PerpUpCurveFirst.FeeSplitterSanity,
   `PerpUpCurveFirst.FeeSplitterRunWitness]

/-- Witnesses kept in FeeSplitterRunWitness.lean, which no build compiles by default (`build.sh --run-witness`).
    `#audit_fee_splitter` reports them as not checked; `#audit_fee_splitter_full` (at the end of that module)
    requires them. -/
def runWitnesses : List String := ["witness_crank_clears_reward", "witness_payOut_spec"]

def specModules : List Name :=
  [`PerpUpCurveFirst.FeeSplitterProofs, `PerpUpCurveFirst.FeeSplitterSource]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `∃ x, A → B` with `A` a proposition, looking through nested `∃` and `∧`-free bodies. -/
partial def existsImplies (e : Expr) : MetaM Bool := do
  match e.getAppFnArgs with
  | (``Exists, #[_, .lam n ty body bi]) =>
    withLocalDecl n bi ty fun x => do
      let b := body.instantiate1 x
      if b.isForall then
        let .forallE _ dom _ _ := b | return false
        if ← isProp dom then return true
      existsImplies b
  | _ =>
    -- Recurse into every subterm so the shape is found anywhere in the statement.
    let mut found := false
    for arg in e.getAppArgs do
      if ← existsImplies arg then found := true
    match e with
    | .forallE n ty body bi =>
      withLocalDecl n bi ty fun x => do
        return found || (← existsImplies ty) || (← existsImplies (body.instantiate1 x))
    | .lam n ty body bi =>
      withLocalDecl n bi ty fun x => existsImplies (body.instantiate1 x)
    | _ => return found

/-- Names of hypotheses (proposition-typed binders of the statement) that occur nowhere in the proof term. -/
def unusedHypotheses (info : TheoremVal) : MetaM (List Name) := do
  let arity := (← forallTelescope info.type fun xs _ => pure xs.size)
  lambdaBoundedTelescope info.value arity fun xs body => do
    let mut unused := []
    for i in [:xs.size] do
      let x := xs[i]!
      let decl ← x.fvarId!.getDecl
      unless ← isProp decl.type do continue
      let usedLater ← (xs.toList.drop (i + 1)).anyM fun y => do
        return (← y.fvarId!.getDecl).type.containsFVar x.fvarId!
      unless body.containsFVar x.fvarId! || usedLater do
        unused := decl.userName :: unused
    return unused

def hasHypothesis (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ => xs.anyM fun x => do isProp (← inferType x)

def audit (full : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let mut deferred : Array String := #[]
  let mut failures : Array String := #[]
  let mut audited := 0
  for (name, cinfo) in env.constants.toList do
    let .thmInfo info := cinfo | continue
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless auditedModules.contains modName do continue
    if name.isInternalDetail then continue
    -- Lemmas Lean generates for a structure constructor (`mk.inj`, `mk.injEq`, `mk.sizeOf_spec`) are not statements.
    if let some (.ctorInfo _) := env.find? name.getPrefix then continue
    audited := audited + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowedAxioms.contains ax do failures := failures.push s!"{name}: axiom {ax}"
    -- Statement predicates defined in the proof modules (such as `PayOutPost`) are unfolded first.
    let expanded ← liftCoreM <| deltaExpand info.type fun n =>
      (`PerpUpCurveFirst.FeeSplitterSource).isPrefixOf n || (`PerpUpCurveFirst.FeeSplitterProofs).isPrefixOf n
    let (shape, unused, hyp) ← liftTermElabM do
      return (← existsImplies expanded, ← unusedHypotheses info, ← hasHypothesis info.type)
    if shape then failures := failures.push s!"{name}: statement contains `∃ x, P → Q`"
    for h in unused do failures := failures.push s!"{name}: hypothesis {h} is not used by the proof"
    if specModules.contains modName && !isPrivateName name then
      let base := name.componentsRev.head!
      let isStep := (`PerpUpCurveFirst.FeeSplitterSource.Step).isPrefixOf name
      let witness := s!"witness_{base}"
      if hyp && !env.contains (`PerpUpCurveFirst.FeeSplitterSanity ++ Name.mkSimple witness) then
        if !full && runWitnesses.contains witness then deferred := deferred.push witness
        else failures := failures.push s!"{name}: no FeeSplitterSanity.{witness}"
      if !isStep && !env.contains (`PerpUpCurveFirst.FeeSplitterSanity ++ Name.mkSimple s!"negative_{base}") then
        failures := failures.push s!"{name}: no FeeSplitterSanity.negative_{base}"
  if audited == 0 then failures := failures.push "no theorem found in the audited modules"
  if failures.isEmpty then
    let scope := if full then "with run witnesses" else "per-build"
    let rest := if deferred.isEmpty then "" else s!"; NOT CHECKED (optional FeeSplitterRunWitness): {String.intercalate ", " deferred.toList}"
    logInfo m!"fee-splitter audit ({scope}): {audited} theorems, axioms within [propext, Classical.choice, Quot.sound], no ∃-implication statement, no unused hypothesis, every specification has its sanity entries{rest}"
  else
    throwError m!"fee-splitter audit failed:\n{String.intercalate "\n" failures.toList}"

elab "#audit_fee_splitter" : command => audit false
elab "#audit_fee_splitter_full" : command => audit true

#audit_fee_splitter

end PerpUpCurveFirst.FeeSplitterAudit
