module
import Lean

/-!
# Local checks on the independent proof environment

Read the proof module and the frozen proposition definitions in separate
environments. Check syntactic equality of the kernel expressions and
record dependencies from types and values. Neither environment needs an
object file for the challenge. This is a local diagnostic alongside the
per-module Lean kernel replay.

The disjoint-environment technique follows the statement kit's Inspect
diagnostic. The reference side consists entirely of definitions and the
automatically generated instance proof.
-/

open Lean

private def targets := [
  `AbelChebyshev.theoremA, `AbelChebyshev.theoremB,
  `AbelChebyshev.theoremC, `AbelChebyshev.corollary33]

private def permitted := [`propext, `Classical.choice, `Quot.sound]

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def lookup (env : Environment) (key : Name) : IO ConstantInfo := do
  let some c := env.find? key | throw (IO.userError s!"missing declaration {key}")
  return c

private def dataFor (env : Environment) (key : Name) : IO ModuleData := do
  let some i := env.getModuleIdx? key | throw (IO.userError s!"missing module {key}")
  return env.header.moduleData[i.toNat]!

private def projectModule (key : Name) : Bool := key == `Solution || (`Abel).isPrefixOf key

private def proofModules (env : Environment) : IO Unit := do
  let mods := env.header.moduleNames
  for m in [`Challenge, `Audit, `Expected] do
    ensure (!mods.contains m) s!"forbidden dependency {m}"
  let ours := mods.filter projectModule
  let mut count := 0
  let mut thms := 0
  for m in ours do
    let md ← dataFor env m
    ensure md.isModule s!"unexpected non-module {m}"
    for c in md.constants do
      ensure (!c.isAxiom && !c.isUnsafe) s!"unexpected declaration {c.name}"
      if c.isPartial then
        let .str parent "_unsafe_rec" := c.name | throw (IO.userError s!"unexpected partial {c.name}")
        let base ← lookup env parent
        ensure (!base.isPartial && !base.isUnsafe) s!"invalid recursion parent {parent}"
        IO.println s!"Compiler-generated recursion companion {c.name}"
      ensure (!c.type.hasSorry && !(c.value? true).any Expr.hasSorry) s!"hole in {c.name}"
      count := count + 1
      if let .thmInfo _ := c then thms := thms + 1
  IO.println s!"Local modules {ours.size}, declarations {count}, theorem declarations {thms}"
  IO.println "No project axiom, unsafe declaration or placeholder in a type or body."
  IO.println "No import of Challenge, Audit or Expected in the proof environment."

private def checkShared (env ref : Environment) : IO Unit := do
  let common ← dataFor env `Abel.Definitions
  let mirror ← dataFor ref `Expected
  ensure (common.imports.map (·.module) == mirror.imports.map (·.module))
    "common definition imports differ"
  ensure (common.constants.size + targets.length == mirror.constants.size)
    "unexpected declaration count in the reference"
  let mut definitions := 0
  let mut generated := 0
  for c in common.constants do
    let d ← lookup ref c.name
    ensure (Expr.equal c.type d.type && c.levelParams == d.levelParams)
      s!"type mismatch in {c.name}"
    match c, d with
    | .defnInfo a, .defnInfo b =>
      ensure (Expr.equal a.value b.value) s!"body mismatch in {a.name}"
      definitions := definitions + 1
    | .thmInfo a, .thmInfo b =>
      ensure (Expr.equal a.value b.value && !a.value.hasSorry) s!"instance mismatch in {a.name}"
      generated := generated + 1
    | _, _ => throw (IO.userError s!"unexpected shared declaration {c.name}")
    IO.println s!"Identical type and body {c.name}"
  ensure (definitions == 26 && generated == 1) "unexpected shared declaration counts"
  IO.println s!"Shared definitions {definitions}, generated proofs {generated}"

private def inspectClosure (env : Environment) (name : Name) (roots : Array Name)
    (typeOnly : Bool) : IO Unit := do
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut localMods : NameSet := {}
  let mut axioms : NameSet := {}
  let mut localCount := 0
  while !pending.isEmpty do
    let key := pending.back!
    pending := pending.pop
    if seen.contains key then continue
    seen := seen.insert key
    let c ← lookup env key
    if let some idx := env.getModuleIdxFor? key then
      let m := env.header.moduleNames[idx.toNat]!
      if projectModule m then
        localCount := localCount + 1
        localMods := localMods.insert m
        if typeOnly then
          ensure (m == `Abel.Definitions) s!"non-definition module {m} reached by type {name}"
    ensure (!c.isUnsafe && !c.isPartial) s!"nonlogical dependency {key} reached by {name}"
    if targets.contains key then used := used.insert key
    if c.isAxiom then
      ensure (permitted.contains key) s!"unexpected axiom {key} reached by {name}"
      axioms := axioms.insert key
    for dep in c.getUsedConstantsAsSet do
      if !seen.contains dep then pending := pending.push dep
    if let .recInfo recursor := c then
      for rule in recursor.rules do
        for dep in rule.rhs.getUsedConstants do
          if !seen.contains dep then pending := pending.push dep
  let scope := if typeOnly then "type" else "type and proof"
  IO.println s!"  {scope}, reachable constants {seen.size}, local {localCount}, project modules {localMods.size}"
  IO.println s!"  Axioms {axioms.toList}, principal declarations referenced {used.toList}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Solution}] {}
  let ref ← importModules #[{module := `Expected}] {}
  proofModules env
  checkShared env ref
  let md ← dataFor env `Solution
  for name in targets do
    ensure (md.constNames.contains name) s!"missing target in Solution {name}"
    let .thmInfo t ← lookup env name | throw (IO.userError s!"not a theorem {name}")
    let goal := `AbelChebyshev.Expected ++ name.getString!.toName
    let .defnInfo d ← lookup ref goal | throw (IO.userError s!"missing reference {goal}")
    ensure (d.type.isProp && t.levelParams == d.levelParams && Expr.equal t.type d.value)
      s!"target expression mismatch {name}"
    IO.println s!"Identical target expression {name}"
    inspectClosure env name t.type.getUsedConstants true
    inspectClosure env name (t.type.getUsedConstants ++ t.value.getUsedConstants) false
  IO.println "All four target type and proof diagnostics passed. No partial or unsafe dependencies."
