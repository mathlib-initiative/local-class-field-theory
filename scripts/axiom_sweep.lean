/-
Kernel-level axiom sweep for the `LocalClassFieldTheory` project.

This is the honesty check of the CI gate: it recomputes, for every declaration
*defined in a project module* (defining module name has component-wise prefix
`LocalClassFieldTheory`), the exact set of kernel axioms that `#print axioms`
would report (via `Lean.collectAxioms`), and fails if any axiom falls outside the
allowed whitelist.

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, and `sorryAx`.
`sorryAx` is deliberately allowed: it is the footprint of the counted
blueprint-scaffold `sorry`s. Anything else — a sneaked-in `axiom foo : ...`, or
the `Lean.ofReduceBool` / `Lean.trustCompiler` pulled in by `native_decide` — is a
VIOLATION.

Modules from the `cft` package (`CFT.*`) and Mathlib (`Mathlib.*`, `Lean.*`, …)
are NOT project modules and are excluded from the sweep.

Invocation (from the repo root):

    lake env lean --run scripts/axiom_sweep.lean

Exits 0 on PASS, non-zero on FAIL, so a bash gate can branch on `$?`.
-/
import Lean

open Lean

namespace AxiomSweep

/-- The project module prefix. Only declarations whose *defining module* has this
as a component-wise `Name` prefix are swept. -/
def projPrefix : Name := `LocalClassFieldTheory

/-- Axioms that are allowed to appear in project declarations.
`sorryAx` is whitelisted (counted blueprint scaffold); everything else outside this
list is a violation. -/
def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

/-- The names of all declarations whose defining module has prefix `projPrefix`.
Uses the environment's module-index-for-decl API (`getModuleIdxFor?`) and maps the
index to a module name via the environment header. -/
def projectDecls (env : Environment) : Array Name :=
  let moduleNames := env.header.moduleNames
  env.constants.fold (init := #[]) fun acc declName _ =>
    match env.getModuleIdxFor? declName with
    | some idx =>
      if h : idx.toNat < moduleNames.size then
        if projPrefix.isPrefixOf moduleNames[idx.toNat] then acc.push declName else acc
      else acc
    | none => acc

/-- Result of the sweep. -/
structure Report where
  scanned    : Nat
  sorryUses  : Nat
  /-- `(declaration, offending axiom)` pairs. -/
  violations : Array (Name × Name)

/-- Run the sweep against the current environment. -/
def runSweep : CoreM Report := do
  let env ← getEnv
  let decls := projectDecls env
  let mut sorryUses := 0
  let mut violations : Array (Name × Name) := #[]
  for declName in decls do
    let axs ← collectAxioms declName
    if axs.contains ``sorryAx then
      sorryUses := sorryUses + 1
    for ax in axs do
      unless allowedAxioms.contains ax do
        violations := violations.push (declName, ax)
  return { scanned := decls.size, sorryUses := sorryUses, violations := violations }

end AxiomSweep

open AxiomSweep in
def main : IO UInt32 := do
  -- Initialize the search path from the ambient `LEAN_PATH` (set by `lake env`) so the
  -- prebuilt project / dependency oleans are found without a rebuild.
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := projPrefix }] (opts := {})
  let coreCtx : Core.Context := { fileName := "scripts/axiom_sweep.lean", fileMap := default }
  let coreState : Core.State := { env := env }
  let (report, _) ← (runSweep.toIO coreCtx coreState)
  if report.violations.isEmpty then
    IO.println s!"AXIOM SWEEP PASS — {report.scanned} project decls scanned, {report.sorryUses} use sorryAx"
    return 0
  else
    IO.eprintln s!"Axiom whitelist: {AxiomSweep.allowedAxioms}"
    for (declName, ax) in report.violations do
      IO.eprintln s!"VIOLATION: {declName} → {ax}"
    IO.eprintln s!"AXIOM SWEEP FAIL — {report.violations.size} disallowed axiom dependency(ies) across {report.scanned} project decls scanned"
    return 1
