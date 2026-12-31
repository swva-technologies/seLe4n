/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Testing.NarrowLiteral
import SeLe4n.Testing.NarrowLiteralWitnesses
open Lean SeLe4n.Testing.NarrowLiteral

/-!
# The narrow-literal gate

Fails on any numeral a kernel declaration gives a fixed-width type that the
type cannot hold (`SeLe4n.Testing.NarrowLiteral`): Lean reads it modulo the
width, without a warning.  The kernel is every declaration of a `SeLe4n` module
outside `SeLe4n.Testing` in the reachability census's import closure (the
kernel with its staged platform, built in Tier 1); nothing is pinned, so the
count is zero.  The gate also fails unless it reports every planted
`…Wrapped` witness (`SeLe4n.Testing.NarrowLiteralWitnesses`) and no `…Fits`
one.  `--print` lists what it reads past its width with each declaration.
-/

/-- The module whose import closure is the kernel the gate reads. -/
def censusModule : Name := `SeLe4n.Testing.KernelTransitionReachabilityCensus

/-- The planted witnesses' module. -/
def witnessModule : Name := `SeLe4n.Testing.NarrowLiteralWitnesses

/-- The witnesses the gate must report, by their names' last component. -/
def wrappedWitnesses : List String :=
  ["word32Wrapped", "comparisonWrapped", "byteWrapped", "word64Wrapped", "finWrapped",
   "objIdWrapped", "threadIdWrapped", "ofNatWrapped", "domainWrapped"]

/-- The witnesses the gate must not report. -/
def fittingWitnesses : List String := ["word32Fits", "word64Fits", "objIdFits"]

/-- Every declaration of the modules `keep` selects, with the numerals past
their width it holds, where it holds any, after the number of declarations
read. -/
def findings (env : Environment) (keep : Name → Bool) :
    Nat × Array (Name × Name × Array (String × Nat)) := Id.run do
  let mut out := #[]
  let mut read := 0
  for (nm, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? nm | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless keep mod do continue
    read := read + 1
    let hits := constantNumerals env ci
    unless hits.isEmpty do out := out.push (mod, nm, hits)
  return (read, out)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := censusModule }, { module := witnessModule }] {}
  let (read, kernel) := findings env fun m =>
    (`SeLe4n).isPrefixOf m && !(`SeLe4n.Testing).isPrefixOf m
  let (_, planted) := findings env (· == witnessModule)
  let mut failures : Array String := #[]
  -- a kernel the import did not reach would pass with nothing read
  if read < 10000 then failures := failures.push s!"only {read} kernel declarations read"
  for (mod, nm, hits) in kernel do
    failures := failures.push s!"{mod} {nm}: numerals past their type's width {hits.toList}"
  let reported := planted.map fun (_, nm, _) => nm
  for w in wrappedWitnesses do
    unless reported.contains (witnessModule ++ w.toName) do
      failures := failures.push s!"planted witness {w} is not reported"
  for w in fittingWitnesses do
    if reported.contains (witnessModule ++ w.toName) then
      failures := failures.push s!"witness {w} fits its type and is reported"
  if args.contains "--print" then
    for (mod, nm, hits) in kernel ++ planted do IO.println s!"{mod} {nm}: {hits.toList}"
  IO.println s!"kernel declarations read: {read}; with a numeral past its width: {kernel.size}; planted witnesses reported: {reported.size}"
  if failures.isEmpty then
    IO.println "narrow-literal gate: no kernel numeral past its type's width; every witness reported"
    return 0
  for f in failures do IO.eprintln f
  return 1
