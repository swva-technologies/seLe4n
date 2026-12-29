/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n
import SeLe4n.Platform.Staged
import SeLe4n.Testing.NoAllocationAnalysis
import SeLe4n.Testing.NoAllocationPins
import SeLe4n.Testing.NoAllocationWitnesses

/-!
# No kernel entry allocates, except at the sites pinned

WS-SX SX53.3 part 3.7.5.  A kernel entry makes no heap allocation (CLAUDE.md,
"A kernel entry allocates nothing"); the QEMU heap gate measures it on the
scenarios it drives, and this census reads it off the compiled code for every
path.

**The relation checked**: from every `@[export]` of the kernel image's modules
(the closure of `SeLe4n` and `SeLe4n.Platform.Staged`, without the testing
framework) other than the boot entries (`BootEntryContract.bootEntries`, whose
install allocates the kernel's state), every allocation site of a failing class
the compiled IR reaches (`NoAllocationAnalysis`) is a row of
`NoAllocationPins.pins`, counted by class and declaration, and every row still
holds with its count: the pin only shrinks.  Copy-if-shared sites are counted
and reported; they do not fail.  A callee the analysis cannot classify fails.
A `ByteArray.copySlice` is growth unless its declaration is a bounded overwrite
(`NoAllocationAnalysis.boundedOverwrites`), read off the compiled body and the
Lean type, whose bound argument keeps the copy inside its destination.  A
`UInt64.toNat` is `bignum` unless its declaration is a bounded conversion
(`NoAllocationAnalysis.boundedConversions`), read the same way, whose bound
argument keeps the word below `2 ^ 62` and so the number a scalar.

**The relation is tested, not the token**: each witness of
`NoAllocationWitnesses` is walked on its own and must show exactly the failing
classes its name states (a direct `copySlice`, and the overwrite's body under a
weaker or an optional bound, stay growth; the conversion outside its wrapper,
or under a bound past the limit, an optional one or none, stays `bignum`), and `reconcile` must refuse a planted row that is
missing, miscounted, stale or doubled.
-/

namespace SeLe4n.Testing.NoAllocationCensus

open Lean Elab Command
open SeLe4n.Testing.CompiledReachAnalysis SeLe4n.Testing.NoAllocationAnalysis

/-- The failing classes a walk from `root` alone finds, each once, sorted. -/
def classesFrom (all : Std.HashMap Name IR.Decl) (overwrites conversions : Std.HashSet Name)
    (root : Name) : List String :=
  let (_, s) := walk all #[root] overwrites conversions
  ((s.sites.filter (·.cls.fails)).toList.map (·.cls.label)).eraseDups.mergeSort (· ≤ ·)

/-- Each witness and the failing classes it must show. -/
def witnessClasses : List (Name × List String) :=
  let w := `SeLe4n.Testing.NoAllocationWitnesses
  [(w ++ `cleanWitness, []), (w ++ `freshWitness, ["fresh"]), (w ++ `reuseWitness, []),
   (w ++ `boxWitness, ["boxedWord", "fresh"]), (w ++ `pushWitness, ["arrayGrowth"]),
   (w ++ `bignumWitness, ["bignum"]), (w ++ `applyWitness, ["indirect"]),
   (w ++ `closureWitness, ["closure", "indirect"]),
   (w ++ `bigSubtractWitness, ["bignum"]), (w ++ `cachedPredicateWitness, ["indirect"]),
   (w ++ `listReadWitness, ["fresh"]), (w ++ `lastWitness, ["bignum", "fresh"]),
   (w ++ `boundedOverwriteWitness, []), (w ++ `directCopySliceWitness, ["arrayGrowth"]),
   (w ++ `weakBoundOverwriteWitness, ["arrayGrowth"]),
   (w ++ `optionalBoundOverwriteWitness, ["arrayGrowth"]),
   (w ++ `boundedConversionWitness, []), (w ++ `boundedConversionCallerWitness, []),
   (w ++ `unwrappedConversionWitness, ["bignum"]),
   (w ++ `largeBoundConversionWitness, ["bignum"]),
   (w ++ `unboundedConversionWitness, ["bignum"]),
   (w ++ `optionalBoundConversionWitness, ["bignum"])]

run_cmd Command.liftTermElabM do
  let env ← getEnv
  let all := allIRDecls env
  -- the bounded overwrite's type, elaborated, so the shape is read off the code
  let expected ← instantiateMVars (← Term.elabTerm
    (← `(∀ (src dst : ByteArray) (off : Nat), off + src.size ≤ dst.size → ByteArray)) none)
  let overwrites := boundedOverwrites env all expected
  let mut failures : Array String := #[]
  -- the bounded conversion's type, elaborated the same way
  let convTerm ← Term.elabTerm
    (← `(∀ (w : UInt64), w.toNat < (2 : Nat) ^ (62 : Nat) → Nat)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let expectedConv ← instantiateMVars convTerm
  let conversions := boundedConversions env all expectedConv
  unless conversions.contains `SeLe4n.wordToNatBounded ||
      conversions.contains `SeLe4n.wordToNatBounded._redArg do
    failures := failures.push "`SeLe4n.wordToNatBounded` is not read as a bounded conversion"
  -- the witnesses: each class found where it is and nowhere else
  for (w, want) in witnessClasses do
    unless all.contains w do
      throwError "no-allocation census: witness `{w}` has no IR; the census would assert nothing"
    let got := classesFrom all overwrites conversions w
    if got != want then failures := failures.push s!"witness {w}: found {got}, expected {want}"
  let (_, bs) := walk all #[`SeLe4n.Testing.NoAllocationWitnesses.boundedOverwriteWitness] overwrites
  unless bs.sites.any (fun x => x.cls == .copyIfShared && x.detail == "ByteArray.copySlice") do
    failures := failures.push "witness boundedOverwriteWitness: its copy was not found as copy-if-shared"
  let (_, rs) := walk all #[`SeLe4n.Testing.NoAllocationWitnesses.reuseWitness]
  unless rs.sites.any (·.cls == .copyIfShared) do
    failures := failures.push "witness reuseWitness: its reuse was not found as copy-if-shared"
  -- the reconciliation, on planted rows
  let r := reconcile #[("fresh", "a", 1), ("fresh", "b", 2)] #[("fresh", "b", 3), ("fresh", "c", 1)]
  unless r.size == 3 && r.any (·.startsWith "not pinned: fresh a") &&
      r.any (·.startsWith "pinned 3, found 2") && r.any (·.startsWith "pinned, no longer found: fresh c") do
    failures := failures.push s!"witness reconcile: {r}"
  unless (reconcile #[("fresh", "a", 1)] #[("fresh", "a", 1), ("fresh", "a", 1)]).size == 1 do
    failures := failures.push "witness reconcile: a doubled pin row passed"
  -- the kernel
  let roots := kernelEntries env
  if roots.isEmpty then
    throwError "no-allocation census: no kernel entry was derived; a failed derivation is not an empty one"
  let (seen, s) := walk all roots overwrites conversions
  for c in s.unclassified.toList.eraseDups do
    failures := failures.push s!"`{c}` has no IR body and `leafClass` does not classify it"
  failures := failures ++ reconcile (tally s.sites) NoAllocationPins.pins
  unless failures.isEmpty do
    throwError m!"no-allocation census: {failures.size} failure(s):\n" ++
      MessageData.joinSep (failures.toList.map toMessageData) "\n"
  let count (c : SiteClass) := (s.sites.filter (·.cls == c)).size
  let failing := SiteClass.all.filter (·.fails)
  logInfo m!"no-allocation census: {roots.size} kernel entries reach {seen.size} IR declarations; \
    pinned sites {", ".intercalate (failing.map fun c => s!"{c.label} {count c}")}; \
    copy-if-shared sites (reported) {count .copyIfShared}"

end SeLe4n.Testing.NoAllocationCensus
