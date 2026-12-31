/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n
import SeLe4n.Platform.Staged
import SeLe4n.Testing.DeclarationKind
import SeLe4n.Testing.LoopAnalysis
import SeLe4n.Testing.LoopBounds
import SeLe4n.Testing.LoopWitnesses

/-!
# Every loop of the compiled kernel states its bound

A kernel entry that runs as long as a user program can make it holds every core
that waits on it.  This census finds every loop the kernel entries reach
(`LoopAnalysis.loopsFrom`, over the IR the kernel is compiled from) and requires
each to be a row of `LoopBounds.bounds`: a new loop fails until it is given a
bound, and a row whose loop is gone fails until it is deleted.

**What is checked**: that the set of loops is the set of rows, and that the
constant a `turns` row names is a number the kernel defines.  That the loop
turns at most that often is proven beside the loop or read in review; the
census does not prove it.

**The relation is tested, not the token**: the witnesses are a loop, a cycle of
two declarations, a loop closed through a closure and a declaration with none,
and the comparison must refuse a missing, a stale and a doubled row.
-/

namespace SeLe4n.Testing.LoopBoundCensus

open Lean Elab Command
open SeLe4n.Testing.LoopAnalysis SeLe4n.Testing.LoopBounds
open SeLe4n.Testing.NoAllocationAnalysis SeLe4n.Testing.CompiledReachAnalysis

/-- Where the loops found and the rows differ, both ways. -/
def reconcileLoops (found rows : Array String) : Array String := Id.run do
  let want : Std.HashSet String := rows.foldl (·.insert ·) {}
  let got : Std.HashSet String := found.foldl (·.insert ·) {}
  let mut out := #[]
  if want.size != rows.size then out := out.push "a loop is listed twice"
  for l in found do
    unless want.contains l do out := out.push s!"no bound stated: {l}"
  for l in rows do
    unless got.contains l do out := out.push s!"listed, no longer a loop: {l}"
  return out

/-- Whether `n` is a number the kernel's modules define. -/
def isNumber (env : Environment) (n : Name) : Bool :=
  (env.find? n).any fun c =>
    DeclarationKind.bodyBearing c && (c.type.isConstOf ``Nat || c.type.isConstOf ``UInt64)

/-- Each witness and the loops it must show. -/
def witnessLoops : List (Name × Array String) :=
  let w := `SeLe4n.Testing.LoopWitnesses
  [(w ++ `straight, #[]),
   (w ++ `countDown, #["SeLe4n.Testing.LoopWitnesses.countDown"]),
   (w ++ `ping, #["SeLe4n.Testing.LoopWitnesses.ping <-> SeLe4n.Testing.LoopWitnesses.pong"]),
   (w ++ `viaClosure, #["SeLe4n.Testing.LoopWitnesses.handed <-> SeLe4n.Testing.LoopWitnesses.viaClosure"])]

run_cmd Command.liftTermElabM do
  let env ← getEnv
  let all := allIRDecls env
  let mut failures : Array String := #[]
  for (w, want) in witnessLoops do
    unless all.contains w do
      throwError "loop-bound census: witness `{w}` has no IR; the census would assert nothing"
    let got := loopsFrom all #[w]
    if got != want then failures := failures.push s!"witness {w}: found {got}, expected {want}"
  unless (reconcileLoops #["a", "b"] #["b", "c"]).size == 2 &&
      (reconcileLoops #["a"] #["a", "a"]).size == 1 && (reconcileLoops #["a"] #["a"]).isEmpty do
    failures := failures.push "witness reconcileLoops: a missing, stale or doubled row passed"
  let entries := kernelEntries env
  if entries.isEmpty then
    throwError "loop-bound census: no kernel entry was derived; a failed derivation is not an empty one"
  -- WS-UC UC10: the region externs' builders run inside the entries that call
  -- the externs, so their loops are the entries' loops.  `kernelEntries` leaves
  -- the builders out (the allocation census walks them on its own), so they are
  -- added here, and each must be found.
  let builders := regionBuilders env
  unless builders.size == regionExterns.length do
    throwError "loop-bound census: a region extern's builder was not found; its loops would go unread"
  let roots := entries ++ builders
  let found := loopsFrom all roots
  if found.isEmpty then
    throwError "loop-bound census: no loop was found; the kernel has loops, so the search is broken"
  for (b, _) in bounds do
    if let .turns n := b then
      unless isNumber env n do failures := failures.push s!"`{n}` is not a number the kernel defines"
  failures := failures ++ reconcileLoops found (bounds.flatMap (·.2)).toArray
  unless failures.isEmpty do
    throwError m!"loop-bound census: {failures.size} failure(s):\n" ++
      MessageData.joinSep (failures.toList.map toMessageData) "\n"
  let owed := (bounds.filter (·.1 == .owed)).flatMap (·.2)
  logInfo m!"loop-bound census: {roots.size} kernel entries reach {found.size} loops, each with its \
    bound; {owed.length} of them are owed one a user program cannot stretch"

end SeLe4n.Testing.LoopBoundCensus
