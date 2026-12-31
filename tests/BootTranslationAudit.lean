-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Kernel.Architecture.BootTranslation
import SeLe4n.Kernel.Architecture.PerCoreLayout
import SeLe4n.Kernel.Architecture.ExceptionLevel

/-!
# Audit of the boot table seam's compiled code

The HAL calls `lean_boot_table_word` before translation is enabled and before
Lean's library initialization runs, and `lean_timer_interrupt_line` on every
interrupt, on a core that may not have initialized Lean yet (WS-VZ VZ1.6).  So the code it reaches may only be
machine-word arithmetic and calls to more such code: a constant would read the
0 an initializer has not yet replaced, and an allocation, a boxed value, a
closure or a reference count would reach a runtime that does not exist yet.

Elaborating this file fails unless every compiled function the export reaches
is of that form, read from the form Lean's compiler turns into C.  Anything it
does not recognise is refused, so it fails closed.  Three planted functions,
one per way the seam could go wrong, must each be refused first, so the audit
is known to refuse.  The executable built from this file prints the count; the
checks run when it is built.
-/

namespace SeLe4n.Testing.BootTranslationAudit

open Lean IR

/-- The machine-word operations the seam may use.  Conversions to and from
unbounded numbers are left out: a large one is an object. -/
def wordOperations : List Name :=
  [``UInt64.add, ``UInt64.sub, ``UInt64.mul, ``UInt64.div, ``UInt64.mod,
   ``UInt64.land, ``UInt64.lor, ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.shiftRight,
   ``UInt64.complement, ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe]

/-- Why an expression may not be in the seam, if it may not.  Calls are judged
by the walk. -/
def refusedExpr? : IR.Expr → Option String
  | .fap _ _ => none
  | .lit (.num _) => none
  | .lit (.str _) => some "holds a string"
  | .ctor .. | .reuse .. => some "builds an object"
  | .reset .. | .isShared _ => some "asks for a reference count"
  | .proj .. | .uproj .. | .sproj .. => some "reads a field of an object"
  | .pap .. => some "builds a closure"
  | .ap .. => some "calls a closure"
  | .box .. | .unbox _ => some "boxes a value"

/-- Everything a body may not contain but does, and every function it calls. -/
partial def scan : FnBody → List String × List Name
  | .vdecl _ ty e b =>
    let (w, c) := scan b
    let tyWhy := if ty.isScalar then [] else [s!"declares a value of type {ty}"]
    let callee := match e with | .fap f _ => [f] | _ => []
    ((refusedExpr? e).toList ++ tyWhy ++ w, callee ++ c)
  | .jdecl _ ps v b =>
    let (w₁, c₁) := scan v
    let (w₂, c₂) := scan b
    let psWhy := if ps.all (·.ty.isScalar) then [] else ["takes an object at a join point"]
    (psWhy ++ w₁ ++ w₂, c₁ ++ c₂)
  | .case _ _ _ alts => alts.toList.foldl (fun (w, c) alt =>
      let (w', c') := scan alt.body
      (w ++ w', c ++ c')) ([], [])
  | .ret _ | .jmp .. | .unreachable => ([], [])
  | .inc .. | .dec .. | .del .. => (["changes a reference count"], [])
  | .set .. | .setTag .. | .uset .. | .sset .. => (["writes to an object"], [])

/-- Walk the compiled code `root` reaches: the functions read and the reasons
each is refused.  A callee is a word operation, or a function compiled in
`home` with a scalar signature and at least one parameter (a nullary one is a
constant an initializer sets), whose body is walked in turn.  Anything else is
refused: an unknown primitive, a function of another module, an uncompiled
name. -/
partial def audit (env : Environment) (home : Name) (root : Name) : Nat × Array String := Id.run do
  let mut seen : NameSet := {}
  let mut work : List Name := [root]
  let mut why : Array String := #[]
  while true do
    match work with
    | [] => break
    | f :: rest =>
      work := rest
      if seen.contains f || wordOperations.contains f then continue
      seen := seen.insert f
      match findEnvDecl env f with
      | none => why := why.push s!"{f} has no compiled form"
      | some (.extern ..) => why := why.push s!"{f} is a primitive the seam may not call"
      | some (.fdecl (xs := xs) (type := ty) (body := b) ..) =>
        let module := match env.getModuleIdxFor? f with
          | some i => env.header.moduleNames[i.toNat]!
          | none => env.mainModule
        if module != home then
          why := why.push s!"{f} is compiled outside {home}"
        if xs.isEmpty then
          why := why.push s!"{f} is a constant, set only by Lean's initializer"
        unless ty.isScalar && xs.all (·.ty.isScalar) do
          why := why.push s!"{f} takes or returns an object"
        let (w, c) := scan b
        why := why ++ (w.map (s!"{f} " ++ ·)).toArray
        work := c ++ work
  return (seen.size, why)

/-- A constant: the module initializer computes it, so before initialization
it reads 0. -/
def plantedConstant : UInt64 := (List.range 40).foldl (fun a n => a + n.toUInt64) 0

/-- Reads that constant. -/
def plantedReadsConstant (x : UInt64) : UInt64 := x + plantedConstant

/-- Sums a list it is given. -/
def plantedSum (l : List UInt64) : UInt64 := l.foldl (· + ·) 0

/-- Builds a list cell to sum. -/
def plantedAllocates (x : UInt64) : UInt64 := plantedSum [x, x]

/-- A literal the compiler extracts as a closed term, set by the initializer:
the shape the seam itself first had. -/
def plantedClosedTerm (x : UInt64) : UInt64 := x + UInt64.ofNat UInt64.size.pred

/-- The module the planted functions are compiled in. -/
def plantedHome : Name := `tests.BootTranslationAudit

-- Each planted function is refused, so the audit can refuse.
run_cmd do
  let env ← getEnv
  for (f, reason) in [(``plantedReadsConstant, "set only by Lean's initializer"),
      (``plantedAllocates, "builds an object"), (``plantedClosedTerm, "set only by Lean's initializer")] do
    let (n, why) := audit env (env.mainModule) f
    if n = 0 then throwError m!"the audit read nothing from {f}"
    unless why.any (fun w => (w.splitOn reason).length > 1) do
      throwError m!"the audit does not refuse {f} for what it plants ({reason}): {why}"
  logInfo m!"boot table seam audit: 3 planted functions refused"

-- The seam itself: everything it reaches is words.
run_cmd do
  let env ← getEnv
  let home := `SeLe4n.Kernel.Architecture.BootTranslation
  let root := ``SeLe4n.Kernel.Architecture.BootTranslation.bootTableWordExport
  unless isExport env root do throwError m!"{root} is not exported"
  let (n, why) := audit env home root
  if n = 0 then throwError m!"the audit read nothing from {root}"
  unless why.isEmpty do
    throwError m!"boot table seam audit failed:\n{"\n".intercalate why.toList}"
  logInfo m!"boot table seam audit: {n} functions, words only"

-- WS-VZ VZ1.6: the timer-line seam, which the HAL calls on every interrupt, on
-- a core that may not have initialized Lean yet, under the same rule.
run_cmd do
  let env ← getEnv
  let home := `SeLe4n.Kernel.Architecture.ExceptionLevel
  let root := ``SeLe4n.Kernel.Architecture.timerInterruptLineOfField
  unless isExport env root do throwError m!"{root} is not exported"
  let (n, why) := audit env home root
  if n = 0 then throwError m!"the audit read nothing from {root}"
  unless why.isEmpty do
    throwError m!"timer line seam audit failed:\n{"\n".intercalate why.toList}"
  logInfo m!"timer line seam audit: {n} functions, words only"

-- The per-core range seams, which the HAL calls on the boot core after boot and
-- before it starts any other core, under the same rule: a seam that read a
-- constant or built an object would tie the range to the Lean runtime's state.
run_cmd do
  let env ← getEnv
  let home := `SeLe4n.Kernel.Architecture.PerCoreLayout
  let mut total := 0
  for root in [``SeLe4n.Kernel.Architecture.PerCoreLayout.slotStrideExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.rangeBytesExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.rangeBlocksExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.rangeBaseExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.slotAddressExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.sharedAddressExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.tableAddressExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.perCoreTableWordExport,
      ``SeLe4n.Kernel.Architecture.PerCoreLayout.perCoreBlockDescriptorExport] do
    unless isExport env root do throwError m!"{root} is not exported"
    let (n, why) := audit env home root
    if n = 0 then throwError m!"the audit read nothing from {root}"
    unless why.isEmpty do
      throwError m!"per-core range seam audit failed:\n{"\n".intercalate why.toList}"
    total := total + n
  logInfo m!"per-core range seam audit: 9 seams, {total} functions, words only"

end SeLe4n.Testing.BootTranslationAudit

/-- The checks run when this file is elaborated; running it only says so. -/
def main : IO Unit :=
  IO.println "boot table seam audit: PASS (checked when built)"
