/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Testing.CompiledReachAnalysis
import SeLe4n.Testing.DeclarationKind
open Lean IR

/-!
# The Lean source compiled into the kernel image

The compiled-reach gate (`tests/CompiledReachGate.lean`) decides which IR
declarations the kernel image's roots reach.  This module turns that set back
into source: each reached IR declaration is folded to the source declaration
its code was written in, and each source declaration of the listed modules is
reported once, with the lines Lean recorded for it (`DeclarationRanges`).
`scripts/kernel_image_report.py` publishes the listing with the image's size,
so a figure about how much Lean the image carries is a count over these
ranges rather than over the whole tree.

The fold is `baseOf` (the gate's own: a specialisation to the function it
specialises, `_redArg`, `_lam_N`, `_boxed`, `_closed_N` and the like to the
enclosing constant), and then, for a constant the elaborator generated without
a source range of its own (a `match_N` matcher, a `proof_N` auxiliary), the
nearest enclosing constant that has one.  A reached declaration that folds to
nothing with a range is a failure, never a silent omission.
-/

namespace SeLe4n.Testing.CompiledSourceListing
open SeLe4n.Testing.CompiledReachAnalysis SeLe4n.Testing.DeclarationKind

/-- The index of the module holding each IR declaration of the environment,
and whether the declaration has a compiled body (an `@[extern]` declaration
has none: the HAL or the runtime supplies it). -/
def irModuleIdx (env : Environment) : Std.HashMap Name (Nat × Bool) := Id.run do
  let mut m : Std.HashMap Name (Nat × Bool) := {}
  for i in [0:env.header.moduleNames.size] do
    for d in declMapExt.getModuleEntries env i do
      m := m.insert d.name (i, match d with | .fdecl .. => true | .extern .. => false)
  return m

/-- The name enclosing `n`: its last component dropped.  A hygienic name
(`initFn._@.M._hyg.2`, which an `initialize` declares) keeps its macro scopes
after any suffix the compiler appends (`initFn._closed_0._@.M._hyg.2`), so its
enclosing name drops the last component before the scopes and keeps them. -/
def enclosingName? (n : Name) : Option Name :=
  let drop (m : Name) : Option Name := match m with
    | .str p _ | .num p _ => if p.isAnonymous then none else some p
    | .anonymous => none
  if n.hasMacroScopes then
    let v := extractMacroScopes n
    (drop v.name).map fun p => { v with name := p }.review
  else drop n

/-- The nearest constant at or enclosing `b` that has a source range, with
that range. -/
partial def rangedOwner (b : Name) : CoreM (Option (Name × DeclarationRanges)) := do
  if let some r ← findDeclarationRanges? b then return some (b, r)
  match enclosingName? b with
  | some p => rangedOwner p
  | none => return none

/-- A source declaration whose compiled code the kernel image's roots reach,
with the 1-based, inclusive lines of its declaration in its module's file. -/
structure SourceDecl where
  /-- the declaration -/
  name : Name
  /-- the module that declares it -/
  module : Name
  /-- the first line of the declaration -/
  startLine : Nat
  /-- the last line of the declaration -/
  endLine : Nat
  /-- listed only because the compiler inlined its body into reached code: no
  reached IR declaration folds to it.  The before-optimisation derivation can
  name a definition whose inlined copy the optimiser then dropped, so these
  entries may run slightly high -/
  inlined : Bool

/-- The compiled source listing of a reached set. -/
structure CompiledSource where
  /-- the roots reachability started from -/
  roots : Array Name
  /-- every IR declaration the roots reach -/
  reached : Nat
  /-- the reached IR declarations whose code was written outside the `SeLe4n`
  package: those a library module holds, and the library functions the
  compiler specialised at a kernel call site, which the kernel's module holds -/
  outsidePackage : Nat
  /-- the source declarations of the listed modules, each once, in module and
  line order -/
  decls : Array SourceDecl
  /-- reached declarations the listing could not place -/
  failures : Array String

/-- The listing of `reach` (the IR declarations `roots` reach), over the
`SeLe4n` package's modules `listed` accepts, of the reached declarations
with a compiled body (a reached `@[extern]` declaration is the HAL's code, and
only its adapter, if reached, is Lean's).  A reached declaration whose
source lies outside the package is counted, not listed; one of an unlisted
package module (the testing framework) is left out; one that folds to no
ranged constant, or to a constant of an unlisted package module, is a
failure.

`inlined` holds the constants the reached code names before optimisation
(`namedBeforeOptimisation` over the reached declarations' constants, as the
gate derives its compiler-derived class): the definitions the compiler
inlined or specialised into the reached code, which no reached IR declaration
names once optimised.  Each such definition of a listed module is listed too,
under the same fold; constructors, types and theorems compile to no code of
their own and are not, nor is a range-less helper the elaborator generated for
a type, whose nearest ranged constant is the type. -/
def compiledSource (env : Environment) (roots : Array Name) (reach : Std.HashSet Name)
    (inlined : Std.HashSet Name) (listed : Name → Bool) : CoreM CompiledSource := do
  let modIdx := irModuleIdx env
  let names := env.header.moduleNames
  let mut outside := 0
  let mut seen : Std.HashSet Name := {}
  let mut decls : Array SourceDecl := #[]
  let mut failures : Array String := #[]
  for n in reach.toArray.qsort Name.lt do
    let some (i, compiled) := modIdx.get? n
      | failures := failures.push s!"reached IR declaration {n} is held by no module"; continue
    let m := names[i]!
    if m.getRoot != `SeLe4n then outside := outside + 1; continue
    unless listed m && compiled do continue
    -- `baseOf` stops at the first constant it meets, which for a hygienic
    -- name (its macro scopes after the compiler's suffix) is none of its own
    let owner ← match ← rangedOwner (baseOf env n) with
      | some o => pure (some o)
      | none => rangedOwner n
    match owner with
    | none => failures := failures.push s!"reached IR declaration {n} (module {m}) folds to no \
        declaration with a source range"
    | some (o, r) =>
      let some j := env.getModuleIdxFor? o
        | failures := failures.push s!"{o}, the source of reached {n}, is held by no module"; continue
      let om := names[j.toNat]!
      -- a library function the compiler specialised at a kernel call site
      -- (`List.lookup._at_.….spec_0`): held by the kernel's module, written
      -- outside the package
      if om.getRoot != `SeLe4n then outside := outside + 1; continue
      if seen.contains o then continue
      seen := seen.insert o
      unless listed om do
        failures := failures.push s!"{o}, the source of reached {n} (module {m}), is declared in \
          {om}, outside the listed modules"
        continue
      decls := decls.push { name := o, module := om, startLine := r.range.pos.line,
                            endLine := r.range.endPos.line, inlined := false }
  -- the definitions whose bodies the compiler inlined into the reached code
  for c in inlined.toArray.qsort Name.lt do
    unless bodyBearingName env c do continue
    -- a foreign function (`@[extern]`) is implemented outside Lean: the
    -- first pass leaves out its IR declaration, which has no compiled body,
    -- and a call to it names no Lean the compiler could have inlined
    if isExtern env c then continue
    let some j := env.getModuleIdxFor? c | continue
    let m := names[j.toNat]!
    unless m.getRoot == `SeLe4n && listed m do continue
    match ← rangedOwner c with
    | none => failures := failures.push s!"{c} (module {m}), inlined into reached code, has no \
        source range"
    | some (o, r) =>
      if seen.contains o then continue
      -- an elaborator-generated helper of a type (`T.toCtorIdx`) folds to the
      -- type itself, which is no code: only a definition is listed
      unless bodyBearingName env o do continue
      let some k := env.getModuleIdxFor? o
        | failures := failures.push s!"{o}, the source of inlined {c}, is held by no module"; continue
      let om := names[k.toNat]!
      unless om.getRoot == `SeLe4n && listed om do
        failures := failures.push s!"{o}, the source of inlined {c} (module {m}), is declared in \
          {om}, outside the listed modules"
        continue
      seen := seen.insert o
      decls := decls.push { name := o, module := om, startLine := r.range.pos.line,
                            endLine := r.range.endPos.line, inlined := true }
  let sorted := decls.qsort fun a b =>
    a.module.lt b.module || (a.module == b.module &&
      (a.startLine < b.startLine || (a.startLine == b.startLine && a.name.lt b.name)))
  return { roots := roots.qsort Name.lt, reached := reach.size, outsidePackage := outside,
           decls := sorted, failures }

/-- The listing as the image report's `lean_compiled_source` object. -/
def CompiledSource.toJson (c : CompiledSource) : Json :=
  Json.mkObj [
    ("roots", Json.arr (c.roots.map fun n => Json.str n.toString)),
    ("reached_ir_declarations", Json.num c.reached),
    ("stdlib_reached_declarations", Json.num c.outsidePackage),
    ("inlined_declarations", Json.num (c.decls.filter (·.inlined)).size),
    ("declarations", Json.arr (c.decls.map fun d => Json.mkObj [
      ("name", Json.str d.name.toString), ("module", Json.str d.module.toString),
      ("start_line", Json.num d.startLine), ("end_line", Json.num d.endLine),
      ("inlined", Json.bool d.inlined)]))]

end SeLe4n.Testing.CompiledSourceListing
