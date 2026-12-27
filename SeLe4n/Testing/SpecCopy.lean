-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import Lean

/-!
# Compiled copies of specifications, for the test executables

A specification the kernel image never runs is `noncomputable`, so the
compiled library carries only kernel code (WS-KI, `KERNEL_IMAGE_PLAN.md`).
The suites and the harness still evaluate specifications. `test_copy f`
compiles a copy of `f` here, outside the kernel image, and registers
`@[csimp] f = TestCopy.f`, proved by `rfl`: code compiled in a module that
imports the copy runs the copy wherever it names `f`, and kernel modules,
which import no testing module, never see the swap.

The copy is `f` itself (`TestCopy.f := f`), so nothing is implemented twice.
Its code is `implemented_by` an unsafe definition whose body is the
right-hand side of `f`'s unfolding equation, with `f` itself (or, for a
mutual block, every member) replaced by its implementation, so structural
and well-founded recursion compile as plain recursion.  The definitions one
`test_copy` names are copied callees first, so each copy runs the others; a
noncomputable definition it does not name (a ghost read) is erased as it
always was.
-/

namespace SeLe4n.Testing.SpecCopy

open Lean Meta Elab Command

/-- The namespace the copies live in. -/
def copyPrefix : Name := `SeLe4n.Testing.TestCopy

/-- The copy of `n`, in the namespace `pfx`. -/
def copyName (pfx n : Name) : Name := pfx ++ n

/-- The unsafe implementation behind the copy of `n`, in the namespace `pfx`. -/
def implName (pfx n : Name) : Name := pfx ++ n ++ `_impl

/-- `n`'s body as a function, read from its unfolding equation. -/
def unfoldBody (n : Name) : MetaM Expr := do
  let some eqn ← getUnfoldEqnFor? n (nonRec := true)
    | throwError "test_copy: {n} has no unfolding equation"
  let ci ← getConstInfo eqn
  forallTelescope ci.type fun xs body => do
    let some (_, _, rhs) := body.eq?
      | throwError "test_copy: {eqn} is not an equation"
    mkLambdaFVars xs rhs

/-- Whether compiled code that names `c` runs anything: the compiler puts the
right-hand side of `c`'s `@[csimp]` equation, or its `implemented_by`
target, in its place, and otherwise runs `c` itself. -/
def compiledForm (env : Environment) (c : Name) : Bool :=
  match (Compiler.CSimp.ext.getState env).map.find? c with
  | some e => !isNoncomputable env e.toDeclName
  | none => match Compiler.getImplementedBy? env c with
    | some i => !isNoncomputable env i
    | none => !isNoncomputable env c

/-- Whether `c` is a definition of the seLe4n package, outside the testing
framework, that compiled code cannot run: it is `noncomputable`, or the fast
form the compiler swaps in for it is. -/
def needsCopy (env : Environment) (c : Name) : Bool :=
  -- a `private` definition is copied too: its name is the user name inside
  -- `_private.<module>.0`
  let u := (privateToUserName? c).getD c
  (`SeLe4n).isPrefixOf u && !(`SeLe4n.Testing).isPrefixOf u &&
    (env.find? c matches some (.defnInfo _)) && !compiledForm env c

/-- The mutual block `n` belongs to (`n` alone when it is not mutual). -/
def blockOf (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some (.defnInfo d) => if d.all.length > 1 then d.all else [n]
  | _ => [n]

mutual
/-- Copy `n`'s block, after every noncomputable definition its bodies name. -/
partial def copyBlock (pfx : Name) (wanted : NameSet) (n : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains (copyName pfx n) then return
  let block := blockOf env n
  let bodies ← block.mapM fun m => do
    let b ← (unfoldBody m).run'
    return (m, b)
  -- the definitions the bodies name, copied first
  for (_, b) in bodies do
    for c in b.getUsedConstants do
      if !block.contains c && needsCopy (← getEnv) c && !(← getEnv).contains (copyName pfx c) then
        -- a callee whose copy does not compile reads ghost state, which the
        -- compiler erases from its callers as it always did: drop the copy
        let env ← getEnv
        let msgs := (← get).messages
        let ok ← try copyBlock pfx wanted c; pure true catch _ => pure false
        let compiled := (IR.findEnvDecl (← getEnv) (implName pfx c)).isSome
        if !ok || !compiled || ((← get).messages.hasErrors && !msgs.hasErrors) then
          setEnv env
          modify fun st => { st with messages := msgs }
  let decls ← bodies.mapM fun (m, b) => do
    let some (.defnInfo d) := (← getEnv).find? m | throwError "test_copy: {m} is no definition"
    let us := d.levelParams.map Level.param
    let b := b.replace fun e => match e with
      | .const c _ => if block.contains c then some (.const (implName pfx c) us) else none
      | _ => none
    return ({ name := implName pfx m, levelParams := d.levelParams, type := d.type, value := b,
              hints := .opaque, safety := .unsafe } : DefinitionVal)
  addAndCompile (if decls.length == 1 then .defnDecl decls.head! else .mutualDefnDecl decls)
  for m in block do copyOne pfx m

/-- The safe copy of `m`, its implementation and its `@[csimp]` equation. -/
partial def copyOne (pfx : Name) (m : Name) : CoreM Unit := do
  let some (.defnInfo d) := (← getEnv).find? m | throwError "test_copy: {m} is no definition"
  let us := d.levelParams.map Level.param
  let decl : Declaration := .defnDecl
    { name := copyName pfx m, levelParams := d.levelParams, type := d.type, value := .const m us,
      hints := .abbrev, safety := .safe }
  addDecl decl
  match Compiler.implementedByAttr.setParam (← getEnv) (copyName pfx m) (implName pfx m) with
  | .ok env => setEnv env
  | .error e => throwError "test_copy: {m}: {e}"
  compileDecl decl
  let thm := copyName pfx m ++ `eq
  let ty ← (mkEq (.const m us) (.const (copyName pfx m) us)).run'
  let pf ← (mkEqRefl (.const m us)).run'
  addDecl <| .thmDecl { name := thm, levelParams := d.levelParams, type := ty, value := pf }
  Compiler.CSimp.add thm .global
end

/-- Copy `n` if its copy compiles; leave nothing behind if it does not (a
ghost read, or a definition built on one, has nothing to run). -/
def tryCopy (pfx : Name) (n : Name) : CoreM Unit := do
  if (← getEnv).contains (copyName pfx n) then return
  let env ← getEnv
  let msgs := (← get).messages
  let ok ← try copyBlock pfx {} n; pure true catch _ => pure false
  let compiled := (IR.findEnvDecl (← getEnv) (implName pfx n)).isSome
  if !ok || !compiled || ((← get).messages.hasErrors && !msgs.hasErrors) then
    setEnv env
    modify fun st => { st with messages := msgs }

/-- `test_copy_all`: compile a copy of every noncomputable definition of the
seLe4n package outside the testing framework whose copy compiles (see the
module docstring), in name order, callees first.  A proposition has nothing
to run and is skipped.  The set is derived from the environment, so a
specification made `noncomputable` is copied with no list to keep. -/
elab "test_copy_all" : command => do
  let env ← getEnv
  let mut ns : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if needsCopy env n && !n.isInternal then
      unless ← liftTermElabM (Meta.isProp ci.type) do ns := ns.push n
  ns := ns.qsort Name.lt
  for n in ns do liftCoreM <| tryCopy copyPrefix n

/-- The namespace of the copies `test_copy` makes: apart from `copyPrefix`, so a
module that imports both kinds holds each copy once. -/
def probeCopyPrefix : Name := `SeLe4n.Testing.ProbeCopy

/-- `test_copy f g …`: the copies of the named definitions alone, for a
library that cannot link `SeLe4n.Testing.SpecCopies` (the boundary probes,
whose archive holds only their own modules beside the kernel's).  A name with
nothing to copy is refused, so the list cannot go stale. -/
elab "test_copy " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    unless needsCopy (← getEnv) c do
      throwErrorAt n "test_copy: {c} has a compiled form, so it needs no copy"
    liftCoreM <| tryCopy probeCopyPrefix c
    unless (← getEnv).contains (copyName probeCopyPrefix c) do
      throwErrorAt n "test_copy: no copy of {c} compiles"
end SeLe4n.Testing.SpecCopy
