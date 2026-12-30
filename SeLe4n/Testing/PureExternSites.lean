/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.NeverExtractAttr
open Lean IR

/-!
# The call sites of a pure kernel extern

The reach gate refuses every kernel `@[extern]` whose type is no `BaseIO`
action, except the constants a closed list names (WS-UC UC9: the region
builder `buildCarvedObject`), and each of those only with `@[never_extract]`,
which keeps two calls with the same arguments apart.  The attribute does not
stop the compiler from floating a call, memoising a closed one or deleting one
whose result nothing reads, so the gate reads the final IR at every call site,
inlined copies included (`pureExternSites`).  Each call must:

* sit in a declaration with parameters, and no compiler-made closed term
  (`_closed`), so it runs once per call of what contains it;
* take each argument the list names (the base and the child id) from a
  parameter or a computed variable, never from a literal or a closed constant;
* have its result read by what follows;
* be the only call of its declaration for its child id variable.

A reference the gate cannot classify (a partial application, the boxed
adapter called from anything but itself) fails.
-/

namespace SeLe4n.Testing.PureExternSites

/-- The variables an expression reads. -/
def exprVars : IR.Expr → Array VarId
  | .ctor _ ys | .fap _ ys | .pap _ ys => ys.filterMap fun | .var v => some v | .erased => none
  | .reuse x _ _ ys | .ap x ys => #[x] ++ ys.filterMap fun | .var v => some v | .erased => none
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x => #[x]
  | .lit _ => #[]

/-- Whether a body reads the variable `x`. -/
partial def reads (x : VarId) : FnBody → Bool
  | .vdecl _ _ e b => (exprVars e).contains x || reads x b
  | .jdecl _ _ v b => reads x v || reads x b
  | .set y _ a b => y == x || a == .var x || reads x b
  | .uset y _ z b | .sset y _ _ z _ b => y == x || z == x || reads x b
  | .setTag y _ b | .inc y _ _ _ b | .dec y _ _ _ b | .del y b => y == x || reads x b
  | .case _ y _ cs => y == x || cs.any (reads x ·.body)
  | .ret a => a == .var x
  | .jmp _ ys => ys.contains (.var x)
  | .unreachable => false

/-- One call site's verdict: the declaration it sits in and what is wrong, if
anything. -/
structure Site where
  decl : Name
  problems : Array String
  deriving Inhabited

/-- Whether the variable is bound to a literal or to a closed constant (a call
with no argument) on the path to the site. -/
def boundToConstant (defs : Std.HashMap VarId IR.Expr) (v : VarId) : Bool :=
  match defs.get? v with
  | some (.lit _) => true
  | some (.fap _ ys) => ys.isEmpty
  | _ => false

/-- Every call site of `ext` in `body`, with the variables bound on the way. -/
partial def sitesIn (ext : Name) (checked : Array Nat) (child : Nat) (declName : Name)
    (closed : Bool) (defs : Std.HashMap VarId IR.Expr) : FnBody →
    Array Site × Array (Option VarId)
  | .vdecl x ty e b =>
    let (s, c) := sitesIn ext checked child declName closed (defs.insert x e) b
    match e with
    | .fap f ys =>
      if f == ext then
        let p : Array String := Id.run do
          let mut p : Array String := #[]
          if closed then p := p.push "it sits in a closed declaration (run once, not per call)"
          for i in checked do
            match ys[i]? with
            | some (.var v) =>
              if boundToConstant defs v then p := p.push s!"argument {i} is a literal or closed constant"
            | _ => p := p.push s!"argument {i} is not a variable"
          if !reads x b then p := p.push "its result is not read"
          return p
        let cv := match ys[child]? with | some (.var v) => some v | _ => none
        (s.push { decl := declName, problems := p }, c.push cv)
      else if f == ext ++ `_boxed then
        (s.push { decl := declName, problems := #["the boxed adapter is called"] }, c)
      else (s, c)
    | .pap f _ =>
      if f == ext || f == ext ++ `_boxed then
        (s.push { decl := declName, problems := #["it is partially applied"] }, c)
      else (s, c)
    | _ => let _ := ty; (s, c)
  | .jdecl _ _ v b =>
    let (s1, c1) := sitesIn ext checked child declName closed defs v
    let (s2, c2) := sitesIn ext checked child declName closed defs b
    (s1 ++ s2, c1 ++ c2)
  | .case _ _ _ cs =>
    cs.foldl (fun (s, c) a =>
      let (s', c') := sitesIn ext checked child declName closed defs a.body
      (s ++ s', c ++ c')) (#[], #[])
  | b => if b.isTerminal then (#[], #[]) else sitesIn ext checked child declName closed defs b.body

/-- The call sites of the pure extern `ext` across `decls`: each declaration's
sites, a site with a problem kept with it, and a declaration that calls it
twice for one child id variable marked so.  `checked` are the argument
positions that must come from run-time values, `child` the child id's. -/
def pureExternSites (decls : Array Decl) (ext : Name) (checked : Array Nat) (child : Nat) :
    Array Site := Id.run do
  let mut out : Array Site := #[]
  for d in decls do
    match d with
    | .fdecl f xs _ body _ =>
      if f == ext ++ `_boxed then continue
      let closed := xs.isEmpty || f.components.any (·.toString.startsWith "_closed")
      let (s, c) := sitesIn ext checked child f closed {} body
      out := out ++ s
      let vs := c.filterMap id
      if vs.size != c.size then
        out := out.push { decl := f, problems := #["a child id is not a variable"] }
      else if (vs.foldl (fun (seen : Array VarId) v => if seen.contains v then seen else seen.push v)
          #[]).size != vs.size then
        out := out.push { decl := f, problems := #["it calls the builder twice for one child id"] }
    | .extern .. => pure ()
  return out

/-- Whether a pure extern may stand: it is on the closed list and carries
`@[never_extract]`. -/
def pureExternAllowed (env : Environment) (allowed : Array Name) (n : Name) : Bool :=
  allowed.contains n && hasNeverExtractAttribute env n

end SeLe4n.Testing.PureExternSites
