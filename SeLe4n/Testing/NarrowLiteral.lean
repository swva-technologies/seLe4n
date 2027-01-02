/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean

/-!
# Numerals past their type's width

Lean reads a numeral of a fixed-width type modulo the width: `(0x1_0000_0000 :
UInt32)` is `0`, and `ObjId.ofNat 0x1_0000_0000` is the reserved id.  Nothing
warns.  A comparison written for a 64-bit word silently changes meaning when the
word narrows to 32 bits (the 32-bit id sweep, WS-UC UC8): that is how a boot
check came to refuse every thread in the sweep's trial.

`numeralsPastWidth` lists each numeral an expression gives a fixed-width type
that the type cannot hold.  The fixed-width types are the machine words
(`UInt8` to `UInt64`, `USize` at the 64-bit width the kernel is built for), a
`Fin k` and a `BitVec w` of literal size, and every structure whose one field is
one of them (the object ids, a slot, an address): their size is that field's.
A numeral counts where it is the literal of an `OfNat` instance at such a type,
or the literal argument of the type's own `ofNat` (`UInt32.ofNat`,
`ObjId.ofNat`, `BitVec.ofNat w`, `Fin.ofNat n`).  The gate (`tests/NarrowLiteralGate.lean`) runs
it over every kernel declaration and over its planted witnesses.
-/

namespace SeLe4n.Testing.NarrowLiteral
open Lean

/-- The literal an expression spells: a raw natural literal, or `OfNat.ofNat Nat
n _` over one. -/
partial def natLiteral? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[ty, n, _]) =>
        if ty.consumeMData.isConstOf ``Nat then natLiteral? n else none
    | _ => none

/-- A size the type spells: a literal, or a constant whose definition is one
(`numDomains`). -/
def sizeLiteral? (env : Environment) (e : Expr) : Option Nat :=
  match natLiteral? e with
  | some n => some n
  | none => match e.consumeMData with
    | .const c _ => match env.find? c with
      | some (.defnInfo d) => natLiteral? d.value
      | _ => none
    | _ => none

/-- The number of values a type holds, where it is a fixed-width type: a machine
word, `Fin k` or `BitVec w` with a literal size, or a structure whose one field
is fixed-width (looked up in `env`, `fuel` levels deep). -/
partial def widthOf (env : Environment) (ty : Expr) (fuel : Nat := 4) : Option Nat :=
  let ty := ty.consumeMData
  match ty.getAppFnArgs with
  | (``UInt8, #[]) => some (2 ^ 8)
  | (``UInt16, #[]) => some (2 ^ 16)
  | (``UInt32, #[]) => some (2 ^ 32)
  | (``UInt64, #[]) => some (2 ^ 64)
  | (``USize, #[]) => some (2 ^ 64)
  | (``Fin, #[k]) => sizeLiteral? env k
  | (``BitVec, #[w]) => (sizeLiteral? env w).map (2 ^ ·)
  | (n, #[]) => do
      guard (fuel > 0)
      let some (.inductInfo i) := env.find? n | none
      guard (i.numParams == 0 && i.numIndices == 0 && i.ctors.length == 1)
      let some (.ctorInfo c) := env.find? i.ctors.head! | none
      guard (c.numFields == 1)
      let .forallE _ fty _ _ := c.type | none
      guard (!fty.hasLooseBVars)
      widthOf env fty (fuel - 1)
  | _ => none

/-- The fixed-width type a constant named `T.ofNat` builds from its first
argument: `T` itself when it is fixed-width (`BitVec` takes its width from the
call, `Fin.ofNat n` its size). -/
def ofNatTarget? (env : Environment) (fn : Name) (args : Array Expr) : Option (Nat × Expr) := do
  let .str T "ofNat" := fn | none
  if T == ``BitVec then
    guard (args.size == 2)
    return (2 ^ (← sizeLiteral? env args[0]!), args[1]!)
  if T == ``Fin then
    guard (args.size == 3)
    return (← sizeLiteral? env args[0]!, args[2]!)
  let lit ← args[0]?
  let size ← widthOf env (.const T [])
  return (size, lit)

/-- The numeral past its width that the application `e` itself spells, if any:
an `OfNat` literal at a fixed-width type, or a fixed-width type's own `ofNat`
given a literal. -/
def numeralPastWidth? (env : Environment) (e : Expr) : Option (String × Nat) :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[ty, n, _]) => do
      let w ← widthOf env ty
      let k ← natLiteral? n
      if k ≥ w then some (toString ty, k) else none
  | (fn, args) => do
      let (w, lit) ← ofNatTarget? env fn args
      let k ← natLiteral? lit
      if k ≥ w then some (toString fn, k) else none

/-- The walk's state: the subterms already visited (a declaration's term shares
them, so a walk that revisits is exponential) and the numerals found. -/
abbrev Walk := StateM (Std.HashSet Expr × Array (String × Nat))

/-- Visit `e` and its subterms once each, recording each numeral past its width. -/
partial def walk (env : Environment) (e : Expr) : Walk Unit := do
  if (← get).1.contains e then return
  modify fun (seen, acc) => (seen.insert e, acc)
  if let some hit := numeralPastWidth? env e then
    modify fun (seen, acc) => (seen, acc.push hit)
  match e with
  | .app f a => walk env f; walk env a
  | .lam _ t b _ | .forallE _ t b _ => walk env t; walk env b
  | .letE _ t v b _ => walk env t; walk env v; walk env b
  | .mdata _ b | .proj _ _ b => walk env b
  | _ => pure ()

/-- Each numeral `e` gives a fixed-width type that the type cannot hold, as the
type's name and the numeral. -/
def numeralsPastWidth (env : Environment) (e : Expr)
    (acc : Array (String × Nat) := #[]) : Array (String × Nat) :=
  ((walk env e).run ({}, acc)).2.2

/-- The numerals past their width in a constant's type and value. -/
def constantNumerals (env : Environment) (ci : ConstantInfo) : Array (String × Nat) :=
  let acc := numeralsPastWidth env ci.type
  match ci.value? (allowOpaque := true) with
  | some v => numeralsPastWidth env v acc
  | none => acc

end SeLe4n.Testing.NarrowLiteral
