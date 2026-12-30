/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Kernel.Lifecycle.Operations.CarveObjectRecord
import SeLe4n.Platform.Boot.RegionMapReservation
import SeLe4n.Testing.NoAllocationAnalysis

/-!
# A frame's or a child untyped's record fits one place of the record table

WS-UC UC10 (decision D1).  The record table keeps one place of
`Platform.recordPlaceBytes` bytes for each object id, and the HAL halts when a
record's build passes its place's end (`record_table::RecordFault::PlaceFull`).
This module makes that halt a build failure instead: it reads the compiled IR
of the builder the record extern runs (`regionBuilderOf`, off
`buildObjectRecord`'s Lean body, never listed), and on every path through it
adds the bytes of each cell it allocates, as the Lean runtime sizes them (the
object header, eight bytes per object and `usize` field, the scalar bytes,
rounded up to eight).  A path above the place, or a builder whose IR does
anything it cannot size (a call that returns an object, a boxed scalar, a
reused cell), fails the module's elaboration.  So a field added to
`FrameObject`, `UntypedObject` or the record's constructors that outgrows the
place fails the build, not the boot.

The module also checks itself: the witness `RecordPlaceFitWitness.oversized`,
a record of the same shape with one word too many, must be refused, and a
witness that calls out of line must be refused as unsizable.
-/

namespace SeLe4n.Testing.RecordPlaceFit

open Lean IR

/-- The bytes the Lean runtime takes for a constructor cell: the 8-byte header,
eight bytes per object and `usize` field, then the scalar bytes, rounded up to
the small allocator's 8-byte step.  A constructor with no fields is a boxed
scalar and takes none. -/
def cellBytes (i : CtorInfo) : Nat :=
  if i.size == 0 && i.usize == 0 && i.ssize == 0 then 0
  else ((8 + 8 * i.size + 8 * i.usize + i.ssize + 7) / 8) * 8

/-- The most bytes any path through `b` allocates, or an error naming the first
thing on a path it cannot size.  An object-typed binding may be a constructor
or a small literal; a scalar-typed one anything (scalars allocate nothing). -/
partial def maxPathBytes : FnBody → Except String Nat
  | .vdecl _ ty e b => do
    let here ← match e with
      | .ctor i _ => pure (cellBytes i)
      | .lit (.num n) => if n < 2 ^ 62 then pure 0 else throw s!"a big literal {n}"
      | .proj .. | .uproj .. | .sproj .. | .isShared .. | .unbox .. => pure 0
      | _ => if ty.isScalar then pure 0 else throw s!"an object it cannot size ({ty})"
    return here + (← maxPathBytes b)
  | .jdecl _ _ v b => do return max (← maxPathBytes v) (← maxPathBytes b)
  | .case _ _ _ alts => alts.foldlM (fun m a => do return max m (← maxPathBytes a.body)) 0
  | .ret _ | .jmp .. | .unreachable => pure 0
  | b => maxPathBytes b.body

/-- The most bytes the IR declaration `n` allocates on one path: an imported
module's (`all`), else this module's own (the witnesses below). -/
def builderBytes (env : Environment) (all : Std.HashMap Name Decl) (n : Name) :
    Except String Nat := do
  match all[n]? <|> findEnvDecl env n with
  | some (.fdecl _ _ _ body _) => maxPathBytes body
  | _ => throw s!"{n}: no compiled body"

end SeLe4n.Testing.RecordPlaceFit

namespace SeLe4n.Testing.RecordPlaceFitWitness

/-- A record one word larger than a place allows: the frame's shape with a
fourth word. -/
structure Wide where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64

/-- The oversized witness: `some` (16) around a constructor (16) around a
seven-word record (64): 96 bytes. -/
def oversized (x : UInt64) : Option (Option Wide) :=
  some (some ⟨x, x, x, x, x, x, x⟩)

/-- The unsizable witness: its cell is built by a call out of line. -/
@[noinline] def built (x : UInt64) : Option UInt64 := some x

/-- Calls `built`, whose allocation this module cannot see. -/
def outOfLine (x : UInt64) : Option (Option UInt64) := some (built x)

end SeLe4n.Testing.RecordPlaceFitWitness

open Lean Elab Command SeLe4n.Testing.RecordPlaceFit in
run_cmd do
  let env ← getEnv
  let all := SeLe4n.Testing.CompiledReachAnalysis.allIRDecls env
  let place := SeLe4n.Platform.recordPlaceBytes
  let some builder := SeLe4n.Testing.NoAllocationAnalysis.regionBuilderOf env
      `SeLe4n.Kernel.buildObjectRecord
    | throwError "record place fit: `buildObjectRecord`'s builder was not found"
  match builderBytes env all builder with
  | .error why => throwError "record place fit: {builder}: {why}"
  | .ok bytes =>
    unless bytes ≤ place do
      throwError "record place fit: {builder} allocates {bytes} bytes on one path, \
        above the record table's {place}-byte place"
    logInfo m!"record place fit: {builder} allocates at most {bytes} of {place} bytes"
  match builderBytes env all `SeLe4n.Testing.RecordPlaceFitWitness.oversized with
  | .ok b => unless place < b do
      throwError "record place fit: the oversized witness was sized {b}, within the place"
  | .error why => throwError "record place fit: the oversized witness was not sized: {why}"
  match builderBytes env all `SeLe4n.Testing.RecordPlaceFitWitness.outOfLine with
  | .ok b => throwError "record place fit: the out-of-line witness was sized {b}, not refused"
  | .error _ => pure ()
