/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Kernel.Lifecycle.Operations.CarveRegion

/-!
# Witnesses for the no-allocation census

Each definition compiles to IR holding exactly the allocation sites its name
states, so `SeLe4n.Testing.NoAllocationCensus` can see each class of
`NoAllocationAnalysis.SiteClass` found where it is and nowhere else
(WS-SX SX53.3 part 3.7.5).  Every one is `@[noinline]`, so each keeps its own
IR declaration.
-/

namespace SeLe4n.Testing.NoAllocationWitnesses

/-- Allocates nothing: word arithmetic on unboxed words. -/
@[noinline] def cleanWitness (a b : UInt64) : UInt64 := a ^^^ b

/-- A fresh pair. -/
@[noinline] def freshWitness (a b : Nat) : Nat × Nat := (a, b)

/-- The pair it is handed, rewritten in its own cell when unshared. -/
@[noinline] def reuseWitness (p : Nat × Nat) : Nat × Nat := (p.2, p.1)

/-- A word boxed into an `Option` (the box, and the `some`): a word in a
polymorphic container is boxed. -/
@[noinline] def boxWitness (w : UInt64) : Option UInt64 := some w

/-- An array grown by one. -/
@[noinline] def pushWitness (a : Array Nat) (w : Nat) : Array Nat := a.push w

/-- A Nat sum, which can pass the scalar range. -/
@[noinline] def bignumWitness (a b : Nat) : Nat := a + b

/-- Applies the closure it is handed. -/
@[noinline] def applyWitness (f : Nat → Nat) (w : Nat) : Nat := f w

/-- Builds a closure over `k` and hands it to `applyWitness`. -/
@[noinline] def closureWitness (k w : Nat) : Nat := applyWitness (fun x => if x == k then x else k) w

/-- A big number the module initialiser computes once, at boot. -/
@[noinline] def bigConstant : Nat := 2 ^ 100

/-- A subtraction from the boot's big number, which builds a new big number
though its result is at most an argument. -/
@[noinline] def bigSubtractWitness (n : Nat) : Nat := bigConstant - n

/-- Compares the halves of the pair it is handed. -/
@[noinline] def pairConsumer (p : Nat × Nat) : Bool := p.1 == p.2

/-- A predicate that builds a pair. -/
@[noinline] def allocatingPredicate (n : Nat) : Bool := pairConsumer (n, n)

/-- A library search over a predicate it is handed: it applies the closure, and
the compiler cannot specialise the search to a predicate it does not know. -/
@[noinline] def anyWith (p : Nat → Bool) (xs : List Nat) : Bool := xs.any p

/-- A search that hands `anyWith` the allocating predicate, whose closure the
compiler builds once, at boot.  (Handed to `List.any` directly, Lean 4.37
specialises the search to the predicate and the closure disappears.) -/
@[noinline] def cachedPredicateWitness (xs : List Nat) : Bool := anyWith allocatingPredicate xs

/-- A list lookup, which builds the `some` around the element it finds. -/
@[noinline] def listReadWitness (xs : List Nat) (i : Nat) : Option Nat := xs[i]?

/-- An array's last element, whose empty-array panic builds its report; the
index is the size less one, a `Nat` subtraction. -/
@[noinline] def lastWitness (xs : Array Nat) : Nat := xs.back!

/-- The bounded overwrite's shape: the whole of `src` over `dst` from `off`,
the bound an explicit argument, so the copy keeps `dst`'s size and is
copy-if-shared. -/
@[noinline] def boundedOverwriteWitness (src dst : ByteArray) (off : Nat)
    (_hfit : off + src.size ≤ dst.size) : ByteArray :=
  src.copySlice 0 dst off src.size

/-- A `copySlice` from reached code with no bound: growth. -/
@[noinline] def directCopySliceWitness (src dst : ByteArray) (off : Nat) : ByteArray :=
  src.copySlice 0 dst off src.size

/-- The overwrite's body under a weaker bound, one that lets the copy run past
`dst`'s end: growth. -/
@[noinline] def weakBoundOverwriteWitness (src dst : ByteArray) (off : Nat)
    (_hoff : off ≤ dst.size) : ByteArray :=
  src.copySlice 0 dst off src.size

/-- The overwrite's body with the bound an `autoParam`, which a caller can
leave to a tactic that the type does not make it supply: growth. -/
@[noinline] def optionalBoundOverwriteWitness (src dst : ByteArray) (off : Nat)
    (_hfit : off + src.size ≤ dst.size := by omega) : ByteArray :=
  src.copySlice 0 dst off src.size

/-- The bounded conversion's shape: a word its caller proves below `2 ^ 62`,
as a number, which is then a scalar: no site. -/
@[noinline] def boundedConversionWitness (w : UInt64) (_hlt : w.toNat < 2 ^ 62) : Nat :=
  w.toNat

/-- A caller of the bounded conversion, the bound proved from a shift: no site. -/
@[noinline] def boundedConversionCallerWitness (w : UInt64) : Nat :=
  boundedConversionWitness (w >>> 12) (SeLe4n.shiftRight_toNat_lt_bounded w 12 (by decide) (by decide))

/-- The same conversion outside the wrapper's shape, with the same bound in
scope: a `bignum` site, since the census reads the declaration it sits in, not
the proof beside it. -/
@[noinline] def unwrappedConversionWitness (w v : UInt64) (_hlt : w.toNat < 2 ^ 62) : Nat :=
  if v = 0 then w.toNat else 1

/-- The conversion's body under a bound past the small-number limit: `bignum`. -/
@[noinline] def largeBoundConversionWitness (w : UInt64) (_hlt : w.toNat < 2 ^ 64) : Nat :=
  w.toNat

/-- The conversion's body with no bound at all: `bignum`. -/
@[noinline] def unboundedConversionWitness (w : UInt64) : Nat :=
  w.toNat

/-- The conversion's body with the bound an `autoParam`, which a caller can
leave to a tactic the type does not make it supply: `bignum`. -/
@[noinline] def optionalBoundConversionWitness (w : UInt64)
    (_hlt : w.toNat < 2 ^ 62 := by omega) : Nat :=
  w.toNat

/-- The region builder called directly, not through its extern: its cells are
built in the kernel heap, so its sites are `fresh`. -/
@[noinline] def regionBuilderCalledWitness (c : SeLe4n.ObjId) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : Option SeLe4n.Model.KernelObject :=
  SeLe4n.Kernel.carvedRegionObject c 0 8 0 dom core

/-- The region builder through its extern: a `regionCell` site, which does not
fail. -/
@[noinline] def regionExternCalledWitness (c : SeLe4n.ObjId) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : Option SeLe4n.Model.KernelObject :=
  SeLe4n.Kernel.buildCarvedObject 0 9 c 8 0 dom core 0

/-- A plain definition whose body is the region builder: no extern, so no
region extern is read off it. -/
noncomputable def regionNotExternWitness (c : SeLe4n.ObjId) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : Option SeLe4n.Model.KernelObject :=
  SeLe4n.Kernel.carvedRegionObject c 0 8 0 dom core

end SeLe4n.Testing.NoAllocationWitnesses
