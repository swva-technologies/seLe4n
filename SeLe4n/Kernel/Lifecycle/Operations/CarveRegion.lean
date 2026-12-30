/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped

/-!
# The kernel kinds a carve builds in its untyped's range

WS-UC UC9 (`UNTYPED_BACKED_CELLS_PLAN.md`, F1 and D8).  A thread, an endpoint,
a notification, a CNode, a reply and a scheduling context are built in the
range their carve takes from its untyped, as seL4's `createObject` places the
object in the untyped's memory: the carve's builder runs through the pure
extern `buildCarvedObject`, which the HAL implements by sending this core's
allocations to the range (`region::enter_context`) around the object's own
construction and nothing else.

The builder is `carvedRegionObject`, an `@[export]` only that extern calls.  It
builds the store slot's `some` as well, so the slot's cell is the range's too.
The extern's Lean body is the builder, so every proof reads the model's
object; where the cells live is a Rust fact, which the QEMU heap gate measures
(a carve of these kinds reads 0 kernel-heap cells).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The kinds a carve builds in its range (`CarveRequest.ofWords`'s numbering):
a thread (4), an endpoint (5), a notification (6), a CNode (7), a reply (8) and
a scheduling context (9, and every number past the ASID pool's 10). -/
@[inline] def carvesIntoRange (k : Nat) : Bool :=
  k != 0 && k != 1 && k != 2 && k != 3 && k != 10

/-- **The object a carve of a range kind builds, in its store slot's cell**:
`some` of the object `CarveRequest.objectW` builds for that kind.  The one
builder the HAL calls inside the range's allocation context
(`sele4n_build_carved_object`); nothing else calls it. -/
@[export sele4n_carved_region_object]
def carvedRegionObject (childId : SeLe4n.ObjId) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : Option KernelObject :=
  some (match k with
    | 4 => (KernelObject.tcb (carvedTcb childId dom core)).unshareFresh
    | 5 => (KernelObject.endpoint (({} : Endpoint))).unshareFresh
    | 6 => (KernelObject.notification ({ state := .idle } : Notification)).unshareFresh
    | 7 => .cnode (carvedCNode (min n maxCSpaceDepth))
    | 8 => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
    | _ => .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId)))

/-- **The carve's builder, run in its range**: `carvedRegionObject`, built with
this core's allocations sent to the `2 ^ log2` bytes at `base`.  Pure and run
inside the kernel's one atomic step (F1), so the context covers the object's
own construction alone; never extracted or shared, since each call is one
object's cells.

Rust: `carve::sele4n_build_carved_object` in `sele4n-hal/src/carve.rs`, which
enters this core's region context (`region::enter_context`), calls
`sele4n_carved_region_object` and drops the context; a refused context halts
the system.  The host executables, which link no HAL, take
`SeLe4n.Testing.CarveRegionHost`'s definition, which calls the builder. -/
@[extern "sele4n_build_carved_object", never_extract]
def buildCarvedObject (base : UInt64) (log2 : UInt8) (childId : SeLe4n.ObjId) (k n : Nat)
    (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) : Option KernelObject :=
  carvedRegionObject childId k n dom core

/-- The range's builder answers the model's object: whatever its range,
`buildCarvedObject` is `carvedRegionObject`. -/
@[simp] theorem buildCarvedObject_eq (base : UInt64) (log2 : UInt8) (childId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) :
    buildCarvedObject base log2 childId k n dom core = carvedRegionObject childId k n dom core :=
  rfl

end SeLe4n.Kernel
