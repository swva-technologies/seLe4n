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
range their carve takes from its untyped, and since UC10 so are a VSpace root,
a page table and an ASID pool, as seL4's `createObject` places the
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
every kind but a frame (0) and a child untyped (1), whose memory is handed out
as memory.  WS-UC UC10: a VSpace root (2), a page table (3) and an ASID pool
(10) joined the thread (4), endpoint (5), notification (6), CNode (7), reply
(8) and scheduling context (9, and every number past 10). -/
@[inline] def carvesIntoRange (k : Nat) : Bool :=
  k != 0 && k != 1

/-- WS-UC UC10: **the page of a range the hardware reads**, as an offset from
the range's base, or `0` for a range with none.  A table's range declares its
table page (`tablePageOffset`, the top page of its 16 KiB); every other kind
declares none.  The HAL keeps the range's cells off the declared page and
admits one zero of it, the carve's (`region::admit_page_zero`). -/
@[inline] def regionPageW (k : Nat) : UInt64 :=
  match k with
  | 2 | 3 => tablePageOffsetWord
  | _ => 0

/-- A carved VSpace root whose range is at `base`: unassigned, walked at its
range's table page (`untypedNextVSpaceRootW`). -/
@[inline] def carvedVSpaceRootAt (base : UInt64) : VSpaceRoot :=
  { asid := SeLe4n.ASID.invalid, tableBaseWord := base + tablePageOffsetWord, tableBased := true }

/-- A carved page table whose range is at `base`, its page the range's table
page (`untypedNextPageTableW`). -/
@[inline] def carvedPageTableAt (base : UInt64) : PageTableObject :=
  { base := SeLe4n.PAddr.ofWord (base + tablePageOffsetWord) }

/-- **The object a carve of a range kind builds, in its store slot's cell**:
`some` of the object `CarveRequest.objectW` builds for that kind, a table's
page named at `base` (`carvedRegionObject_eq_objectW`).  The one builder the HAL
calls inside the range's allocation context (`sele4n_build_carved_object`);
nothing else calls it. -/
@[export sele4n_carved_region_object]
def carvedRegionObject (childId : SeLe4n.ObjId) (base : UInt64) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : Option KernelObject :=
  some (match k with
    | 2 => (KernelObject.vspaceRoot (carvedVSpaceRootAt base)).unshareFresh
    | 3 => .pageTable (carvedPageTableAt base)
    | 4 => (KernelObject.tcb (carvedTcb childId dom core)).unshareFresh
    | 5 => (KernelObject.endpoint (({} : Endpoint))).unshareFresh
    | 6 => (KernelObject.notification ({ state := .idle } : Notification)).unshareFresh
    | 7 => .cnode (carvedCNode (min n maxCSpaceDepth))
    | 8 => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
    | 10 => .asidPool { slot := n, entries := AsidPoolTable.freshPool asidPoolSize (SeLe4n.WordVec.fits_of_le (by decide)) }
    | _ => .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId)))

/-- **The carve's builder, run in its range**: `carvedRegionObject`, built with
this core's allocations sent to the `2 ^ log2` bytes at `base`.  Pure and run
inside the kernel's one atomic step (F1), so the context covers the object's
own construction alone; never extracted or shared, since each call is one
object's cells.  `page` is the range's declared hardware page (`regionPageW`):
the HAL keeps every cell off it, and admits only the carve's own zero of it.

Rust: `carve::sele4n_build_carved_object` in `sele4n-hal/src/carve.rs`, which
enters this core's region context (`region::enter_context`), calls
`sele4n_carved_region_object` and drops the context; a refused context halts
the system.  The host executables, which link no HAL, take
`SeLe4n.Testing.CarveRegionHost`'s definition, which calls the builder. -/
@[extern "sele4n_build_carved_object", never_extract]
def buildCarvedObject (base : UInt64) (log2 : UInt8) (childId : SeLe4n.ObjId) (k n : Nat)
    (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) (page : UInt64) :
    Option KernelObject :=
  carvedRegionObject childId base k n dom core

/-- The range's builder answers the model's object: whatever its range,
`buildCarvedObject` is `carvedRegionObject` at the range's base. -/
@[simp] theorem buildCarvedObject_eq (base : UInt64) (log2 : UInt8) (childId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) (page : UInt64) :
    buildCarvedObject base log2 childId k n dom core page =
      carvedRegionObject childId base k n dom core :=
  rfl

end SeLe4n.Kernel
