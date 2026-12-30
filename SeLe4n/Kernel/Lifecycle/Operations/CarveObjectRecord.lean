/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped

/-!
# The records of frames and child untypeds, in the boot-reserved record table

WS-UC UC10 (`UNTYPED_BACKED_CELLS_PLAN.md`, decision D1).  A frame and a child
untyped are memory handed out as memory, so their object records cannot live in
the range the carve hands out: the carve charges the untyped exactly the bytes
seL4 charges it, and a 4 KiB untyped still becomes one 4 KiB frame.  Their
records live in the **record table**, which the boot reserves from RAM as it
reserves the region map (`Platform.Boot.RegionMapReservation`): one place of
`recordPlaceBytes` bytes per object id below `maxObjects`.  An id's place is
fixed by the id, so the carve that creates the id builds its record there, and
nothing else ever writes it.

The builder is `carvedObjectRecord`, an `@[export]` only the extern
`buildObjectRecord` calls.  The HAL implements the extern by sending this
core's allocations to the child id's place around the builder
(`record_table::enter_place`).  The extern's Lean body is the builder, so every
proof reads the model's object; where the cells live is a Rust fact, which the
QEMU heap gate measures and the record table's per-place live bits back up.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The record of a frame or a child untyped, in its store slot's cell**: the
frame (kind 0) or the child untyped of `n` size bits (kind 1) whose memory
begins at `base` (the parent's region base plus the carve's index), device
memory when `isDevice`, and the store slot's `some` around it.  The one builder
the HAL calls inside the child id's record place (`sele4n_build_object_record`);
nothing else calls it.  It takes the two words it reads, never the parent's
record: handed an object it owned alone, the compiler would reuse that object's
cell for the child's, and the parent's cell is not the child's place. -/
@[export sele4n_carved_object_record]
def carvedObjectRecord (base : UInt64) (isDevice : Bool) (k n : Nat) : Option KernelObject :=
  some (match k with
    | 1 => .untyped { regionBase := SeLe4n.PAddr.ofWord base,
                      regionSizeWord := 1 <<< n.toUInt64, isDevice := isDevice }
    | _ => .frame { base := SeLe4n.PAddr.ofWord base, isDevice := isDevice })

/-- **The record's builder, run in the child id's record place**:
`carvedObjectRecord`, built with this core's allocations sent to the place the
record table keeps for `childId`.  Pure and run inside the kernel's one atomic
step, so the place covers the record's own construction alone; never extracted
or shared, since each call is one record's cells, and the child id makes every
call's arguments its own.

Rust: `record_table::sele4n_build_object_record` in
`sele4n-hal/src/record_table.rs`.  The host executables, which link no HAL,
take `SeLe4n.Testing.CarveRegionHost`'s definition, which calls the
builder. -/
@[extern "sele4n_build_object_record", never_extract]
def buildObjectRecord (childId : SeLe4n.ObjId) (base : UInt64) (isDevice : Bool) (k n : Nat) :
    Option KernelObject :=
  carvedObjectRecord base isDevice k n

/-- The record's builder answers the model's record, whatever its place. -/
@[simp] theorem buildObjectRecord_eq (childId : SeLe4n.ObjId) (base : UInt64) (isDevice : Bool)
    (k n : Nat) :
    buildObjectRecord childId base isDevice k n = carvedObjectRecord base isDevice k n :=
  rfl

end SeLe4n.Kernel
