/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Operations.CarveRegion
import SeLe4n.Kernel.Lifecycle.Operations.CarveObjectRecord

/-!
# The carve's region extern on the host

WS-UC UC9.  `SeLe4n.Kernel.buildCarvedObject` is an extern the HAL implements
(`sele4n-hal/src/carve.rs`), which no host executable links.  This module
defines its symbol for them: the builder, called directly, its cells in the
host's heap.  It is testing framework, outside the kernel image's closure, so
the image links the HAL's definition alone; every host executable's root
imports it (through `SeLe4n.Testing.SpecCopies`, or directly), and one that
does not fails to link.  WS-UC UC10: the same holds for the record table's
extern `SeLe4n.Kernel.buildObjectRecord` (`sele4n-hal/src/record_table.rs`).
-/

namespace SeLe4n.Testing.CarveRegionHost

/-- `buildCarvedObject` on the host: `carvedRegionObject` at the range's base,
whatever its size and declared page. -/
@[export sele4n_build_carved_object]
def hostBuildCarvedObject (base : UInt64) (_log2 : UInt8) (childId : SeLe4n.ObjId) (k n : Nat)
    (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) (_page : UInt64) :
    Option SeLe4n.Model.KernelObject :=
  SeLe4n.Kernel.carvedRegionObject childId base k n dom core

/-- `buildObjectRecord` on the host: `carvedObjectRecord`, whatever its place. -/
@[export sele4n_build_object_record]
def hostBuildObjectRecord (_childId : SeLe4n.ObjId)
    (ut : SeLe4n.Model.UntypedObject) (idx : UInt64) (k n : Nat) :
    Option SeLe4n.Model.KernelObject :=
  SeLe4n.Kernel.carvedObjectRecord ut idx k n

end SeLe4n.Testing.CarveRegionHost
