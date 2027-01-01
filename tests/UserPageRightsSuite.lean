-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.VSpaceARMv8
import SeLe4n.Kernel.Architecture.HardwareTables
import SeLe4n.Model.Object.Structures
import SeLe4n.Testing.Helpers
import SeLe4n.Testing.SpecCopies

/-! # User page rights, as seL4 maps them

A user page is mapped with the rights its mapping asks for, as seL4's
`makeUserPagePTE` maps it: a writable and executable set included.  Keeping a
page from being writable and executable at once is user space's policy (Odo's),
not the kernel's.  Each layer that once refused such a set — the staged encoder
`fromPagePermissions`, the proof-only `VSpaceRoot.mapPage`, the staged backend
`ARMv8VSpace.mapPage` — now admits it and encodes it as asked.  The kernel's own
boot mappings stay write-or-execute exclusive (`VSpaceBoot`'s per-constant
theorems, checked in `PlatformBootSuite`).
-/

open SeLe4n.Kernel.Architecture
open SeLe4n.Model
open SeLe4n.Testing

namespace SeLe4n.Testing.UserPageRights

/-- Writable and executable permissions for a user page. -/
def wxPerms : PagePermissions :=
  { read := true, write := true, execute := true, user := true, cacheable := true }

/-- Read-only permissions. -/
def roPerms : PagePermissions := PagePermissions.readOnly

/-- Read and write permissions (no execute). -/
def rwPerms : PagePermissions :=
  { read := true, write := true, execute := false, user := true, cacheable := true }

/-- Read and execute permissions (no write). -/
def rxPerms : PagePermissions :=
  { read := true, write := false, execute := true, user := true, cacheable := true }

/-- Whether an access permission is writable at EL0. -/
def writableAtEL0 : AccessPermission → Bool
  | .rwAll => true
  | _ => false

/-- Whether an access permission is read-only at EL0. -/
def readOnlyAtEL0 : AccessPermission → Bool
  | .roAll => true
  | _ => false

/-- T01: the encoder writes a writable and executable user page as asked:
writable at EL0 and EL1, executable at EL0, never at EL1 (a user page is
`PXN`, as seL4's `makeUserPagePTE` sets it). -/
def test_t01_encodes_wx : IO Unit := do
  let a := fromPagePermissions wxPerms
  expectCond "user-page-rights" "W+X user page is writable at EL0" (writableAtEL0 a.ap)
  expectCond "user-page-rights" "W+X user page is executable at EL0" (a.uxn == false)
  expectCond "user-page-rights" "W+X user page is never executable at EL1" (a.pxn == true)

/-- T02: the encoder writes read-only, read-write and read-execute pages with
the rights asked for. -/
def test_t02_encodes_each_set : IO Unit := do
  expectCond "user-page-rights" "read-only is read-only"
    (readOnlyAtEL0 (fromPagePermissions { roPerms with user := true }).ap)
  expectCond "user-page-rights" "R+W is writable, not executable"
    (writableAtEL0 (fromPagePermissions rwPerms).ap && (fromPagePermissions rwPerms).uxn)
  expectCond "user-page-rights" "R+X is read-only and executable"
    (readOnlyAtEL0 (fromPagePermissions rxPerms).ap && !(fromPagePermissions rxPerms).uxn)

/-- T03: the proof-only root admits a writable and executable mapping and
records it as asked. -/
def test_t03_root_admits_wx : IO Unit := do
  let emptyRoot : VSpaceRoot :=
    { asid := SeLe4n.ASID.mk 1 }
  match emptyRoot.mapPage (SeLe4n.VAddr.ofNat 0x1000) (SeLe4n.PAddr.ofNat 0x2000) wxPerms with
  | some root' =>
    expectCond "user-page-rights" "W+X mapping recorded with its rights"
      (match root'.lookup (SeLe4n.VAddr.ofNat 0x1000) with
       | some (p, q) => p.toNat == 0x2000 && q.write && q.execute
       | none => false)
  | none =>
    throw <| IO.userError "T03: the root refused a W+X mapping seL4 admits"

/-- T04: the root still refuses an unaligned address, whatever the rights. -/
def test_t04_root_refuses_unaligned : IO Unit := do
  let emptyRoot : VSpaceRoot :=
    { asid := SeLe4n.ASID.mk 1 }
  expectCond "user-page-rights" "unaligned W+X mapping refused"
    ((emptyRoot.mapPage (SeLe4n.VAddr.ofNat 0x1001) (SeLe4n.PAddr.ofNat 0x2000) wxPerms).isNone)

/-- T05: the staged encoder gives a page the live encoder's memory type —
`fromPagePermissions` and `userPageAttributes` agree on the MAIR index of a
cacheable and of a non-cacheable page (seL4's `makeUser3rdLevel`: a
non-cacheable user page is Device-nGnRnE). -/
def test_t05_memory_type_is_live : IO Unit := do
  for cacheable in [true, false] do
    let perms : PagePermissions := { roPerms with cacheable := cacheable }
    expectCond "user-page-rights" s!"cacheable={cacheable}: staged MAIR index is the live one"
      ((fromPagePermissions perms).attrIndex == (userPageAttributes perms).attrIndex)
  expectCond "user-page-rights" "a non-cacheable page's MAIR index differs from a cacheable one's"
    (userPageAttrIndex false != userPageAttrIndex true)

/-- Running entry. -/
def runAllTests : IO Unit := do
  IO.println "=== User page rights suite ==="
  test_t01_encodes_wx
  test_t02_encodes_each_set
  test_t03_root_admits_wx
  test_t04_root_refuses_unaligned
  test_t05_memory_type_is_live
  IO.println "=== All user page rights tests passed ==="

end SeLe4n.Testing.UserPageRights

open SeLe4n.Testing.UserPageRights

def main : IO Unit := runAllTests
