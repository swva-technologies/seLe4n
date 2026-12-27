-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Model.Object
import SeLe4n.Model.State
import SeLe4n.Kernel.SchedContext.PriorityManagement
import SeLe4n.Kernel.SchedContext.Operations
import SeLe4n.Testing.Helpers
import SeLe4n.Testing.StateBuilder
import SeLe4n.Testing.SpecCopies

/-!
# AN11-E.1 (TST-M01) — AK8 sub-item coverage

Phase AK8 (commit `c5cd86…` per CHANGELOG, v0.30.1) closed eleven sub-tasks
covering 7 capability MEDIUM findings (`C-M01..C-M07`), 4 data-structure
MEDIUM findings (`DS-M01..DS-M04`), and a 21-entry LOW batch.  At the time
of landing, only AK8-A (untyped region disjointness — 7 tests in
`tests/ModelIntegritySuite.lean`), AK8-B (transactional revoke — 3 tests
in `tests/NegativeStateSuite.lean`), and AK8-D (priority-authority
ceiling — 3 tests in `tests/PriorityManagementSuite.lean`) carried
runtime tests.  The remaining sub-items shipped with proof-only
verification.

This suite (AN11-E.1) closes the gap by adding success-path AND
failure-path runtime tests for every AK8 sub-item that mutates a
runtime-observable surface:

| Sub-task | What this suite verifies                                            |
| -------- | ------------------------------------------------------------------- |
| AK8-G    | `storeObjectKindChecked` rejects a write of another object kind     |
| AK8-H    | `schedContextUnbind` clears both sides of the binding               |
| AK8-I    | a CNode is its slot array; a phantom key never enters               |

AK8-G, AK8-H and AK8-I were first written against the frozen copy of the
kernel, which has since been deleted; they now drive the live operations.

AK8-C (caller-rights obligation block at `resolveCapAddress`),
AK8-J (`RHTable.BEq` lawful-instance documentation), and the AK8-K LOW
batch are pure-documentation closures that do not have a runtime-observable
surface; they closed with WS-AN (see the *Workstream registry* of
`docs/REGISTERED_DEBT.md`, closed at `v0.30.11`) rather than being
exercised here.
-/

set_option maxRecDepth 1024

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Testing

namespace SeLe4n.Testing.CheckedStoreCoverage

-- ============================================================================
-- AK8-G (DS-M01) — a kind-checked store rejects a write of another kind
-- ============================================================================

/-- A state holding `objs` and nothing else. -/
private def stateWith (objs : List (ObjId × KernelObject)) : SystemState :=
  ({ objects := objs } : SeLe4n.Testing.BootstrapBuilder).buildChecked

/-- A thread with no binding, for the store tests. -/
private def plainTcb (tid : ThreadId) : TCB :=
  { tid := tid
    priority := ⟨5⟩
    domain := ⟨0⟩
    spaceCaps := .ofVector (SeLe4n.Model.TCB.spaceCellsOf (ObjId.ofNat 0) (ObjId.ofNat 0))
    ipcBuffer := SeLe4n.VAddr.ofNat 0 }

/-- AK8-G success: writing a TCB at a slot already holding a TCB succeeds. -/
def test_storeTcbChecked_same_kind_ok : IO Bool := do
  let tid : ThreadId := ThreadId.ofNat 50
  let st := stateWith [(tid.toObjId, .tcb (plainTcb tid))]
  match storeObjectKindChecked tid.toObjId (.tcb (plainTcb tid)) st with
  | .ok _ => return true
  | .error _ => return false

/-- AK8-G failure: writing a TCB at a slot holding an Endpoint is rejected. -/
def test_storeTcbChecked_cross_variant_rejected : IO Bool := do
  let tid : ThreadId := ThreadId.ofNat 51
  let st := stateWith [(tid.toObjId, .endpoint {})]
  match storeObjectKindChecked tid.toObjId (.tcb (plainTcb tid)) st with
  | .ok _ => return false
  | .error e => return e == KernelError.invalidObjectType

/-- AK8-G failure: writing an Endpoint at a slot holding a Notification is
rejected. -/
def test_storeEndpointChecked_cross_variant_rejected : IO Bool := do
  let id : ObjId := ObjId.ofNat 52
  let st := stateWith [(id, .notification { state := .idle })]
  match storeObjectKindChecked id (.endpoint {}) st with
  | .ok _ => return false
  | .error e => return e == KernelError.invalidObjectType

/-- AK8-G failure: writing a Notification at a slot holding a TCB is rejected. -/
def test_storeNotificationChecked_cross_variant_rejected : IO Bool := do
  let id : ObjId := ObjId.ofNat 53
  let st := stateWith [(id, .tcb (plainTcb (ThreadId.ofNat 53)))]
  match storeObjectKindChecked id (.notification { state := .idle }) st with
  | .ok _ => return false
  | .error e => return e == KernelError.invalidObjectType

-- ============================================================================
-- AK8-H (DS-M02) — unbinding a scheduling context clears both sides
-- ============================================================================

/-- AK8-H: when both the context and its bound thread are present, the unbind
succeeds and clears both the context's `boundThread` and the thread's binding. -/
def test_unbind_happy_path : IO Bool := do
  let scId : ObjId := ObjId.ofNat 61
  let tid : ThreadId := ThreadId.ofNat 70
  let sc : Kernel.SchedContext :=
    { scId := SchedContextId.ofObjId scId
      budget := ⟨100⟩, period := ⟨1000⟩
      budgetRemaining := ⟨100⟩
      boundThreadCode := SeLe4n.ThreadId.linkCode (some tid)
      isActive := true
      refillTailCount := 0 }
  let tcb : TCB :=
    { plainTcb tid with
      scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode
        (.bound (SchedContextId.ofObjId scId)), scBindingOwnerCode := 0 }
  let st := stateWith [(scId, .schedContext sc), (tid.toObjId, .tcb tcb)]
  match SeLe4n.Kernel.SchedContextOps.schedContextUnbind ⟨scId, by decide⟩ st with
  | .ok ((), st') =>
      match st'.objects[scId]?, st'.objects[tid.toObjId]? with
      | some (.schedContext sc'), some (.tcb tcb') =>
          return sc'.boundThread == none && sc'.isActive == false
                 && tcb'.schedContextBinding == .unbound
      | _, _ => return false
  | .error _ => return false

-- ============================================================================
-- AK8-I (DS-M03) — a CNode is its slot array; phantom keys never enter
-- ============================================================================

/-- AK8-I: a CNode answers each slot from its slot array. -/
def test_cnode_reads_its_slots : IO Bool := do
  let cap : Capability :=
    (Capability.of (.object (ObjId.ofNat 100)) AccessRightSet.empty)
  let cn : CNode :=
    CNode.ofList 4 [(SeLe4n.Slot.ofNat 0, cap), (SeLe4n.Slot.ofNat 5, cap)]
  -- 2^4 = 16; both keys (0, 5) are within range.
  return cn.lookup (SeLe4n.Slot.ofNat 5) == some cap &&
    cn.lookup (SeLe4n.Slot.ofNat 1) == none

/-- AK8-I phantom key: a key at or past `2 ^ radixWidth` cannot enter a CNode.
WS-ZA ZA5.3: the slot array has no entry there (`CNode.slots_agree`), so the
insert leaves the CNode unchanged: the lookup misses at slot 8, and slot 0,
where slot 8's index would land modulo the width, stays empty. -/
def test_phantom_key_insert_is_dropped : IO Bool := do
  let cap : Capability :=
    (Capability.of (.object (ObjId.ofNat 100)) AccessRightSet.empty)
  -- 2^2 = 4; key 8 is a phantom (out of radix range).
  let cn : CNode := CNode.ofList 2 [(SeLe4n.Slot.ofNat 8, cap)]
  return (cn.lookup (SeLe4n.Slot.ofNat 8)).isNone &&
    (cn.lookup (SeLe4n.Slot.ofNat 0)).isNone

-- ============================================================================
-- Suite runner
-- ============================================================================

/-- AN11-E.1 test dispatch table.  Each entry pairs an AK8 sub-item ID
with the semantically-named test function.  The runner walks the table
and prints `AK8-X.<n> PASS` or `AK8-X.<n> FAIL` per row. -/
def checkedStoreTests : List (String × IO Bool) :=
  [ ("AK8-G.1 storeTcbChecked same-kind succeeds",
       test_storeTcbChecked_same_kind_ok)
  , ("AK8-G.2 storeTcbChecked cross-variant rejected",
       test_storeTcbChecked_cross_variant_rejected)
  , ("AK8-G.3 storeEndpointChecked cross-variant rejected",
       test_storeEndpointChecked_cross_variant_rejected)
  , ("AK8-G.4 storeNotificationChecked cross-variant rejected",
       test_storeNotificationChecked_cross_variant_rejected)
  , ("AK8-H.1 unbind clears both sides",
       test_unbind_happy_path)
  , ("AK8-I.1 CNode reads its slots",
       test_cnode_reads_its_slots)
  , ("AK8-I.2 phantom-key insert dropped",
       test_phantom_key_insert_is_dropped) ]

def runAll : IO Bool := do
  IO.println s!"AK8 coverage suite: {checkedStoreTests.length} rows"
  let mut allOk : Bool := true
  for (label, body) in checkedStoreTests do
    try
      let ok ← body
      if ok then
        IO.println s!"PASS  {label}"
      else
        IO.println s!"FAIL  {label}"
        allOk := false
    catch e =>
      IO.println s!"FAIL  {label}: {e.toString}"
      allOk := false
  return allOk

end SeLe4n.Testing.CheckedStoreCoverage

def main : IO UInt32 := do
  let ok ← SeLe4n.Testing.CheckedStoreCoverage.runAll
  if ok then
    IO.println "checked_store_coverage_suite: ALL PASS"
    return 0
  else
    IO.println "checked_store_coverage_suite: FAILURES"
    return 1
