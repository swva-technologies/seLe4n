-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Concurrency.Locks.LockSet
import SeLe4n.Kernel.Concurrency.Locks.LockSetTransitions
-- **WS-OD (`v0.35.4`)**: the `.tcbSuspend` footprint is rooted at the
-- state-resolved cancellation footprint and lives beside it; the inventory
-- registers it where it is defined.
import SeLe4n.Kernel.IPC.CrossCore.Cancellation
import SeLe4n.PackedString

/-!
# WS-SM SM3.B — LockSet theorem inventory

Aggregates the SM3.B substantive theorems into a single typed
inventory with size and per-category witnesses.  Mirrors the
SM2.D `LockPrimitives.lean` pattern.

The inventory has four categories matching the plan §5.2 sub-tasks
(the SM3.B.1 / SM3.B.2 projection layer — `KernelObject.lockKind`,
`LockId.fromObject`, `LockId.lookup` — went with the lock words at WS-LS
LS3.1; a lock is a key of the ghost lock table, not a field to project):

* `.lockSet` — SM3.B.3 per-transition lockSet definitions (25
  transitions).
* `.consistency` — SM3.B.4 per-transition lockSet_consistent
  theorems (25 entries).
* `.acquireSort` — SM3.B.5/B.6/B.7/B.8 lockAcquireSequence + the
  three ordered/complete/canonical theorems.
* `.algebra` — SM3.B helper theorems (AccessMode.lub
  idempotence/commutativity/associativity, AccessMode.conflicts
  symmetry, LockSet.insertOrMerge_mem, lockSetOfList_mem_inv,
  LockSet.fst_inj_at_pairs, LockSet.union_mem_inv).

## Identifier validation

Identifiers are compile-time-validated via the `lkst!` macro,
mirroring SM3.A's `polt!` pattern.  A typo or rename fails the
build at this module's elaboration step.
-/

namespace SeLe4n.Kernel.Concurrency

open SeLe4n
open SeLe4n.Model

/-- WS-SM SM3.B: category tag for LockSet theorems. -/
inductive LockSetCategory where
  /-- Per-transition lockSet declarations. -/
  | lockSet
  /-- Per-transition lockSet_consistent theorems. -/
  | consistency
  /-- Canonical sort + ordered/complete/canonical theorems. -/
  | acquireSort
  /-- AccessMode algebra + LockSet structural helpers. -/
  | algebra
  deriving DecidableEq, Inhabited

/-- WS-SM SM3.B: a theorem entry in the LockSet inventory.

Records a description and the theorem's fully-qualified name as packed
keys (`SeLe4n.PackedString`, read back through `description` / `identifier`), a compile-time elaboration witness, and a category tag.

The `_elabCheck` field is produced by the `lkst!` macro which
emits a `let _ := @<ident>; ()` term.  The macro forces Lean's
elaborator to resolve the referenced declaration at construction
time, so a typo or stale rename fails to elaborate with "unknown
identifier '<name>'". -/
structure LockSetTheorem where
  /-- The description as one packed key (`SeLe4n.PackedString`): one
      base-2²¹ digit per scalar value behind a leading `1`.  Read it back
      through `description`. -/
  descriptionKey : Nat
  /-- The fully-qualified name, packed the same way.  Read it back through
      `identifier`. -/
  identifierKey  : Nat
  /-- The kernel's own check, per entry, that the key packs exactly the valid
      scalar values it unpacks to — what lets distinctness of the strings be
      proven from distinctness of the keys. -/
  descriptionKey_wf : isWellFormedPacked descriptionKey = true := by decide +kernel
  identifierKey_wf  : isWellFormedPacked identifierKey = true := by decide +kernel
  _elabCheck  : Unit
  category    : LockSetCategory

/-- The default entry spells the empty string twice: `1` packs no digits. -/
noncomputable instance : Inhabited LockSetTheorem :=
  ⟨{ descriptionKey := 1, identifierKey := 1, _elabCheck := (), category := default }⟩

/-- The entry's description, unpacked from its key. -/
noncomputable def LockSetTheorem.description (t : LockSetTheorem) : String := stringOfPacked t.descriptionKey

/-- The entry's fully-qualified name, unpacked from its key. -/
def LockSetTheorem.identifier (t : LockSetTheorem) : String := stringOfPacked t.identifierKey

/-- WS-SM SM3.B: build a `LockSetTheorem` with a compile-time-validated
identifier.  See SM3.A's `polt!` for the equivalent pattern. -/
syntax (name := lkstMacro) "lkst!" str ident term : term

macro_rules
  | `(lkst! $desc:str $ident:ident $cat:term) => do
      let descKey := packedStringLit desc.getString
      let identKey := packedStringLit ident.getId.toString
      `(({ descriptionKey := nat_lit $descKey,
           identifierKey := nat_lit $identKey,
           _elabCheck := (() : (fun _ => Unit) @$ident),
           category := $cat
         } : LockSetTheorem))

/-- WS-SM SM3.B: substantive theorem inventory.  Every entry's
identifier is compile-time-validated. -/
def lockSetTheorems : List LockSetTheorem :=
  [-- §2 lockSet — per-transition declarations (25 entries — one per OperationId variant)
    lkst! "lockSet for endpointSend"
      lockSet_endpointSend .lockSet,
    lkst! "lockSet for endpointReceive"
      lockSet_endpointReceive .lockSet,
    lkst! "lockSet for endpointCall"
      lockSet_endpointCall .lockSet,
    lkst! "lockSet for endpointReply"
      lockSet_endpointReply .lockSet,
    lkst! "lockSet for replyRecv"
      lockSet_replyRecv .lockSet,
    lkst! "lockSet for notificationSignal"
      lockSet_notificationSignal .lockSet,
    lkst! "lockSet for notificationWait"
      lockSet_notificationWait .lockSet,
    lkst! "lockSet for cspaceMint"
      lockSet_cspaceMint .lockSet,
    lkst! "lockSet for cspaceCopy"
      lockSet_cspaceCopy .lockSet,
    lkst! "lockSet for cspaceMove"
      lockSet_cspaceMove .lockSet,
    lkst! "lockSet for cspaceDelete"
      lockSet_cspaceDelete .lockSet,
    lkst! "lockSet for untypedRetype"
      lockSet_untypedRetype .lockSet,
    lkst! "lockSet for vspaceMap"
      lockSet_vspaceMap .lockSet,
    lkst! "lockSet for vspaceUnmap"
      lockSet_vspaceUnmap .lockSet,
    lkst! "lockSet for the address space's cache maintenance"
      lockSet_vspaceFlush .lockSet,
    lkst! "lockSet for the frame's cache maintenance"
      lockSet_pageFlush .lockSet,
    lkst! "lockSet for pageGetAddress"
      lockSet_pageGetAddress .lockSet,
    lkst! "lockSet for untypedDescribe"
      lockSet_untypedDescribe .lockSet,
    lkst! "lockSet for cnodeSlotOccupied"
      lockSet_cnodeSlotOccupied .lockSet,
    lkst! "lockSet for declassify"
      lockSet_declassify .lockSet,
    lkst! "lockSet for declassifySignal"
      lockSet_declassifySignal .lockSet,
    lkst! "lockSet for auditRead"
      lockSet_auditRead .lockSet,
    lkst! "lockSet for auditDrain"
      lockSet_auditDrain .lockSet,
    lkst! "lockSet for schedContextConfigure"
      lockSet_schedContextConfigure .lockSet,
    lkst! "lockSet for schedContextBind"
      lockSet_schedContextBind .lockSet,
    lkst! "lockSet for schedContextUnbind"
      lockSet_schedContextUnbind .lockSet,
    lkst! "lockSet for schedContextUnbindObject"
      lockSet_schedContextUnbindObject .lockSet,
    lkst! "lockSet for schedContextConsumed"
      lockSet_schedContextConsumed .lockSet,
    lkst! "lockSet for schedContextYieldTo"
      lockSet_schedContextYieldTo .lockSet,
    lkst! "lockSet for irqHandlerAck"
      lockSet_irqHandlerAck .lockSet,
    lkst! "lockSet for irqControlGet"
      lockSet_irqControlGet .lockSet,
    lkst! "lockSet for asidPoolAssign"
      lockSet_asidPoolAssign .lockSet,
    lkst! "lockSet for asidControlMakePool"
      lockSet_asidControlMakePool .lockSet,
    lkst! "lockSet for irqHandlerSetNotification"
      lockSet_irqHandlerSetNotification .lockSet,
    lkst! "lockSet for irqHandlerClear"
      lockSet_irqHandlerClear .lockSet,
    lkst! "lockSet for tcbSuspend (state-resolved, rooted at the cancellation footprint)"
      lockSet_tcbSuspendOnCore .lockSet,
    lkst! "lockSet for tcbResume"
      lockSet_tcbResume .lockSet,
    lkst! "lockSet for tcbSetPriority"
      lockSet_tcbSetPriority .lockSet,
    lkst! "lockSet for tcbSetMCPriority"
      lockSet_tcbSetMCPriority .lockSet,
    lkst! "lockSet for tcbSetIPCBuffer"
      lockSet_tcbSetIPCBuffer .lockSet,
    lkst! "lockSet for tcbSetTimeoutEndpoint"
      lockSet_tcbSetTimeoutEndpoint .lockSet,
    lkst! "lockSet for tcbSetAffinity"
      lockSet_tcbSetAffinity .lockSet,
    lkst! "lockSet for tcbSetSpace"
      lockSet_tcbSetSpace .lockSet,
    lkst! "lockSet for pageTableMap"
      lockSet_pageTableMap .lockSet,
    lkst! "lockSet for pageTableUnmap"
      lockSet_pageTableUnmap .lockSet,
    lkst! "lockSet for tcbBindNotification"
      lockSet_tcbBindNotification .lockSet,
    lkst! "lockSet for tcbUnbindNotification"
      lockSet_tcbUnbindNotification .lockSet,
    lkst! "lockSet for mintReplyCap"
      lockSet_mintReplyCap .lockSet,
    -- §3 consistency — per-transition lockSet_consistent theorems (29 entries)
    lkst! "lockSet_consistent for send"
      lockSet_consistent_send .consistency,
    lkst! "lockSet_consistent for receive"
      lockSet_consistent_receive .consistency,
    lkst! "lockSet_consistent for call"
      lockSet_consistent_call .consistency,
    lkst! "lockSet_consistent for reply"
      lockSet_consistent_reply .consistency,
    lkst! "lockSet_consistent for replyRecv"
      lockSet_consistent_replyRecv .consistency,
    lkst! "lockSet_consistent for notificationSignal"
      lockSet_consistent_notificationSignal .consistency,
    lkst! "lockSet_consistent for notificationWait"
      lockSet_consistent_notificationWait .consistency,
    lkst! "lockSet_consistent for cspaceMint"
      lockSet_consistent_cspaceMint .consistency,
    lkst! "lockSet_consistent for cspaceCopy"
      lockSet_consistent_cspaceCopy .consistency,
    lkst! "lockSet_consistent for cspaceMove"
      lockSet_consistent_cspaceMove .consistency,
    lkst! "lockSet_consistent for cspaceDelete"
      lockSet_consistent_cspaceDelete .consistency,
    lkst! "lockSet_consistent for untypedRetype"
      lockSet_consistent_untypedRetype .consistency,
    lkst! "lockSet_consistent for vspaceMap"
      lockSet_consistent_vspaceMap .consistency,
    lkst! "lockSet_consistent for vspaceUnmap"
      lockSet_consistent_vspaceUnmap .consistency,
    lkst! "lockSet_consistent for vspaceUnifyInstruction"
      lockSet_consistent_vspaceUnifyInstruction .consistency,
    lkst! "lockSet_consistent for vspaceCleanData"
      lockSet_consistent_vspaceCleanData .consistency,
    lkst! "lockSet_consistent for vspaceInvalidateData"
      lockSet_consistent_vspaceInvalidateData .consistency,
    lkst! "lockSet_consistent for vspaceCleanInvalidateData"
      lockSet_consistent_vspaceCleanInvalidateData .consistency,
    lkst! "lockSet_consistent for pageCleanData"
      lockSet_consistent_pageCleanData .consistency,
    lkst! "lockSet_consistent for pageInvalidateData"
      lockSet_consistent_pageInvalidateData .consistency,
    lkst! "lockSet_consistent for pageCleanInvalidateData"
      lockSet_consistent_pageCleanInvalidateData .consistency,
    lkst! "lockSet_consistent for pageUnifyInstruction"
      lockSet_consistent_pageUnifyInstruction .consistency,
    lkst! "lockSet_consistent for pageGetAddress"
      lockSet_consistent_pageGetAddress .consistency,
    lkst! "lockSet_consistent for untypedDescribe"
      lockSet_consistent_untypedDescribe .consistency,
    lkst! "lockSet_consistent for cnodeSlotOccupied"
      lockSet_consistent_cnodeSlotOccupied .consistency,
    lkst! "lockSet_consistent for declassify"
      lockSet_consistent_declassify .consistency,
    lkst! "lockSet_consistent for declassifySignal"
      lockSet_consistent_declassifySignal .consistency,
    lkst! "lockSet_consistent for auditRead"
      lockSet_consistent_auditRead .consistency,
    lkst! "lockSet_consistent for auditDrain"
      lockSet_consistent_auditDrain .consistency,
    lkst! "lockSet_consistent for schedContextConfigure"
      lockSet_consistent_schedContextConfigure .consistency,
    lkst! "lockSet_consistent for schedContextBind"
      lockSet_consistent_schedContextBind .consistency,
    lkst! "lockSet_consistent for schedContextUnbind"
      lockSet_consistent_schedContextUnbind .consistency,
    lkst! "lockSet_consistent for schedContextUnbindObject"
      lockSet_consistent_schedContextUnbindObject .consistency,
    lkst! "lockSet_consistent for schedContextConsumed"
      lockSet_consistent_schedContextConsumed .consistency,
    lkst! "lockSet_consistent for schedContextYieldTo"
      lockSet_consistent_schedContextYieldTo .consistency,
    lkst! "lockSet_consistent for irqHandlerAck"
      lockSet_consistent_irqHandlerAck .consistency,
    lkst! "lockSet_consistent for irqControlGet"
      lockSet_consistent_irqControlGet .consistency,
    lkst! "lockSet_consistent for asidPoolAssign"
      lockSet_consistent_asidPoolAssign .consistency,
    lkst! "lockSet_consistent for asidControlMakePool"
      lockSet_consistent_asidControlMakePool .consistency,
    lkst! "lockSet_consistent for irqHandlerSetNotification"
      lockSet_consistent_irqHandlerSetNotification .consistency,
    lkst! "lockSet_consistent for irqHandlerClear"
      lockSet_consistent_irqHandlerClear .consistency,
    lkst! "lockSet_consistent for tcbSuspend (the state-resolved footprint's kinds)"
      lockSet_tcbSuspendOnCore_correct .consistency,
    lkst! "lockSet_consistent for tcbResume"
      lockSet_consistent_tcbResume .consistency,
    lkst! "lockSet_consistent for tcbSetPriority"
      lockSet_consistent_tcbSetPriority .consistency,
    lkst! "lockSet_consistent for tcbSetMCPriority"
      lockSet_consistent_tcbSetMCPriority .consistency,
    lkst! "lockSet_consistent for tcbSetIPCBuffer"
      lockSet_consistent_tcbSetIPCBuffer .consistency,
    lkst! "lockSet_consistent for tcbSetTimeoutEndpoint"
      lockSet_consistent_tcbSetTimeoutEndpoint .consistency,
    lkst! "lockSet_consistent for tcbSetAffinity"
      lockSet_consistent_tcbSetAffinity .consistency,
    lkst! "lockSet_consistent for tcbSetSpace"
      lockSet_consistent_tcbSetSpace .consistency,
    lkst! "lockSet_consistent for pageTableMap"
      lockSet_consistent_pageTableMap .consistency,
    lkst! "lockSet_consistent for pageTableUnmap"
      lockSet_consistent_pageTableUnmap .consistency,
    lkst! "lockSet_consistent for tcbBindNotification"
      lockSet_consistent_tcbBindNotification .consistency,
    lkst! "lockSet_consistent for tcbUnbindNotification"
      lockSet_consistent_tcbUnbindNotification .consistency,
    lkst! "lockSet_consistent for mintReplyCap"
      lockSet_consistent_mintReplyCap .consistency,
    -- §4 acquireSort (6 entries — SM3.B.5/B.6/B.7/B.8 + length + perm)
    lkst! "lockAcquireSequence sorts a LockSet by LockId ascending"
      LockSet.lockAcquireSequence .acquireSort,
    lkst! "lockAcquireSequence_ordered: sorted by LockId ≤"
      LockSet.lockAcquireSequence_ordered .acquireSort,
    lkst! "lockAcquireSequence_complete: every pair appears in the sort"
      LockSet.lockAcquireSequence_complete .acquireSort,
    lkst! "lockAcquireSequence_canonical: the sort is the unique sorted permutation"
      LockSet.lockAcquireSequence_canonical .acquireSort,
    lkst! "lockAcquireSequence_length preserves cardinality"
      LockSet.lockAcquireSequence_length .acquireSort,
    lkst! "lockAcquireSequence_perm: the sort is a permutation of the input"
      LockSet.lockAcquireSequence_perm .acquireSort,
    -- §5 algebra (8 entries — AccessMode + LockSet structural)
    lkst! "AccessMode.lub idempotent"
      AccessMode.lub_idem .algebra,
    lkst! "AccessMode.lub commutative"
      AccessMode.lub_comm .algebra,
    lkst! "AccessMode.lub associative"
      AccessMode.lub_assoc .algebra,
    lkst! "AccessMode.conflicts symmetric"
      AccessMode.conflicts_symm .algebra,
    lkst! "LockSet.insertOrMerge membership trace-back"
      LockSet.insertOrMerge_mem .algebra,
    lkst! "lockSetOfList membership trace-back"
      lockSetOfList_mem_inv .algebra,
    lkst! "LockSet.fst_inj_at_pairs: pairs with same fst are equal"
      LockSet.fst_inj_at_pairs .algebra,
    lkst! "LockSet.union_mem_inv: union membership trace-back"
      LockSet.union_mem_inv .algebra,
    lkst! "LockSet.containsKey_iff: key membership iff exists mode"
      LockSet.containsKey_iff .algebra]

/-- WS-SM SM3.B: the inventory has exactly 117 entries.  A cut that adds or
removes a theorem without updating the inventory fails this count. -/
theorem lockSetTheorems_count :
    lockSetTheorems.length = 117 := by decide

/-- WS-SM SM3.B: 48 entries in the `lockSet` category: one per statically
declared OperationId variant, except that WS-SX SX77.1's cache maintenance shares
one footprint across the VSpace root's four operations and one across the
frame's four. -/
theorem lockSetTheorems_lockSet_count :
    (lockSetTheorems.filter (fun t => t.category == .lockSet)).length = 48 := by
  decide

/-- WS-SM SM3.B: 54 entries in the `consistency` category (one per statically
declared OperationId variant). -/
theorem lockSetTheorems_consistency_count :
    (lockSetTheorems.filter (fun t => t.category == .consistency)).length = 54 := by
  decide

/-- WS-SM SM3.B: 6 entries in the `acquireSort` category
(SM3.B.5..B.8 + length + perm). -/
theorem lockSetTheorems_acquireSort_count :
    (lockSetTheorems.filter (fun t => t.category == .acquireSort)).length = 6 := by
  decide

/-- WS-SM SM3.B: 9 entries in the `algebra` category. -/
theorem lockSetTheorems_algebra_count :
    (lockSetTheorems.filter (fun t => t.category == .algebra)).length = 9 := by
  decide

/-- WS-SM SM3.B: per-category counts sum to the total. -/
theorem lockSetTheorems_partition_sum :
    (lockSetTheorems.filter (fun t => t.category == .lockSet)).length +
    (lockSetTheorems.filter (fun t => t.category == .consistency)).length +
    (lockSetTheorems.filter (fun t => t.category == .acquireSort)).length +
    (lockSetTheorems.filter (fun t => t.category == .algebra)).length =
    lockSetTheorems.length := by decide

/-- WS-SM SM3.B: every inventory identifier is unique.  Kernel-checked, never
`native_decide`: the identifiers are stored as packed keys, each entry's
`identifierKey_wf` field is the kernel's own check that its key is well
formed, and `SeLe4n.nodup_map_stringOfPacked` turns distinctness of the keys
— one `decide +kernel` over `Nat`s — into distinctness of the strings they
spell.  A duplicate identifier fails this proof in the kernel. -/
theorem lockSetTheorems_identifiers_nodup :
    (lockSetTheorems.map (·.identifier)).Nodup :=
  nodup_map_stringOfPacked LockSetTheorem.identifierKey (fun t _ => t.identifierKey_wf)
    (by decide +kernel)

/-- WS-SM SM3.B: every inventory description is unique — the same key-level
argument as `lockSetTheorems_identifiers_nodup`, over `descriptionKey`. -/
theorem lockSetTheorems_descriptions_nodup :
    (lockSetTheorems.map (·.description)).Nodup :=
  nodup_map_stringOfPacked LockSetTheorem.descriptionKey (fun t _ => t.descriptionKey_wf)
    (by decide +kernel)

/-- WS-SM SM3.B.4 aggregate count: there is exactly one consistency entry per
OperationId variant **that declares a static footprint**, which witnesses
*coverage* of the plan §5.2.SM3.B.4 obligation across every modeled kernel
transition that has something to be consistent about.

`v0.35.190`: stated over `declaresStaticLockFootprint` rather than against
`OperationId.count`, because `.cspaceRevoke` declares no static footprint — the
CDT walk's CNode set is unbounded and a `LockSet` is capped — so demanding an
entry for it would force a footprint to exist in order to satisfy a number,
which is the substitution this project retires everywhere else.  The exemption
is a total classification with its own `_false_iff` pin, not an off-by-one. -/
theorem lockSet_consistent_aggregate_covers_every_syscall :
    (lockSetTheorems.filter (fun t => t.category == .consistency)).length =
    (OperationId.all.filter declaresStaticLockFootprint).length := by decide

end SeLe4n.Kernel.Concurrency
