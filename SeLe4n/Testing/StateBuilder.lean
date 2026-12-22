-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n
import SeLe4n.Model.FrozenState
import SeLe4n.Testing.ObjectRepr
import SeLe4n.Testing.RecordDecisions

open SeLe4n.Model

namespace SeLe4n.Testing

/--
Testing DSL for composing bootstrap states from finite override tables.

Later entries win because DSL combinators prepend to each list.
-/
structure BootstrapBuilder where
  machine : SeLe4n.MachineState := default
  objects : List (SeLe4n.ObjId × KernelObject) := []
  runnable : List SeLe4n.ThreadId := []
  current : Option SeLe4n.ThreadId := none
  /-- The lines at seL4's `IRQSignal` (WS-ZA ZA6.32). -/
  irqSignalLines : List SeLe4n.Irq := []
  lifecycleObjectTypes : List (SeLe4n.ObjId × KernelObjectType) := []
  -- AN11-F (LOW): `panic!` in `withObject` requires `Inhabited
  -- BootstrapBuilder` for the return type.  Every field above carries a
  -- default, so the derivation is total.
  deriving Inhabited

/-- WS-ZA ZA5.4: a ledger entry read back as the write it encodes (the suites'
addresses all fit a word), or `none` for a tag the HAL does not decode. -/
def physicalWriteOfWords : UInt64 × UInt64 × UInt64 → Option Kernel.Architecture.PhysicalWrite
  | (0, a, _) => some (.zeroPage (SeLe4n.PAddr.ofNat a.toNat))
  | (1, a, v) => some (.storeDescriptor (SeLe4n.PAddr.ofNat a.toNat) v)
  | (2, a, _) => some (.invalidateAsid (SeLe4n.ASID.ofNat a.toNat))
  | (3, a, v) => some (.storeUserWord (SeLe4n.PAddr.ofNat a.toNat) v)
  | (4, a, v) => some (.storeTableDescriptor (SeLe4n.PAddr.ofNat a.toNat) v)
  | _ => none

/-- The writes a ledger holds, read off its buffer as the HAL reads them. -/
def ledgerWrites (l : Kernel.Architecture.PhysicalWriteLedger) : List Kernel.Architecture.PhysicalWrite :=
  (Kernel.Architecture.decodeLedger l.bytes l.count).filterMap physicalWriteOfWords

/-- The writes a state owes, read off its ledger. -/
def pendingWrites (st : SystemState) : List Kernel.Architecture.PhysicalWrite :=
  ledgerWrites st.drainedPhysicalWrites

/-- **Words a user wrote into RAM**, as the host harness models them.  Machine
memory is proof-only, so ghost memory takes each word for the proofs' sake
(`writeUInt64`) and the entry-word buffer (`MachineState.entryWordBytes`)
gains the pair `(pa, w)` the HAL would capture there.  The pairs go in front:
the decode reads the first pair naming an address, so the newest write wins.
On hardware the HAL captures these pairs from RAM at each entry
(`ffi_capture_user_words`); the host suites have no RAM, and the pure entry
steps leave the buffer as they find it, so the pairs stand for that RAM
across steps. -/
def writeUserWords (st : SystemState) (ws : List (SeLe4n.PAddr × UInt64)) : SystemState :=
  if ws.isEmpty then st else
  { st with machine := { st.machine with
      memory := ws.foldl (fun mem (pa, w) => Kernel.Architecture.writeUInt64 mem pa w)
        st.machine.memory,
      entryWordBytes :=
        Kernel.Architecture.IpcBufferRead.encodeWordPairs ws.reverse ++ st.machine.entryWordBytes,
      entryWordCount := ws.length + st.machine.entryWordCount } }

/-- A read-write capability to frame `frameId`, the content of a thread's
buffer slot whose IPC buffer is in that frame (`withIpcBufferFrame`,
`withReceivePath`). -/
def bufferFrameCap (frameId : SeLe4n.ObjId) : Capability :=
  { target := .object frameId, rights := AccessRightSet.ofList [.read, .write] }

namespace BootstrapBuilder

def empty : BootstrapBuilder := {}

/-- AN11-F (LOW): runtime guard against sentinel ObjId at `withObject`
entry.  `ObjId.sentinel` (val = 0xFFFFFFFFFFFFFFFF) is the typed-helper
"this id is reserved" marker; placing a real object at the sentinel
would corrupt the AK7-E type-level discipline (every `Valid*Id` lookup
treats sentinel as the unconditional reject case).  Test fixtures that
try this almost always have a typo elsewhere. -/
def withObject (builder : BootstrapBuilder) (oid : SeLe4n.ObjId) (obj : KernelObject) : BootstrapBuilder :=
  if oid = SeLe4n.ObjId.sentinel then
    panic! "BootstrapBuilder.withObject: refusing to insert at ObjId.sentinel (AN11-F / TST LOW). Use a non-reserved OID per Helpers.lean's range table."
  else
    { builder with objects := (oid, obj) :: builder.objects }

def withRunnable (builder : BootstrapBuilder) (queue : List SeLe4n.ThreadId) : BootstrapBuilder :=
  { builder with runnable := queue }

def withCurrent (builder : BootstrapBuilder) (tid : Option SeLe4n.ThreadId) : BootstrapBuilder :=
  { builder with current := tid }

/-- WS-ZA ZA6.32: **line `irq` at `IRQSignal`, bound to notification `oid`**, as
`seL4_IRQControl_Get` then `seL4_IRQHandler_SetNotification` leave it: the line
in the signal set and its interrupt node (`irqNodeId`) holding a notification
capability to `oid` with the send right, carrying `badge` when one is given. -/
def withIrqHandler
    (builder : BootstrapBuilder)
    (irq : SeLe4n.Irq)
    (oid : SeLe4n.ObjId) (badge : Option SeLe4n.Badge := none) : BootstrapBuilder :=
  let cap : Capability :=
    ({ target := .object oid, rights := AccessRightSet.ofList [.write] } : Capability).withBadge badge
  { builder with
    irqSignalLines := irq :: builder.irqSignalLines
    objects := (irqNodeId irq.toNat, .cnode (CNode.ofList 0 [(irqNodeSlot, cap)])) ::
      builder.objects }

def withLifecycleObjectType
    (builder : BootstrapBuilder)
    (oid : SeLe4n.ObjId)
    (objTy : KernelObjectType) : BootstrapBuilder :=
  { builder with lifecycleObjectTypes := (oid, objTy) :: builder.lifecycleObjectTypes }

/-- **The id a test state gives slot `k`'s ASID pool object** (WS-SX SX53.2
part 8): far above every fixture's ids, and below the harness labelling's
separation boundary (`harnessSeparationBoundary`), so that under the harness
labels a fixture's pool carries the label of the fixture's roots, as a pool's
label is its object's. -/
def builderAsidPoolId (k : Nat) : SeLe4n.ObjId := SeLe4n.ObjId.ofNat (0xF_FF00 + k)

/-- Every VSpaceRoot's valid ASID among the objects, with the root's id. -/
private def builderRootAsids (objects : List (SeLe4n.ObjId × KernelObject)) :
    List (SeLe4n.ASID × SeLe4n.ObjId) :=
  objects.filterMap fun (oid, obj) =>
    match obj with
    | .vspaceRoot root => if root.asid = SeLe4n.ASID.invalid then none else some (root.asid, oid)
    | _ => none

/-- **The pool objects a test state starts with** (WS-SX SX53.2 part 4,
part 8): one in the slot of every VSpaceRoot's ASID, at `builderAsidPoolId`,
binding each root of its slot in its ASID's entry. -/
def builderAsidPoolObjects (objects : List (SeLe4n.ObjId × KernelObject)) :
    List (SeLe4n.ObjId × KernelObject) :=
  let roots := builderRootAsids objects
  (roots.map (·.1.poolSlot)).eraseDups.map fun k =>
    (builderAsidPoolId k, .asidPool
      { slot := k
        entries := roots.foldl (fun e (a, oid) =>
            if a.poolSlot = k then e.write a (asidEntryWord oid) else e)
          (AsidPoolTable.freshPool asidPoolSize (by decide)) })

/-- The pool table naming each pool object among the objects in its slot. -/
def builderAsidPools (objects : List (SeLe4n.ObjId × KernelObject)) : AsidPoolTable :=
  AsidPoolTable.withPools (objects.filterMap fun (oid, obj) =>
    match obj with
    | .asidPool p => some (p.slot, oid)
    | _ => none)

/-- **A fixture state with a pool in each slot `slots` lists** (WS-SX SX53.2
part 8): a slot that already holds a pool keeps it, with its bindings; an empty
slot gets an empty pool object, stored at `builderAsidPoolId` by the kernel's
own store, and the table names it. -/
def withAsidPoolSlots (st : SystemState) (slots : List Nat) : SystemState :=
  slots.foldl (fun st k =>
    if (st.asidPools.poolAt? k).isSome || asidPoolCount ≤ k then st else
      let oid := builderAsidPoolId k
      match storeObject oid (.asidPool { slot := k, entries := AsidPoolTable.freshPool asidPoolSize (by decide) })
          st with
      | .ok ((), st') => { st' with asidPools := st'.asidPools.makePool k oid }
      | .error _ => st) st

/-- **Put thread `tid`'s IPC buffer in a frame of its own**: frame `frameId`
at `base` (page-aligned) joins the objects, and a read-write capability to it
is written into the thread's buffer slot (`TCB.ipcBufferSlot`), where seL4's
`lookupIPCBuffer` finds the buffer: word `i` of the buffer is then at
`base + (ipcBuffer's page offset) + 8 * i`.  A RAM region is declared over the
frame when none holds it, as a frame carved from untyped memory lies in RAM.  A
thread not yet among the objects is left as it is. -/
def withIpcBufferFrame
    (builder : BootstrapBuilder)
    (tid : SeLe4n.ThreadId) (frameId : SeLe4n.ObjId) (base : SeLe4n.PAddr) : BootstrapBuilder :=
  let objects := builder.objects.map (fun (oid, o) =>
    match o with
    | .tcb t =>
      if oid == tid.toObjId then
        (oid, .tcb { t with spaceCells := t.spaceCells.set 2 (some (bufferFrameCap frameId)) })
      else (oid, o)
    | _ => (oid, o))
  let region : MemoryRegion :=
    { base := SeLe4n.PAddr.ofNat (base.toNat - base.toNat % 4096), size := 4096, kind := .ram }
  let machine := if builder.machine.addrInRange base then builder.machine
    else { builder.machine with memoryMap := region :: builder.machine.memoryMap }
  { builder with
    machine := machine
    objects := (frameId, .frame { base := base }) :: objects
    lifecycleObjectTypes := (frameId, .frame) :: builder.lifecycleObjectTypes }

/-- Extract the actual TCB priority for a thread from the builder's object list.
    Falls back to Priority 0 if the thread has no TCB entry. -/
private def lookupThreadPriority (objects : List (SeLe4n.ObjId × KernelObject)) (tid : SeLe4n.ThreadId) : SeLe4n.Priority :=
  match objects.find? (fun (oid, _) => oid == tid.toObjId) with
  | some (_, .tcb tcb) => tcb.priority
  | _ => ⟨0⟩

/-- A store holding `entries`, written in order into an empty store with room
for 16 objects (it grows as it fills).  Test-only: defined here rather than
beside the store's interface, so the kernel's compiled writes keep their own
specialisations. -/
def _root_.SeLe4n.Model.ObjectStore.ofList (entries : List (SeLe4n.ObjId × KernelObject)) :
    ObjectStore :=
  entries.foldl (fun acc kv => acc.insert kv.1 kv.2) (ObjectStore.empty 16 (by decide))

/-- Materialize a full `SystemState` from the builder tables, before the run
queue is populated. -/
private def buildUnqueued (builder : BootstrapBuilder) : SystemState :=
  {
    machine := builder.machine
    objects := ObjectStore.ofList builder.objects
    objectIndexGhost := SeLe4n.Erased.mk (builder.objects.map Prod.fst)
    objectIndexSetGhost := SeLe4n.Erased.mk
      (SeLe4n.GhostSet.ofList (builder.objects.map Prod.fst))
    -- SM4.B: per-core scheduler fields; the test builder populates only the boot core.
    scheduler := (default : SchedulerState).setCurrentOnCore
          SeLe4n.Kernel.Concurrency.bootCoreId builder.current
    cdt := builder.irqSignalLines.foldl
      (fun c l => c.withIrqLineIssued l.toNat true) CapDerivationTree.empty
    lifecycle := {
      objectTypesGhost :=
        SeLe4n.Erased.mk (builder.lifecycleObjectTypes.foldl
          (fun m (oid, ty) => m.insert oid ty) (∅ : SeLe4n.GhostMap SeLe4n.ObjId KernelObjectType))
    }
    -- WS-G3/F-P06: bind every VSpaceRoot's ASID, each in a pool made for its
    -- slot (WS-SX SX53.2 part 4)
    asidPools := builderAsidPools builder.objects
  }

/-- Link every supplied reply-blocked thread onto its server's reply-waiter
queue through the kernel's own link (`SystemState.linkReplyWaiter`), in object
order, so priority inheritance reads the waiters the TCBs name (WS-ZA ZA4.6). -/
private def linkReplyWaiters (objects : List (SeLe4n.ObjId × KernelObject))
    (st : SystemState) : SystemState :=
  objects.foldl (fun st (oid, obj) =>
    match obj with
    | .tcb t =>
      match t.blockingServer? with
      | some server => st.linkReplyWaiter (⟨oid.word⟩ : SeLe4n.ThreadId) server
      | none => st
    | _ => st) st

/-- **seL4's root-capability convention for a fixture**: a thread whose CSpace
root capability carries no guard (`cnodeGuardSize = 0`, what
`TCB.spaceCellsOf` writes) and names a CNode the builder holds gets that
CNode's root guard, a zero guard of `64 - radix` bits (`create_root_cnode`),
so a one-level root resolves a whole 64-bit address and a capability address
is its slot number.  A root capability given a guard is kept as it is. -/
def withRootGuards (objects : List (SeLe4n.ObjId × KernelObject)) :
    List (SeLe4n.ObjId × KernelObject) :=
  objects.map fun (oid, obj) =>
    match obj with
    | .tcb t =>
      match t.spaceCells[0] with
      | some cap =>
        match cap.target with
        | .object rootId =>
          if cap.cnodeGuardSize = 0 then
            match objects.find? (fun (o, _) => o == rootId) with
            | some (_, .cnode cn) =>
              let guarded : Capability := { cap with cnodeGuardSize := (64 - cn.radixWidth).toUInt8 }
              let cells := t.spaceCells.set 0 (some guarded)
              (oid, .tcb { t with spaceCells := cells })
            | _ => (oid, obj)
          else (oid, obj)
        | _ => (oid, obj)
      | none => (oid, obj)
    | _ => (oid, obj)

/-- Materialize a full `SystemState` from the builder tables.  The boot core's
run queue is filled by the kernel's own enqueue (`runEnqueueOnCore`), so each
runnable thread's TCB carries the run-queue links the selector walks (WS-ZA
ZA4.5), and each reply-blocked thread is linked under its server (ZA4.6). -/
def build (builder0 : BootstrapBuilder) : SystemState :=
  let builder := { builder0 with
    objects := withRootGuards builder0.objects ++ builderAsidPoolObjects builder0.objects }
  builder.runnable.foldl (fun st tid =>
      st.runEnqueueOnCore SeLe4n.Kernel.Concurrency.bootCoreId tid
        (lookupThreadPriority builder.objects tid))
    (linkReplyWaiters builder.objects builder.buildUnqueued)

/-- S2-F: Build a `SystemState` with post-construction invariant validation.
    Returns the state or throws if structural invariants are violated.
    Validates (runtime approximation of formal Builder invariants):
    1. No duplicate object IDs
    2. Lifecycle objectTypes reference existing objects with correct type tags
    3. Scheduler runnable threads reference existing TCB objects
    4. CNode slot table capacity bounds (4 ≤ capacity, size < capacity)
    5. IRQ handlers reference existing objects
    6. VSpaceRoot ASID uniqueness (no two VSpaceRoots share an ASID)
    7. Current thread (if set) is not in the runnable list
    8. No supplied TCB claims a run-queue place (`runCoreCode = SeLe4n.Kernel.Concurrency.numCores`, as
       `bootSafeTcbCheck` requires of a boot TCB): `build` places exactly the
       `runnable` threads, and a TCB naming a core would make its enqueue
       skip (boot core) or be refused (another core) -/
def buildValidated (builder : BootstrapBuilder) : Except String SystemState :=
  let st := builder.build
  let oids := builder.objects.map Prod.fst
  let uniqueOids := oids.eraseDups
  -- W5-D: Each check includes its number for debuggability
  -- Check 1: No duplicate object IDs in builder input
  if oids.length ≠ uniqueOids.length then
    .error s!"BuilderTestState check 1 failed: duplicate object IDs (got {oids.length} entries, {uniqueOids.length} unique)"
  -- Check 2: Lifecycle objectTypes reference existing objects with correct type
  else if builder.lifecycleObjectTypes.any (fun (oid, _) => !oids.contains oid) then
    let bad := builder.lifecycleObjectTypes.filter (fun (oid, _) => !oids.contains oid)
    .error s!"BuilderTestState check 2a failed: lifecycleObjectTypes references non-existent object ID(s): {bad.map Prod.fst}"
  else if builder.lifecycleObjectTypes.any (fun (oid, ty) =>
    match builder.objects.find? (fun (o, _) => o == oid) with
    | some (_, obj) => obj.objectType != ty
    | none => true) then
    .error "BuilderTestState check 2b failed: lifecycleObjectTypes type tag mismatch with actual object"
  -- Check 3: Runnable threads reference existing TCB objects
  else if builder.runnable.any (fun tid =>
    !builder.objects.any (fun (oid, obj) =>
      oid.toNat = tid.toNat && match obj with | .tcb _ => true | _ => false)) then
    let bad := builder.runnable.filter (fun tid =>
      !builder.objects.any (fun (oid, obj) =>
        oid.toNat = tid.toNat && match obj with | .tcb _ => true | _ => false))
    .error s!"BuilderTestState check 3 failed: runnable thread(s) do not reference existing TCB(s): {bad}"
  -- Check 8 (PR #932 review): no supplied TCB already claims a run-queue
  -- place, so the fold over `runnable` builds the queue the builder names.
  else if builder.objects.any (fun (_, obj) =>
    match obj with | .tcb t => t.runCoreCode != SeLe4n.Kernel.Concurrency.numCores | _ => false) then
    let bad := builder.objects.filterMap (fun (oid, obj) =>
      match obj with | .tcb t => if t.runCoreCode != SeLe4n.Kernel.Concurrency.numCores then some oid else none | _ => none)
    .error s!"BuilderTestState check 8 failed: supplied TCB(s) carry run-queue placement (runCoreCode ≠ SeLe4n.Kernel.Concurrency.numCores): {bad}"
  -- Check 9 (WS-ZA ZA4.6): no supplied TCB already carries reply-waiter links;
  -- `build` links each reply-blocked thread under the server it names.
  else if builder.objects.any (fun (_, obj) =>
    match obj with
    | .tcb t => t.replyWaiterPrevCode != 0 || t.replyWaiterNextCode != 0 ||
        t.replyWaitersHeadCode != 0 || t.replyWaitersCount != 0
    | _ => false) then
    let bad := builder.objects.filterMap (fun (oid, obj) =>
      match obj with
      | .tcb t => if t.replyWaiterPrevCode != 0 || t.replyWaiterNextCode != 0 ||
          t.replyWaitersHeadCode != 0 || t.replyWaitersCount != 0 then some oid else none
      | _ => none)
    .error s!"BuilderTestState check 9 failed: supplied TCB(s) carry reply-waiter links: {bad}"
  -- Check 5: every signalled line's interrupt node exists
  else if builder.irqSignalLines.any (fun l => !oids.contains (irqNodeId l.toNat)) then
    .error "BuilderTestState check 5 failed: a signalled line has no interrupt node"
  -- Check 6: VSpaceRoot ASID uniqueness
  else
    let asids := builder.objects.filterMap (fun (_, obj) =>
      match obj with | .vspaceRoot vs => some vs.asid | _ => none)
    let uniqueAsids := asids.eraseDups
    if asids.length ≠ uniqueAsids.length then
      .error "BuilderTestState check 6 failed: duplicate ASIDs across VSpaceRoot objects"
    -- Check 7: Dequeue-on-dispatch (WS-H12b) — current thread must NOT be in
    -- the runnable list. The scheduler removes the dispatched thread from the
    -- run queue before setting it as current. If current is set AND also in
    -- runnable, the state violates queueCurrentConsistent.
    else match builder.current with
    | some tid =>
      if builder.runnable.any (fun t => t.toNat == tid.toNat) then
        .error s!"BuilderTestState check 7 failed: current thread {tid.toNat} must not be in runnable list (dequeue-on-dispatch, WS-H12b)"
      else .ok st
    | none => .ok st

/-- S2-F: Build a `SystemState` with invariant validation, panicking on failure.
    Drop-in replacement for `build` that catches structural violations at test time.
    Use this for new test states instead of `build` to ensure test states satisfy
    the same structural invariants as the formal Builder. -/
def buildChecked (builder : BootstrapBuilder) : SystemState :=
  match builder.buildValidated with
  | .ok st => st
  | .error msg => panic! s!"BootstrapBuilder.buildChecked: {msg}"

end BootstrapBuilder

/-! ## Frozen fixtures

`freeze` turns a live `IntermediateState` into a `FrozenSystemState`; a test that
wants an arbitrary frozen state builds one directly instead.  Six suites each
grew their own copy of that builder, and all six left the scheduler at its empty
default — modelling a state in which objects exist and no thread is runnable,
which the live kernel cannot reach, since a thread only ever blocks from being
runnable.

That is not a cosmetic difference.  `frozenChooseThread` selects by folding
`scheduler.byPriority`, so a fixture with no buckets cannot show a wake failing
to refill one, which is how the frozen operations went five review rounds
without maintaining the run queue at all.  One builder, used by every suite, so
the shape cannot drift back per-file. -/

/-- The frozen state with nothing in it.

Six suites each carried a byte-for-byte copy of this literal.  A required frozen
field with no default (the audit epoch, the refusal ledger, the per-core caches)
then has to be added in six places, and a suite that lags behind stops
compiling — the duplication has no upside and one clear downside. -/
def emptyFrozenSystemState : FrozenSystemState :=
  { objects := freezeMap SeLe4n.ObjId.val (fun _ _ => SeLe4n.ObjId.ext)
      (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
    asidPools := AsidPoolTable.empty
    interfaceRegistry := (default : SystemState).interfaceRegistry
    cdt := .empty
    scheduler :=
      { byPriority := freezeMap SeLe4n.Priority.val (fun _ _ => SeLe4n.Priority.ext)
          (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
        threadPriority := freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext)
          (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
        membership := freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext)
          (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
        current := none
        activeDomain := ⟨0⟩
        domainTimeRemaining := 5
        domainSchedule := []
        domainScheduleIndex := 0
        configDefaultTimeSlice := 5
        replenishQueue := { entries := [], size := 0 } }
    objectTypesGhost := SeLe4n.Erased.mk ∅
    machine := default
    objectIndexGhost := SeLe4n.Erased.mk []
    objectIndexSetGhost := SeLe4n.Erased.mk ∅
    tlb := TlbState.empty
    perCoreTlb := _root_.Vector.replicate SeLe4n.Kernel.Concurrency.numCores TlbState.empty
    declassificationAuditLog := []
    declassificationAuditEpoch := 0
    declassificationRefusals := SeLe4n.Kernel.RefusalLedger.initial
    perCoreICache :=
      _root_.Vector.replicate SeLe4n.Kernel.Concurrency.numCores ICacheState.empty
    pendingIcacheMaintenance := []
    physicalWrites := .empty }

/-- A `FrozenSystemState` holding `objs`, with the run queue a live state would
have: a bucket per distinct TCB priority, holding the threads that are `.ready`.

Buckets for priorities whose threads are all blocked exist but are empty — which
is what a real freeze produces for a thread that had run before blocking, and
what lets a wake enqueue back into them. -/
def frozenStateOf (objs : List (SeLe4n.ObjId × FrozenKernelObject))
    : FrozenSystemState :=
  let rt := objs.foldl (fun acc kv =>
    acc.insert kv.1 kv.2) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  let tcbs := objs.filterMap (fun kv =>
    match kv.2 with | .tcb t => some t | _ => none)
  let prios := tcbs.foldl (fun acc t =>
    if acc.contains t.priority then acc else acc ++ [t.priority]) []
  let byPrio := prios.foldl (fun acc p =>
    acc.insert p ((tcbs.filter (fun t => t.priority == p && t.ipcState == .ready)).map
      (fun t => t.tid))) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  let thrPrio := tcbs.foldl (fun acc t =>
    acc.insert t.tid t.priority) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  let memb := tcbs.foldl (fun acc t =>
    acc.insert t.tid ()) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  { emptyFrozenSystemState with
      objects := freezeMap SeLe4n.ObjId.val (fun _ _ => SeLe4n.ObjId.ext) rt
      scheduler := { emptyFrozenSystemState.scheduler with
                       byPriority :=
                         freezeMap SeLe4n.Priority.val (fun _ _ => SeLe4n.Priority.ext) byPrio
                       threadPriority :=
                         freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext) thrPrio
                       membership :=
                         freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext) memb } }

/-- **WS-BP BP7.2**: the fixture address `offset` bytes into the user window
(`VAddr.userWindowBase`) — the lowest addresses a thread may map, and the ones
`fixtureMappableRoot`'s walk covers for `offset < 0x200000`. -/
def fixtureUserVAddr (offset : Nat) : SeLe4n.VAddr :=
  SeLe4n.VAddr.ofNat (SeLe4n.VAddr.userWindowBase + offset)

/-- **The reservation a fixture address space's tables come from**: the
boot's root-server reservation shape (`Platform.Boot.RootServerReservation`),
its buffer at `fixtureUserVAddr 0`, so its three tables lie on the walk to the
user window's first 2 MiB.  Each table page and table id is drawn from the
root's own table page, so two fixture roots never share a table: the table ids
`0xF_0000 + 4n + l` and the pages `0x4000_0000 + 0x4000 n + 0x1000 l`, for `n`
the root's page number and `l` from 1 to 3.  Its frame and slot fields are
unused: a fixture installs the tables alone. -/
def fixtureTableReservation (tableBase : SeLe4n.PAddr) : SeLe4n.Platform.RootServerReservation :=
  { thread := SeLe4n.ThreadId.ofNat 0
    base := SeLe4n.PAddr.ofNat (0x4000_0000 + 0x4000 * (tableBase.toNat / SeLe4n.pageBytes))
    bufferVAddr := fixtureUserVAddr 0
    firstObjId := SeLe4n.ObjId.ofNat (0xF_0000 + 4 * (tableBase.toNat / SeLe4n.pageBytes))
    frameSlot := SeLe4n.Slot.ofNat 0
    ramExtensions := [] }

/-- **WS-BP BP7.1 (`v0.36.13`)**: a fixture address space a frame can be mapped
into directly — a table page, and table slots at all three levels for the first
2 MiB of the user window (WS-BP BP7.2: every level's index is the one the walk
to `VAddr.userWindowBase` takes), so `VSpaceRoot.translationReady` holds at
every `fixtureUserVAddr offset` with `offset < 0x200000`.  Since `v0.36.13` a
root with no table page maps nothing, so a fixture that means to exercise a map
rather than the walk starts from this.  WS-SX SX53.3 part 3.2: its slots are
the boot's (`Platform.Boot.rootServerTableSlot`) and name the tables
`withMappableRoot` installs beside it, each recorded at its slot
(`Platform.Boot.rootServerTable`), as the boot's root-server stage installs
them; a fixture stores the root through `withMappableRoot`, never alone.  WS-SX
SX53.3 part 3.3: it is built by the boot's builder (`Platform.Boot.rootServerTableLinks`),
so its top level and its tables' entries name the tables beneath them. -/
def fixtureMappableRoot (asid : SeLe4n.ASID)
    (tableBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x7F000) : VSpaceRoot :=
  SeLe4n.Platform.Boot.rootServerTableLinks (fixtureTableReservation tableBase)
    { asid := asid, tableBaseWord := tableBase.word, tableBased := true }

/-- **A fixture address space with its tables**: `fixtureMappableRoot` at
`rootId`, and the level-1 to level-3 tables its slots name, each built by the
boot's builder (`Platform.Boot.rootServerTable`) and recorded at its slot. -/
def fixtureMappableRootObjects (rootId : SeLe4n.ObjId) (asid : SeLe4n.ASID)
    (tableBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x7F000) :
    List (SeLe4n.ObjId × KernelObject) :=
  let r := fixtureTableReservation tableBase
  (rootId, .vspaceRoot (fixtureMappableRoot asid tableBase)) ::
    [1, 2, 3].map fun l => (r.objId l, .pageTable (SeLe4n.Platform.Boot.rootServerTable r rootId l))

/-- **A fixture address space stored with its tables installed**
(`fixtureMappableRootObjects`). -/
def BootstrapBuilder.withMappableRoot (builder : BootstrapBuilder) (rootId : SeLe4n.ObjId)
    (asid : SeLe4n.ASID) (tableBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x7F000) :
    BootstrapBuilder :=
  (fixtureMappableRootObjects rootId asid tableBase).foldl (fun b o => b.withObject o.1 o.2) builder

/-- Install `tid` as the thread current on `core`.  The dispatcher refuses a
caller that is not current on the executing core
(`dispatchSyscallChecked_refuses_mismatched_core`), so a fixture that drives it
directly makes its caller current first, exactly as the trap entry finds it. -/
def withCurrentOnCore (st : SystemState) (core : SeLe4n.Kernel.Concurrency.CoreId) (tid : SeLe4n.ThreadId) :
    SystemState :=
  { st with scheduler := st.scheduler.setCurrentOnCore core (some tid) }

/-- **The compiled syscall entry**, its result in the specification's shape:
`syscallEntryCheckedK`, which the compiler runs as the routed entry the kernel
exports (`syscallEntryCheckedK_eq_routed`), each refusal handed back with its
error and a failed operand lookup refused with its lookup error.  The suites
drive the kernel through this: the specification's dispatcher is proof-only,
and the entry agrees with it on every route (`syscallEntryCheckedR_agrees`). -/
@[noinline] def syscallEntryCompiled (ctx : SeLe4n.Kernel.LabelingContext)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  SeLe4n.Kernel.syscallEntryCheckedK ctx core st (fun r => r.mapError Prod.fst)
    (fun r => r.mapError Prod.fst) (fun _ _ e _ => .error e)

/-- `syscallEntryCompiled`'s failed lookups, told apart: the syscall whose
phase the entry delivers the capability fault in and the address whose lookup
failed, or none where the entry returned or refused without a lookup failing. -/
@[noinline] def syscallEntryLookupFault? (ctx : SeLe4n.Kernel.LabelingContext)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    Option (SyscallId × SeLe4n.CPtr) :=
  SeLe4n.Kernel.syscallEntryCheckedK ctx core st (fun _ => none) (fun _ => none)
    (fun sid a _ _ => some (sid, a))

/-- The caller's registers as a user sets them to issue `decoded`: the operand
in `x0`, the message-info word carrying the operation's label in `x1`, the
inline message words in `x2`..`x5`, the reply capability in `x6` and the seL4
syscall the operation is issued with in `x7` (`writeFfiRegistersToTcb`, the
seam's own spill), and the words past the fourth in its IPC buffer. -/
def withDecodedRegisters (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : SystemState :=
  let w (i : Nat) : UInt64 := (decoded.msgRegs[i]?.map (·.word)).getD 0
  let st1 := SeLe4n.Platform.FFI.writeFfiRegistersToTcb st tid
    decoded.syscallId.syscall.number.toUInt32 decoded.capAddr.word
    (decoded.syscallId.msgInfoWithLabel decoded.msgInfo.encode.toUInt64)
    (w 0) (w 1) (w 2) (w 3) decoded.replyCPtr.word
  -- Words past the fourth go where a user puts them, the caller's IPC buffer
  -- (`ipcBufferSlotPAddr?`, a sender's read); without a buffer they are dropped,
  -- as the kernel clamps such a message to its inline words.
  match st1.getTcb? tid with
  | none => st1
  | some tcb =>
    let ws := (List.range (decoded.msgRegs.size - 4)).filterMap fun i =>
      (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferSlotPAddr? st1 tcb i false).map
        fun pa => (pa, w (4 + i))
    if decoded.msgRegs.size ≤ 4 then st1 else writeUserWords st1 ws

/-- The kernel issuing `decoded` from `tid` on `core` under `ctx`: the caller
made current on `core` (`withCurrentOnCore`), its registers set as a user sets
them (`withDecodedRegisters`), then the compiled entry. -/
def dispatchSyscallCheckedAsCurrent (ctx : SeLe4n.Kernel.LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) : Except KernelError (Unit × SystemState) :=
  syscallEntryCompiled ctx core (withDecodedRegisters (withCurrentOnCore st core tid) tid decoded)

/-- `dispatchSyscallCheckedAsCurrent` under the harness deployment labeling
(`harnessLabelingContext`), the context the simulation paths install.  Every
fixture entity is public under it, so it admits every flow a fixture makes; a
suite that exercises a refusal passes its own separated context to the checked
form above. -/
def dispatchSyscallAsCurrent (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  dispatchSyscallCheckedAsCurrent SeLe4n.Kernel.harnessLabelingContext decoded tid core st

/-- **The kernel's receive once its operand has resolved**: the receive arm's
body at endpoint `epId` and reply object `rid` (`endpointReceiveResolvedR`,
seL4-MCS `receiveIPC`): an active bound notification completed, a
non-blocking receive that finds nothing answered, a bound notification's lent
context returned before a blocking receive, then the leg (the dual receive, its
capability transfer and its donation handoff), each refusal read first and
carrying the state it was handed.  It is compiled as the receive arm runs it;
the suites call it where they name the endpoint rather than a capability to it.
The state is the one the receive left, or the one it refused in. -/
@[noinline] def receiveOnCoreUnder (ctx : SeLe4n.Kernel.LabelingContext) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (rid : Option SeLe4n.ReplyId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    SystemState × Except KernelError Unit :=
  match SeLe4n.Kernel.endpointReceiveResolvedR ctx epId tid
      (SeLe4n.ReplyId.linkCode rid) core st with
  | .ok ((), s) => (s, .ok ())
  | .error (e, s) => (s, .error e)

/-- `receiveOnCoreUnder` under the harness's labelling context. -/
def receiveOnCore (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : Option SeLe4n.ReplyId) (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    SystemState × Except KernelError Unit :=
  receiveOnCoreUnder SeLe4n.Kernel.harnessLabelingContext epId tid rid core st

/-- The thread at the head of endpoint `epId`'s send queue, if any: the sender a
receive at `epId` takes. -/
def sendQueueHead? (st : SystemState) (epId : SeLe4n.ObjId) : Option SeLe4n.ThreadId :=
  match st.getObject? epId with
  | some (.endpoint ep) => ep.sendQ.head
  | _ => none

/-- **The kernel's receive, read as a `Kernel` step**: `receiveOnCoreUnder` on
core `core`, answering the thread it took a message from (the send queue's
head in the state it was handed) or, where it blocked, the receiver itself.  A
refusal keeps only its error, as a `Kernel` step does. -/
def receiveTakingUnder (ctx : SeLe4n.Kernel.LabelingContext) (epId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (rid : Option SeLe4n.ReplyId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : Kernel SeLe4n.ThreadId := fun st =>
  match receiveOnCoreUnder ctx epId receiver rid core st with
  | (s, .ok ()) => .ok ((sendQueueHead? st epId).getD receiver, s)
  | (_, .error e) => .error e

/-- `receiveTakingUnder` under the harness's labelling context, on the boot core. -/
def receiveTaking (epId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (rid : Option SeLe4n.ReplyId) : Kernel SeLe4n.ThreadId :=
  receiveTakingUnder SeLe4n.Kernel.harnessLabelingContext epId receiver rid
    SeLe4n.Kernel.Concurrency.bootCoreId

/-- The CNode a thread with no CSpace root of its own is given by
`withCapsInRoot`: one per thread, in an id range apart from the fixtures' and
from `builderSenderFrameId`'s frames. -/
def builderHelperCNodeId (tid : SeLe4n.ThreadId) : SeLe4n.ObjId :=
  SeLe4n.ObjId.ofNat (0x10_E000 + tid.toNat % 4096)

/-- The last two slots below the top of thread `tid`'s root CNode (a radix-4
CNode of its own where it has none, `withCapsInRoot`): the slots the IPC
helpers below place an endpoint and a reply capability in.  The top slot is
left to `withReceiveSlot`'s path. -/
def helperCapSlots (st : SystemState) (tid : SeLe4n.ThreadId) : Nat × Nat :=
  let r := match st.getTcb? tid with
    | some tcb => ((st.getCNode? tcb.cspaceRoot).map (·.radixWidth)).getD 4
    | none => 4
  (2 ^ r - 3, 2 ^ r - 2)

/-- **The capability address naming `slot` of thread `tid`'s CSpace root**: the
root capability's guard, then `slot` in the root CNode's radix, in the top bits of
the 64-bit word, as seL4's `resolveAddressBits` consumes an address (guard first,
then the index, from the most significant bit).  On the radix-4 root
`withCapsInRoot` makes (guard size 60, guard 0) it is `slot` itself. -/
def rootCapAddr (st : SystemState) (tid : SeLe4n.ThreadId) (slot : Nat) : Nat :=
  match st.getTcb? tid with
  | none => slot
  | some tcb =>
    match tcb.spaceCells[0], st.getCNode? tcb.cspaceRoot with
    | some cell, some cn =>
      let g := cell.cnodeGuardSize.toNat
      let r := cn.radixWidth
      if g + r ≤ 64 then ((cell.cnodeGuard.toNat <<< r) ||| slot) <<< (64 - g - r) else slot
    | _, _ => slot

/-- **The message thread `tid` received**, read the way the thread reads it: the
kernel's receive delivers into the registers (badge `x0`, label and length from
the `MessageInfo` in `x1`, words from `x2`..`x5`, the rest from the IPC-buffer
stores the delivery left on the physical-write ledger) and keeps no copy; a step
taken below the syscall arm that stages it still holds the message itself, and
that copy is what it received.  `none` while the thread is blocked. -/
def receivedMessage? (st : SystemState) (tid : SeLe4n.ThreadId) : Option IpcMessage :=
  match st.getTcb? tid with
  | none => none
  | some t =>
    if t.ipcState != .ready then none else
    match t.pendingMessage with
    | some m => some m
    | none =>
      let fr := SeLe4n.Kernel.Architecture.readReturnFrame st tid
      (MessageInfo.decode fr.x1.toNat).map fun info =>
        let overflow : List UInt64 := (List.range (info.length - 4)).filterMap fun idx =>
          (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferSlotPAddr? st t idx true).bind
            fun pa => ((pendingWrites st).reverse.findSome? fun w =>
              match w with
              | .storeUserWord a v => if a == pa then some v else none
              | _ => none)
        { registers := ((#[fr.x2, fr.x3, fr.x4, fr.x5] ++ overflow.toArray).map
            (fun w => (⟨w⟩ : SeLe4n.RegValue))).extract 0 info.length
          badge := if fr.x0 == 0 then none else some (SeLe4n.Badge.ofWord fr.x0)
          label := info.label }

/-- **Give thread `tid` capabilities in its CSpace root**: each `(slot, cap)`
written into the root CNode its root slot names, or, where it names none, into a
radix-4 CNode of its own (`builderHelperCNodeId`) made its root with seL4's
root-task guard, so a capability address is its
slot number. -/
def withCapsInRoot (st : SystemState) (tid : SeLe4n.ThreadId)
    (caps : List (Nat × Capability)) : SystemState :=
  match st.getTcb? tid with
  | none => st
  | some tcb =>
    match st.getCNode? tcb.cspaceRoot with
    | some _ =>
      caps.foldl (fun s ic => s.storeCNodeWith tcb.cspaceRoot (·.insert (SeLe4n.Slot.ofNat ic.1) ic.2)) st
    | none =>
      let cn := builderHelperCNodeId tid
      match storeObject cn (.cnode (CNode.ofList 4 (caps.map fun ic => (SeLe4n.Slot.ofNat ic.1, ic.2)))) st with
      | .error _ => st
      | .ok ((), st1) =>
        let cell := (TCB.spaceCellOf cn TCB.cspaceRootRights).map
          (fun cap => { cap with cnodeGuardSize := 60 })
        match storeObject tid.toObjId (.tcb { tcb with spaceCells := tcb.spaceCells.set 0 cell }) st1 with
        | .ok ((), st2) => st2
        | .error _ => st

/-- **A reply-receive issued through the kernel's entry**: thread `tid` given a
capability to endpoint `epId` and one to reply object `rid` (granting as
`grant`) in its CSpace root (`withCapsInRoot`, `helperCapSlots`), then
`.replyRecv` issued from it on `core`, dispatched there (off the core's run
queue), with `msg`'s words as its message and
`label` as its label (`dispatchSyscallAsCurrent`).  The caller the reply answers
is the one the reply object records, as the kernel reads it.  The suites call it
where they name the endpoint and the reply rather than capabilities to them. -/
def replyRecvAsCurrentUnder (ctx : SeLe4n.Kernel.LabelingContext) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (grant : Bool) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) (label : Nat := 0) : Except KernelError (Unit × SystemState) :=
  let (epSlot, replySlot) := helperCapSlots st tid
  let epCap : Capability :=
    { target := .object epId, rights := AccessRightSet.ofList [.read, .write, .grant, .grantReply] }
  let replyCap : Capability :=
    { target := .replyCap rid,
      rights := AccessRightSet.ofList (if grant then [.write, .grant] else [.write]) }
  -- Dispatched first: the thread running on `core` is off that core's run queue.
  let st1 := SeLe4n.Kernel.removeRunnableOnCore
    (withCapsInRoot st tid [(epSlot, epCap), (replySlot, replyCap)]) tid core
  dispatchSyscallCheckedAsCurrent ctx
    { capAddr := SeLe4n.CPtr.ofNat (rootCapAddr st1 tid epSlot),
      msgInfo := { length := msg.registers.size, extraCaps := 0, label := label },
      syscallId := .replyRecv, msgRegs := msg.registers,
      replyCPtr := SeLe4n.CPtr.ofNat (rootCapAddr st1 tid replySlot) }
    tid core st1

/-- `replyRecvAsCurrentUnder` under the harness's labelling context. -/
def replyRecvAsCurrent (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (grant : Bool) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) (label : Nat := 0) : Except KernelError (Unit × SystemState) :=
  replyRecvAsCurrentUnder SeLe4n.Kernel.harnessLabelingContext epId tid rid msg grant core st label

/-- **The kernel's checked receive arm on an endpoint capability**, read as a
`Kernel` step on the boot core: the arm (`endpointReceiveCheckedArmR`) on a
capability to `epId`, with no reply object, so the endpoint's flow gate under
`ctx` runs first, as the entry runs it once the operand has resolved.  It
answers the thread it took a message from (the send queue's head in the state
it was handed) or, where it blocked, the receiver itself. -/
def receiveTakingChecked (ctx : SeLe4n.Kernel.LabelingContext) (epId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) : Kernel SeLe4n.ThreadId := fun st =>
  match SeLe4n.Kernel.endpointReceiveCheckedArmR ctx receiver false (SeLe4n.CPtr.ofNat 0)
      SeLe4n.Kernel.Concurrency.bootCoreId
      { target := .object epId, rights := AccessRightSet.ofList [.read] } st with
  | .ok ((), s) => .ok ((sendQueueHead? st epId).getD receiver, s)
  | .error (e, _) => .error e

/-- **`decoded` issued through the kernel's entry on `cap`**: `cap` written into
slot `slot` of thread `tid`'s CSpace root (`withCapsInRoot`) and `decoded` issued
from `tid` on `core` with its operand naming that slot (`rootCapAddr`,
`dispatchSyscallCheckedAsCurrent`), so the entry looks it up, selects the
operation from its type and routes the message as it does every other. -/
def invokeCapThroughEntry (ctx : SeLe4n.Kernel.LabelingContext) (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (core : SeLe4n.Kernel.Concurrency.CoreId) (cap : Capability)
    (slot : Nat) (st : SystemState) : Except KernelError (Unit × SystemState) :=
  let st1 := withCapsInRoot st tid [(slot, cap)]
  dispatchSyscallCheckedAsCurrent ctx
    { decoded with capAddr := SeLe4n.CPtr.ofNat (rootCapAddr st1 tid slot) } tid core st1

/-- **The kernel's arm for `decoded` on an operand that resolved to `cap`**:
`tid` made current on `core` with its registers set to issue `decoded`
(`withCurrentOnCore`, `withDecodedRegisters`), then the arm the entry runs once
its operand capability and extra capabilities have looked up
(`replyOperandArmThenTaintR` for a reply, `sendOperandArmThenTaintR` and
`callOperandArmThenTaintR` for a send or call, `transferringOperandArmThenTaintR`
for one carrying extra capabilities, `invocationOperandArmR` for an object
invocation), handed `cap`.  These are the arms of a message its registers hold
(at most four words); a longer message goes through the entry
(`invokeCapThroughEntry`), which routes it.  The suites call it where a fixture
names the capability rather than placing it in the caller's CSpace. -/
def invokeWithCapAsCurrentRefusing (ctx : SeLe4n.Kernel.LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (cap : Capability) (st : SystemState) :
    SystemState × Except (KernelError × SystemState) (Unit × SystemState) :=
  let st1 := withDecodedRegisters (withCurrentOnCore st core tid) tid decoded
  match st1.getTcb? tid with
  -- A current thread with no TCB: the entry refuses it before any arm, with
  -- `objectNotFound` (`syscallEntryRoutedWith`).
  | none => (st1, .error (.objectNotFound, st1))
  | some tcb =>
    let rf := tcb.registerContext
    let arm : Option Capability → RefusalCarrying Unit :=
      if decoded.syscallId == .reply then
        SeLe4n.Kernel.replyOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout rf
          decoded.msgInfo.length decoded.msgInfo.extraCaps decoded.msgInfo.label tid core
          (SeLe4n.Kernel.syscallRequiredRight .reply)
      else if (decoded.syscallId == .send || decoded.syscallId == .call) &&
          decoded.msgInfo.extraCaps != 0 then
        SeLe4n.Kernel.transferringOperandArmThenTaintR ctx decoded.syscallId rf
          decoded.msgInfo.length tid core (SeLe4n.Kernel.syscallRequiredRight decoded.syscallId)
      else if decoded.syscallId == .send then
        SeLe4n.Kernel.sendOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout rf
          decoded.msgInfo.length tid core (SeLe4n.Kernel.syscallRequiredRight .send)
      else if decoded.syscallId == .call then
        SeLe4n.Kernel.callOperandArmThenTaintR ctx SeLe4n.arm64DefaultLayout rf
          decoded.msgInfo.length tid core (SeLe4n.Kernel.syscallRequiredRight .call)
      else
        SeLe4n.Kernel.invocationOperandArmR ctx decoded.syscallId decoded.capAddr
          (SeLe4n.Kernel.routedExtraCapCount decoded.syscallId rf) rf tid core
    (st1, arm (some cap) st1)

/-- `invokeWithCapAsCurrentRefusing` answering the error alone. -/
def invokeWithCapAsCurrent (ctx : SeLe4n.Kernel.LabelingContext) (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (core : SeLe4n.Kernel.Concurrency.CoreId) (cap : Capability)
    (st : SystemState) : Except KernelError (Unit × SystemState) :=
  (invokeWithCapAsCurrentRefusing ctx decoded tid core cap st).2.mapError Prod.fst

/-- **Did a refused arm write anything?**  The state the arm refused in, `s`,
against the state it was handed, `st1`: every object and, on every core, the
run queue and the current thread.  A refusal reports the state it was refused
in, and the kernel checks before it writes, so the two agree. -/
def refusalWroteNothing (st1 s : SystemState) : Bool :=
  st1.objects.toList == s.objects.toList &&
  SeLe4n.Kernel.Concurrency.allCores.all fun c =>
    st1.runQueueWalk c == s.runQueueWalk c &&
    st1.scheduler.currentOnCore c == s.scheduler.currentOnCore c

/-- **The state a suite reads after a refusal**: the caller's own pre-state `st`
when the arm wrote nothing (the arm's input differs from `st` only by the
harness's register and current-thread setup), else the state the arm refused
in, so an arm that writes before it refuses fails every unchanged-state check. -/
def refusalStateFor (st st1 s : SystemState) : SystemState :=
  if refusalWroteNothing st1 s then st else s

/-- **A reply issued through the kernel's reply arm**: thread `tid` made current
on `core` and its registers set to issue `.reply` with `msg`'s words and
`label`, then the arm the entry runs once its operand has resolved to a reply
capability to reply object `rid` (granting as `grant`), through
`invokeWithCapAsCurrent`.  The caller answered is the one the reply object
records, as the kernel reads it.  The suites call it where a fixture names the
reply object rather than placing a capability to it in the replier's CSpace. -/
def replyWithCapAsCurrentUnder (ctx : SeLe4n.Kernel.LabelingContext) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (grant : Bool)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) (label : Nat := 0) :
    Except KernelError (Unit × SystemState) :=
  invokeWithCapAsCurrent ctx
    { capAddr := SeLe4n.CPtr.ofNat 0,
      msgInfo := { length := msg.registers.size, extraCaps := 0, label := label },
      syscallId := .reply, msgRegs := msg.registers }
    tid core
    { target := .replyCap rid,
      rights := AccessRightSet.ofList (if grant then [.write, .grant] else [.write]) } st

/-- `replyWithCapAsCurrentUnder` under the harness's labelling context. -/
def replyWithCapAsCurrent (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (grant : Bool) (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (label : Nat := 0) : Except KernelError (Unit × SystemState) :=
  replyWithCapAsCurrentUnder SeLe4n.Kernel.harnessLabelingContext tid rid msg grant core st label

/-- **A reply through the kernel's reply arm, with the state it answered**:
`replyWithCapAsCurrentUnder`'s reply, answering the state it wrote, or on a
refusal `refusalStateFor`'s reading of the state it refused in. -/
def replyStateAsCurrentUnder (ctx : SeLe4n.Kernel.LabelingContext) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) (grant : Bool)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) (label : Nat := 0) :
    SystemState × Except KernelError Unit :=
  match invokeWithCapAsCurrentRefusing ctx
      { capAddr := SeLe4n.CPtr.ofNat 0,
        msgInfo := { length := msg.registers.size, extraCaps := 0, label := label },
        syscallId := .reply, msgRegs := msg.registers }
      tid core
      { target := .replyCap rid,
        rights := AccessRightSet.ofList (if grant then [.write, .grant] else [.write]) } st with
  | (st1, .error (e, sRef)) => (refusalStateFor st st1 sRef, .error e)
  | (_, .ok ((), s)) => (s, .ok ())

/-- `replyStateAsCurrentUnder` under the harness's labelling context. -/
def replyStateAsCurrent (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (msg : IpcMessage)
    (grant : Bool) (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (label : Nat := 0) : SystemState × Except KernelError Unit :=
  replyStateAsCurrentUnder SeLe4n.Kernel.harnessLabelingContext tid rid msg grant core st label

/-- **A reply through the kernel's arm, read in the specification's shape**:
`replier` replies to `target` with a reply capability to the reply object
`target` is linked to (`replyWithCapAsCurrentUnder`), answering the state the
arm wrote (on a refusal, `refusalStateFor`'s reading) and the reschedule it raised on another
core.  A reply records a cross-core wake as that core's reschedule flag, so the
flags are read off a run from a state whose other cores' flags are clear: a
flag already pending says nothing about this reply. -/
def replyArmAsCurrentUnder (ctx : SeLe4n.Kernel.LabelingContext)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) (grant : Bool := false) :
    SystemState × Except KernelError
      (Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  let rid : SeLe4n.ReplyId := match st.getTcb? target with
    | some t => t.replyObject.getD ⟨0⟩
    | none => ⟨0⟩
  match replyStateAsCurrentUnder ctx replier rid msg grant core st with
  | (sRef, .error e) => (sRef, .error e)
  | (s, .ok ()) =>
    let cleared := SeLe4n.Kernel.Concurrency.allCores.foldl
      (fun sc c => if c == core then sc else sc.setReschedulePendingOnCore c false) st.scheduler
    let raised := match replyWithCapAsCurrentUnder ctx replier rid msg grant core
        { st with scheduler := cleared } with
      | .ok ((), s') => (SeLe4n.Kernel.Concurrency.allCores.find? (fun c =>
          c != core && s'.scheduler.reschedulePendingOnCore c)).map
          (fun c => (c, SeLe4n.Kernel.Concurrency.SgiKind.reschedule))
      | .error _ => none
    (s, .ok raised)

/-- `replyArmAsCurrentUnder` under the harness's labelling context. -/
def replyArmAsCurrent (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) (grant : Bool := false) :
    SystemState × Except KernelError
      (Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  replyArmAsCurrentUnder SeLe4n.Kernel.harnessLabelingContext replier target msg core st grant

/-- **The reschedule a kernel step raised on a core other than `core`**: the step
run again from `st` with every other core's reschedule flag clear, and the first
core whose flag it set.  A step records a cross-core wake as that core's flag,
and a flag already pending says nothing about this step, so it is read off the
cleared run. -/
def raisedRemoteSgi (step : SystemState → Option SystemState)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind) :=
  let cleared := SeLe4n.Kernel.Concurrency.allCores.foldl
    (fun sc c => if c == core then sc else sc.setReschedulePendingOnCore c false) st.scheduler
  match step { st with scheduler := cleared } with
  | some s' => (SeLe4n.Kernel.Concurrency.allCores.find? (fun c =>
      c != core && s'.scheduler.reschedulePendingOnCore c)).map
      (fun c => (c, SeLe4n.Kernel.Concurrency.SgiKind.reschedule))
  | none => none

/-- **A send or call through the kernel's arm, in the specification's answer
shape**: thread `tid` issues `sid` (`.send`, `.nbSend` or `.call`) on `core`
with the message its frame holds (the length, extra-capability count and label
in `x1`, the words in `x2`-`x5`, as `tcbWithSenderFrame` stages them) through a
capability to endpoint `ep` carrying `payload`'s badge and grant rights
(`invokeWithCapAsCurrent`).  Answers the state the arm wrote (the pre-state on a
refusal) and the reschedule it raised on another core (`raisedRemoteSgi`). -/
def ipcSendAsCurrentUnder (ctx : SeLe4n.Kernel.LabelingContext) (sid : SyscallId)
    (ep : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (payload : SeLe4n.Kernel.SendPayload)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    SystemState × Except KernelError
      (Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  let regs : SeLe4n.RegisterFile := match st.getTcb? tid with
    | some t => t.registerContext
    | none => default
  let info : MessageInfo := (MessageInfo.decode (regs.gpr ⟨1⟩).val).getD
    { length := 0, extraCaps := 0, label := 0 }
  let words : Array SeLe4n.RegValue :=
    ((#[2, 3, 4, 5] : Array Nat).map (fun i => regs.gpr ⟨i⟩)).extract 0 info.length
  let rights : List AccessRight := [.write] ++ (if payload.grant then [.grant] else [])
    ++ (if payload.grantReply then [.grantReply] else [])
  let cap : Capability :=
    { target := .object ep, rights := AccessRightSet.ofList rights,
      badgeWord := payload.badge.getD SeLe4n.Badge.zero, badged := payload.badge.isSome }
  -- Dispatched first: the thread running on `core` is off that core's run queue.
  let run (s : SystemState) :=
    invokeWithCapAsCurrent ctx
      { capAddr := SeLe4n.CPtr.ofNat 0, msgInfo := info, syscallId := sid, msgRegs := words }
      tid core cap (SeLe4n.Kernel.removeRunnableOnCore s tid core)
  let decoded : SyscallDecodeResult :=
    { capAddr := SeLe4n.CPtr.ofNat 0, msgInfo := info, syscallId := sid, msgRegs := words }
  match invokeWithCapAsCurrentRefusing ctx decoded tid core cap
      (SeLe4n.Kernel.removeRunnableOnCore st tid core) with
  | (st1, .error (e, sRef)) => (refusalStateFor st st1 sRef, .error e)
  | (_, .ok ((), s)) =>
    (s, .ok (raisedRemoteSgi (fun s0 => match run s0 with
      | .ok ((), s1) => some s1 | .error _ => none) core st))

/-- `ipcSendAsCurrentUnder` under the harness's labelling context. -/
def ipcSendAsCurrent (sid : SyscallId) (ep : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (payload : SeLe4n.Kernel.SendPayload) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) :
    SystemState × Except KernelError
      (Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  ipcSendAsCurrentUnder SeLe4n.Kernel.harnessLabelingContext sid ep tid payload core st

/-- `ipcSendAsCurrentUnder` for a `.call`, in the shape of the specification's
call dispatch: the capability-transfer summary beside the reschedule.  The
kernel reports a transfer in the receiver's frame, not as a value, so the
summary is empty; a suite that checks a transfer reads the receiver's frame. -/
def ipcCallDispatchAsCurrentUnder (ctx : SeLe4n.Kernel.LabelingContext) (ep : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (payload : SeLe4n.Kernel.SendPayload)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    SystemState × Except KernelError (CapTransferSummary ×
      Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  match ipcSendAsCurrentUnder ctx .call ep tid payload core st with
  | (s, .ok sgi) => (s, .ok ({}, sgi))
  | (s, .error e) => (s, .error e)

/-- `ipcCallDispatchAsCurrentUnder` under the harness's labelling context. -/
def ipcCallDispatchAsCurrent (ep : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (payload : SeLe4n.Kernel.SendPayload) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) :
    SystemState × Except KernelError (CapTransferSummary ×
      Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  ipcCallDispatchAsCurrentUnder SeLe4n.Kernel.harnessLabelingContext ep tid payload core st

/-- `ipcCallDispatchAsCurrentUnder` for any sending syscall `sid`. -/
def ipcSendDispatchAsCurrentUnder (ctx : SeLe4n.Kernel.LabelingContext) (sid : SyscallId)
    (ep : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (payload : SeLe4n.Kernel.SendPayload)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    SystemState × Except KernelError (CapTransferSummary ×
      Option (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind)) :=
  match ipcSendAsCurrentUnder ctx sid ep tid payload core st with
  | (s, .ok sgi) => (s, .ok ({}, sgi))
  | (s, .error e) => (s, .error e)

/-- `ipcSendAsCurrentUnder` as a `Kernel` step on the boot core: a refusal keeps
only its error, as a `Kernel` step does. -/
def ipcSendKernelUnder (ctx : SeLe4n.Kernel.LabelingContext) (sid : SyscallId)
    (ep : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (payload : SeLe4n.Kernel.SendPayload) :
    Kernel Unit := fun st =>
  match ipcSendAsCurrentUnder ctx sid ep tid payload SeLe4n.Kernel.Concurrency.bootCoreId st with
  | (s, .ok _) => .ok ((), s)
  | (_, .error e) => .error e

/-- `ipcSendKernelUnder` under the harness's labelling context. -/
def ipcSendKernel (sid : SyscallId) (ep : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (payload : SeLe4n.Kernel.SendPayload) : Kernel Unit :=
  ipcSendKernelUnder SeLe4n.Kernel.harnessLabelingContext sid ep tid payload

/-- `ipcSendKernel` answering the capability-transfer summary the specification's
call answers: empty, since the kernel reports a transfer in the receiver's frame
and CSpace (`ipcCallDispatchAsCurrentUnder`). -/
def ipcSendKernelSummary (sid : SyscallId) (ep : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (payload : SeLe4n.Kernel.SendPayload) : Kernel CapTransferSummary := fun st =>
  match ipcSendKernel sid ep tid payload st with
  | .ok ((), s) => .ok ({}, s)
  | .error e => .error e

/-- `replyArmAsCurrent` as a `Kernel` step on the boot core. -/
def replyKernel (replier target : SeLe4n.ThreadId) (msg : IpcMessage) : Kernel Unit := fun st =>
  match replyArmAsCurrent replier target msg SeLe4n.Kernel.Concurrency.bootCoreId st with
  | (s, .ok _) => .ok ((), s)
  | (_, .error e) => .error e

/-- **The compiled fault entry, in the specification's answer shape**: the state
`faultEntryStepStateImpl` commits (the compiled form of `faultEntryStepState`)
and the reschedules it raised, read off the flags as the specification's SGI list
is (`faultEntryStep_eq_state`). -/
def faultEntryStepCompiled (lctx : SeLe4n.Kernel.LabelingContext) (st : SystemState)
    (ectx : SeLe4n.Kernel.Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64) :
    List (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind) × SystemState :=
  let s := SeLe4n.Kernel.faultEntryStepStateImpl lctx st ectx w coreId
  (SeLe4n.Kernel.sgisOfRaised
    (st.scheduler.reschedulePending.raised s.scheduler.reschedulePending), s)

/-- The compiled unknown-syscall entry, as `faultEntryStepCompiled` reads the
fault entry (`unknownSyscallEntryStep_eq_state`). -/
def unknownSyscallEntryStepCompiled (lctx : SeLe4n.Kernel.LabelingContext) (st : SystemState)
    (ectx : SeLe4n.Kernel.Architecture.ExceptionContext) (w : FaultRegisterWindow) (coreId : UInt64) :
    List (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind) × SystemState :=
  let s := SeLe4n.Kernel.unknownSyscallEntryStepStateImpl lctx st ectx w coreId
  (SeLe4n.Kernel.sgisOfRaised
    (st.scheduler.reschedulePending.raised s.scheduler.reschedulePending), s)

/-- **A fault delivered through the kernel's compiled delivery, in the
specification's answer shape**: `faultDeliverCheckedOf` handed the fault's words
(`faultDeliverCheckedWords_eq`: the specification's delivered state), with the
disposition read off the state it wrote (the faulting thread holds the fault
and waits on its handler's endpoint, or it was suspended) and the reschedule it
raised on another core. -/
def faultDeliverCompiled (ctx : SeLe4n.Kernel.LabelingContext) (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext)
    (core : SeLe4n.Kernel.Concurrency.CoreId) :
    SystemState × SeLe4n.Kernel.FaultDeliveryResult :=
  let run (s : SystemState) :=
    SeLe4n.Kernel.faultDeliverCheckedOf ctx s tid core (ThreadFaultWords.ofFault f fctx)
  let s := run st
  let disposition : SeLe4n.Kernel.FaultDisposition := match s.getTcb? tid with
    | some t =>
      if t.pendingFault.isNone then .suspended else
      match t.ipcState with
      | .blockedOnSend e => .delivered e
      | .blockedOnCall e => .delivered e
      | .blockedOnReply e _ => .delivered e
      | _ => .suspended
    | none => .suspended
  (s, { disposition := disposition, sgi := raisedRemoteSgi (fun s0 => some (run s0)) core st })

/-- **A capability transfer through the kernel's in-place loop**: up to three
capabilities run through `capStepsApply` and `capStepsInfo`, the compiled loop
`ipcUnwrapCapsLoop_eq_capSteps` proves equal to the specification's
`ipcUnwrapCaps`.  `ep` is the endpoint the message was sent on (badged
capabilities to it unwrap); `slot?` is the receive slot, `none` when the receiver
has none.  Returns the state the transfer leaves and its report
(`CapTransferSummary.capInfo`: the count processed plus four times the mask of
the unwrapped ones). -/
def capTransferCompiled (caps : Array TransferCap) (ep : SeLe4n.ObjId) (rt : TCB)
    (slot? : Option SeLe4n.Kernel.CSpaceAddr) (st : SystemState) : SystemState × Nat :=
  let c (j : Nat) : Capability := (caps[j]?.map (·.cap)).getD default
  let rc (j : Nat) : SeLe4n.ObjId := (caps[j]?.map (·.srcSlot.cnode)).getD default
  let rs (j : Nat) : SeLe4n.Slot := (caps[j]?.map (·.srcSlot.slot)).getD default
  let n := min caps.size 3
  let (free, dcn, dsl) := match slot? with
    | some d => (true, d.cnode, d.slot)
    | none => (false, ep, default)
  (SeLe4n.Kernel.capStepsApply ep true rt.spaceCells[2] rt.ipcBuffer (c 0) (c 1) (c 2)
      (rc 0) (rs 0) (rc 1) (rs 1) (rc 2) (rs 2) dcn dsl 0 n free st,
   SeLe4n.Kernel.capStepsInfo ep true (c 0) (c 1) (c 2) (rc 0) (rs 0) (rc 1) (rs 1)
      (rc 2) (rs 2) dcn dsl st 0 n free 0 0)

/-- **What a receive reported about the capabilities it took**, read where the
kernel writes it: the receiver's `x1` message info, whose `extraCaps` (bits 7-8)
and `capsUnwrapped` (bits 9-11) fields are the transfer's count and unwrapped
mask, `CapTransferSummary.capInfo`'s encoding (`MessageInfo.encode`). -/
def receivedCapInfo (st : SystemState) (tid : SeLe4n.ThreadId) : Nat :=
  ((SeLe4n.Kernel.Architecture.readReturnFrame st tid).x1.toNat >>> 7) % 32

/-- **Seed the object-id ranges so the next carve draws `id`** (WS-SX SX53.1,
D87): one range `[0, bound)` (`bound` at most `2 ^ 31`), which holds every fixture untyped's id, whose
only free id is `id`, when no object holds it.  A retype draws its ids from the
range its untyped's id lies in, so a fixture that asserts on a child's id names
it here.  An id an object holds is never free (the store's bookkeeping,
`SystemState.idPoolsFresh`, which the window's admission takes in place of
checking its ids), so seeding one leaves the range with no free id. -/
def withNextObjId (st : SystemState) (id : Nat) (bound : Nat := 0x1_0000) : SystemState :=
  { st with idPools := #[SeLe4n.Model.ObjIdPool.ofRange 0 (min bound 0x8000_0000) (by omega) fun x =>
      x.toNat != id || (st.getObject? x).isSome] }

/-- Queue `entries` on core `c`, in order, through the kernel's own enqueue
(`runEnqueueOnCore`): each thread's TCB carries the run-queue links the kernel
reads (WS-ZA ZA4.5), so a fixture built this way is one the kernel could have
reached.  Each thread's TCB must already be in `st`. -/
def enqueueAllOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (entries : List (SeLe4n.ThreadId × SeLe4n.Priority)) : SystemState :=
  entries.foldl (fun s e => s.runEnqueueOnCore c e.1 e.2) st

/-- Replace core `c`'s run queue with `entries`: every thread now queued on `c` is
removed and `entries` are queued in order, all through the kernel's own removal
and enqueue, so the TCB links the kernel reads describe the new queue.  A write
to the scheduler's ghost queue alone (`setRunQueueOnCore`) changes nothing the
compiled kernel reads. -/
def replaceRunQueueOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (entries : List (SeLe4n.ThreadId × SeLe4n.Priority)) : SystemState :=
  enqueueAllOnCore ((st.runQueueWalk c).foldl (fun s t => s.runRemoveOnCore c t) st) c entries

/-- Queue scheduling context `s` on core `c`'s release queue, due at `t`: the
context's earliest pending refill becomes one refill of its full budget at `t`
and its head is used up (`budgetRemaining = 0`: seL4-MCS queues only a context
whose head refill is not yet ready; the queue's key is that refill, `SchedContext.releaseKey?`, as seL4-MCS keys
its release queue by the head refill's release time), and the context is placed
through the kernel's own `replenishOnCore`, which writes the contexts' release
links and the abstract queue together (WS-ZA ZA6.3).  A write to the
scheduler's ghost queue alone (`setReplenishQueueOnCore`) changes nothing the
compiled kernel reads.  A context the store does not hold is left unqueued. -/
def withReleaseEntryOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (s : SeLe4n.SchedContextId) (t : Nat) : SystemState :=
  SeLe4n.Kernel.replenishOnCore (st.updateSchedContext s fun sc =>
    { sc with budgetRemaining := ⟨0⟩, refillHeadPresent := true,
              refillHeadAmount := sc.budget.val, refillHeadEligibleAt := t,
              refillTailCount := 0 }) c s

/-- Runtime form of `chooseThreadOnCoreSelects`: core `c`'s selection read
through the threads' run-queue links (`chooseThreadOnCoreByLinks`, equal to
`chooseThreadOnCore` under the link refinement by `chooseThreadOnCoreByLinks_eq`). -/
def selectsByLinks (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) : Bool :=
  match SeLe4n.Kernel.chooseThreadOnCoreByLinks st c with
  | .ok (some t) => t == tid
  | _ => false

/-- Runtime form of `chooseThreadOnCoreIdleFallback` (see `selectsByLinks`). -/
def idleFallbackByLinks (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId) : Bool :=
  match SeLe4n.Kernel.chooseThreadOnCoreByLinks st c with
  | .ok none => true
  | _ => false

/-- WS-ZA ZA4.7: **put a message in a sender's saved registers**, where a send
syscall finds it: syscall number `x7` = send, message-info word `x1` carrying
the length and `extraCaps`, and the first four message words in `x2`–`x5`
(`arm64DefaultLayout`).  A blocked sender keeps its message there and a receive
reads it at the rendezvous (`blockedSenderMessage`), so a fixture that calls a
send transition directly stages the frame first, exactly as the trap entry
saves it.  Words past the fourth would live in the IPC buffer, as the extra
capability addresses do (`withSenderCapAddrs`); fixtures here send at most four
words. -/
def tcbWithSenderFrame (tcb : TCB) (msg : IpcMessage) (extraCaps : Nat := 0) : TCB :=
  let w (i : Nat) : UInt64 :=
    ((msg.registers[i]?.map (fun (r : SeLe4n.RegValue) => r.val)).getD 0).toUInt64
  let info : Nat := ({ length := msg.registers.size, extraCaps := extraCaps, label := 0 } : MessageInfo).encode
  let regs := SeLe4n.RegisterFile.withGprs tcb.registerContext.pc tcb.registerContext.sp
    (fun r => if r == 1 then info.toUInt64 else if r == 2 then w 0
      else if r == 3 then w 1 else if r == 4 then w 2 else if r == 5 then w 3 else 0)
  { tcb with registerContext := regs }

/-- **Give thread `tid` an IPC buffer with a receive path** (seL4's
`seL4_SetCapReceivePath`): the buffer is at `va` in the page of the frame at
`pa` (a RAM region is declared over that frame when none holds it); the frame
is the object `frameId`, whose read-write capability is in the thread's buffer
slot, where seL4's `lookupIPCBuffer` finds the buffer, and the buffer's
`receive_cnode` / `receive_index` / `receive_depth` words hold `cnodeCPtr`,
`index` and `depth`.  The receive slot is then what seL4's `getReceiveSlots`
reads (`receiveSlot?`): `cnodeCPtr` looked up in the thread's CSpace must name a
CNode, in which `index` resolves `depth` bits deep to an empty slot.  The
thread's VSpace is left as it is: the kernel reads the buffer through its frame
capability, not through a mapping. -/
def withReceivePath (st : SystemState) (tid : SeLe4n.ThreadId) (frameId : SeLe4n.ObjId)
    (va : SeLe4n.VAddr) (pa : SeLe4n.PAddr) (cnodeCPtr index depth : Nat) : SystemState :=
  match st.getTcb? tid with
  | none => st
  | some tcb =>
    let frame : FrameObject := { base := SeLe4n.PAddr.ofNat (pa.toNat - pa.toNat % 4096) }
    let tcb' := { tcb with
      ipcBuffer := va,
      spaceCells := tcb.spaceCells.set 2 (some (bufferFrameCap frameId)) }
    let word (i : Nat) : SeLe4n.PAddr := SeLe4n.PAddr.ofNat
      (pa.toNat + 8 * (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowBaseWord + i))
    let ws : List (SeLe4n.PAddr × UInt64) :=
      [(word SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReceiveCNodeWord, cnodeCPtr.toUInt64),
       (word SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReceiveIndexWord, index.toUInt64),
       (word SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReceiveDepthWord, depth.toUInt64)]
    let region : MemoryRegion :=
      { base := SeLe4n.PAddr.ofNat (pa.toNat - pa.toNat % 4096), size := 4096, kind := .ram }
    let map := if st.machine.addrInRange pa then st.machine.memoryMap
      else region :: st.machine.memoryMap
    let st0 := writeUserWords { st with machine := { st.machine with memoryMap := map } } ws
    match storeObject frameId (.frame frame) st0 with
    | .error _ => st
    | .ok ((), st1) =>
      match storeObject tid.toObjId (.tcb tcb') st1 with
      | .ok ((), st2) => st2
      | .error _ => st

/-- **The id of the frame `withSenderCapAddrs` gives thread `tid`'s buffer**:
just past the harness labelling's separation boundary
(`harnessSeparationBoundary`), where it has always been labelled, and small
enough that the object store's array, indexed by id, stays a few megabytes. -/
def builderSenderFrameId (tid : SeLe4n.ThreadId) : SeLe4n.ObjId :=
  SeLe4n.ObjId.ofNat (0x10_F000 + tid.toNat % 4096)

/-- **How many ids a test labelling's tables cover**: every id a test state
can name — the builder's ASID pools (`BootstrapBuilder.builderAsidPoolId`),
the interrupt nodes and the sender frames (`builderSenderFrameId`) — lies
below it.  A test builds its label tables (`LabelMap.ofFn`,
`LabelMap.overlay`) this wide, so a labelling written as a function over ids
reads back the same at every id the test can reach. -/
def harnessLabelTableSize : Nat := 0x11_0000

/-- **Name a sender's extra capability addresses** where seL4's
`lookupExtraCaps` reads them: the `caps_or_badges` words of its IPC buffer.  A
thread whose buffer the kernel cannot read is first given one, in a frame of
its own, with an empty receive path (`withReceivePath`, depth 0); the frame is a
page per thread, apart from `withReceiveSlot`'s. -/
def withSenderCapAddrs (st : SystemState) (tid : SeLe4n.ThreadId)
    (addrs : Array SeLe4n.CPtr) : SystemState :=
  if addrs.isEmpty then st else
  match st.getTcb? tid with
  | none => st
  | some tcb =>
    let st1 :=
      if (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferWordPAddrIn?
          (SeLe4n.Kernel.Architecture.IpcBufferRead.lookupIPCBuffer false st tcb)
          (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord 0)).isSome then st
      else withReceivePath st tid (builderSenderFrameId tid) (SeLe4n.VAddr.ofNat 0x7e0000)
        (SeLe4n.PAddr.ofNat (0x2000000 + 0x1000 * (tid.toNat % 4096))) 0 0 0
    match st1.getTcb? tid with
    | none => st1
    | some tcb1 =>
      writeUserWords st1 <| (List.range addrs.size).filterMap fun i =>
        match SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferWordPAddrIn?
            (SeLe4n.Kernel.Architecture.IpcBufferRead.lookupIPCBuffer false st1 tcb1)
            (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord i),
            addrs[i]? with
        | some pa, some a => some (pa, a.toNat.toUInt64)
        | _, _ => none

/-- `tcbWithSenderFrame` on the thread `tid` of a live state, its extra
capability addresses `capAddrs` in its IPC buffer (`withSenderCapAddrs`). -/
def withSenderFrame (st : SystemState) (tid : SeLe4n.ThreadId) (msg : IpcMessage)
    (capAddrs : Array SeLe4n.CPtr := #[]) : SystemState :=
  match st.getTcb? tid with
  | none => st
  | some tcb =>
      match storeObject tid.toObjId (.tcb (tcbWithSenderFrame tcb msg capAddrs.size)) st with
      | .ok ((), st') => withSenderCapAddrs st' tid capAddrs
      | .error _ => st

/-- **Give thread `tid` the receive slot `index` of its own root CNode**: slot
`pathSlot` of that CNode is given a capability to the CNode itself (when empty),
and the thread's receive path names it — `receive_cnode = pathSlot`,
`receive_index = index`, `receive_depth` the CNode's depth — through a buffer in a
frame `frameId` of its own (`withReceivePath`).  The frame is a page per
thread, so several receivers in one state do not share one. -/
def withReceiveSlot (st : SystemState) (tid : SeLe4n.ThreadId) (frameId : SeLe4n.ObjId)
    (index : Nat) (pathSlot : Nat := 15) : SystemState :=
  match st.getTcb? tid with
  | none => st
  | some tcb =>
    match st.getCNode? tcb.cspaceRoot with
    | none => st
    | some cn =>
      let root := tcb.cspaceRoot
      let st1 :=
        if (cn.lookup (SeLe4n.Slot.ofNat pathSlot)).isSome then st
        else st.storeCNodeWith root (·.insert (SeLe4n.Slot.ofNat pathSlot)
          { target := .object root, rights := AccessRightSet.ofList [.read, .write, .grant] })
      withReceivePath st1 tid frameId (SeLe4n.VAddr.ofNat 0x7f0000)
        (SeLe4n.PAddr.ofNat (0x1000000 + 0x1000 * (tid.toNat % 4096))) pathSlot index cn.radixWidth

/-- A CNode capability naming CNode `oid` with guard `guard` of `guardSize`
bits: seL4 keeps a CNode's guard in `cap_cnode_cap`. -/
def cnodeCapOf (oid : SeLe4n.ObjId) (guard : UInt64 := 0) (guardSize : UInt8 := 0) : Capability :=
  { target := .object oid, rights := AccessRightSet.ofList [.read, .write],
    cnodeGuard := guard, cnodeGuardSize := guardSize }

/-- seL4's index-and-depth addressing from a CNode capability
(`lookupSlotForCNodeOp`), then the capability the slot holds. -/
def pathLookupCap (root : Capability) (cptr : Nat) (depth : Nat) (st : SystemState) :
    Except KernelError Capability :=
  match SeLe4n.Kernel.lookupSlotForCNodeOp false root (SeLe4n.CPtr.ofNat cptr) depth st with
  | .error e => .error e
  | .ok ref =>
    match SystemState.lookupSlotCap st ref with
    | some cap => .ok cap
    | none => .error (.invalidCapability 0)

/-- The record with its CSpace root slot holding a capability to CNode `c`
with guard 0 of `guardSize` bits, seL4's root-task convention: a CNode of
radix `r` takes a `64 - r`-bit guard, so a capability address is the slot
number and resolves in one level. -/
def TCB.withGuardedCSpaceRoot (t : TCB) (c : SeLe4n.ObjId) (guardSize : UInt8) : TCB :=
  let cell := (TCB.spaceCellOf c TCB.cspaceRootRights).map
    (fun cap => { cap with cnodeGuardSize := guardSize })
  let cells := t.spaceCells.set 0 cell
  { t with spaceCells := cells }

/-- **A page's leaf entry as a map and its epoch tag leave it**: the
descriptor and epoch words of `vaddr`'s leaf entry in the address space at
`rootId`, written through the kernel's own entry write
(`Architecture.writeSlotEntry`), for a fixture that states a live translation
and its capability's record without driving the map.  A record is live while
this entry holds its epoch (`Architecture.leafEntryLive`). -/
def withLeafEntry (st : SystemState) (rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (desc epoch : UInt64) : SystemState :=
  match SeLe4n.Kernel.Architecture.writeSlotEntry rootId 4
      (SeLe4n.Kernel.Architecture.leafEntryIndex vaddr) desc epoch st with
  | .ok ((), st') => st'
  | .error _ => st

end SeLe4n.Testing

/-- Test fixtures: a slot an edge names holds a capability (`cdtCompleteness`),
so an empty one is given a read capability to its own CNode first. -/
def SeLe4n.Model.SystemState.withSlotPopulated (st : SeLe4n.Model.SystemState)
    (r : SeLe4n.Model.SlotRef) : SeLe4n.Model.SystemState :=
  match SeLe4n.Model.SystemState.lookupSlotCap st r with
  | some _ => st
  | none =>
    st.storeCNodeWith r.cnode (·.insert r.slot
      { target := .object r.cnode, rights := SeLe4n.Model.AccessRightSet.ofList [.read] })

/-- Test fixtures: record each `(parent, child, op)` derivation edge through the
kernel's paired tree-and-link ops, so the fixture's slot links agree with its
tree; each slot an edge names holds a capability (`withSlotPopulated`).  The
tree names every source, as it names every capability-holding slot: a source no
earlier edge named goes to the end of the root chain first (`cdtAppendRoot`).
The fixture's tree starts empty, and an edge's child is a slot no earlier edge
named. -/
def SeLe4n.Model.SystemState.withDerivationEdges (st : SeLe4n.Model.SystemState)
    (es : List (SeLe4n.Model.SlotRef × SeLe4n.Model.SlotRef × SeLe4n.Model.DerivationOp)) :
    SeLe4n.Model.SystemState :=
  (es.foldl (fun (acc : SeLe4n.Model.SystemState × Option SeLe4n.Model.SlotRef ×
      List SeLe4n.Model.SlotRef) e =>
    let (s, last, named) := acc
    let (s, last, named) :=
      if named.contains e.1 then (s, last, named)
      else ((s.withSlotPopulated e.1).cdtAppendRoot last e.1, some e.1, e.1 :: named)
    ((s.withSlotPopulated e.2.1).cdtAddChild e.1 e.2.1 e.2.2, last, e.2.1 :: named))
    (st, none, [])).1
