-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.IPC.Operations
import SeLe4n.Model.TableReferences
import SeLe4n.Kernel.IPC.DualQueue.RemoveInPlace
-- `v0.35.164`: the per-core donation-cancellation arms live here now (they were
-- in `IPC/CrossCore/Cancellation.lean`, which the destroy path cannot import),
-- and the `.donated` arm's replenishment migration is the scheduler's
-- (`migrateSchedContextReplenishment`, `determineTargetCore`).
import SeLe4n.Kernel.SchedContext.ReplenishAffinity
-- `v0.35.165`: the destroy path ends the reservation a retyped SchedContext
-- still holds, and it does so with the unbind's own primitives
-- (`purgeReplenishment`) rather than
-- a second spelling of the queue write.  Cycle-free: nothing in this module's
-- closure is reachable from `SchedContext.Operations`.
import SeLe4n.Kernel.SchedContext.Operations

/-!
AN4-G.5 (LIF-M05) child module extracted from
`SeLe4n.Kernel.Lifecycle.Operations`. Contains the cleanup-primitive
defs (`lifecycleRetypeAuthority`, `removeThreadFromQueue`,
`spliceOutMidQueueNode`, `removeFromEndpointWaitQueue`,
`removeFromNotificationWaitQueue`,
`cleanupTcbReferences`, and since `v0.35.164` the per-core
donation-cancellation arms `cancelBoundDonationOnCore` /
`cancelDonatedDonationOnCore` with their `Except`-shaped dispatcher
`cancelDonationArmOnCore`) that form the building blocks of the retype
cleanup pipeline. All declarations retain their original names, order,
and proofs. Private helpers are promoted to file-boundary scope so the
sibling `CleanupPreservation` module can reference them without
re-proving.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- Lifecycle authority required to carve from an untyped: the capability must
target the untyped directly.

**WS-SX SX44**: no right is asked of it.  seL4's `decodeUntypedInvocation`
(`src/object/untyped.c`) checks no right of the untyped capability (seL4's
untyped capability carries none), so holding a capability to the untyped is the
authority to carve from it, and `syscallRequiredRight .untypedRetype` is
`none`.  Until v0.37.74 both this check and the dispatch
gate asked `.retype`. -/
noncomputable def lifecycleRetypeAuthority (cap : Capability) (target : SeLe4n.ObjId) : Bool :=
  decide (cap.target = .object target)

/-- WS-ZA ZA5.4: `lifecycleRetypeAuthority` as compiled: the target is matched
and its id compared as a word, so no `.object target` is built for the
comparison. -/
@[inline] def lifecycleRetypeAuthorityImpl (cap : Capability) (target : SeLe4n.ObjId) : Bool :=
  match cap.target with
  | .object o => o.word == target.word
  | _ => false

@[csimp] theorem lifecycleRetypeAuthority_eq_impl :
    @lifecycleRetypeAuthority = @lifecycleRetypeAuthorityImpl := by
  funext cap target
  unfold lifecycleRetypeAuthority lifecycleRetypeAuthorityImpl
  cases cap.target with
  | object o =>
    cases o with
    | mk a => cases target with
      | mk b => by_cases h : a = b <;> simp [h]
  | _ => simp

/-- A capability is authority to retype the untyped it names: the check asks
nothing more, as seL4's `decodeUntypedInvocation` asks no right of the
capability (WS-SX SX44). -/
theorem lifecycleRetypeAuthority_of_target {cap : Capability} {target : SeLe4n.ObjId}
    (h : cap.target = .object target) : lifecycleRetypeAuthority cap target = true := by
  unfold lifecycleRetypeAuthority; simp [h]

/-- **WS-SM SM8.B (PR #861 review round 39): is this thread the current thread
of some core?**

The destroy path's precondition.  `cleanupTcbReferences` sweeps every core and
its step clears `currentOnCore c` wherever it finds the thread — including the
**executing** core, which is where the caller itself runs.  A thread holding a
`.retype`-capable capability to its own TCB could therefore destroy itself: the
core's `current` slot is cleared, and before WS-BP BP7.6 no successor was
scheduled and execution returned through a frame whose TCB the retype had
scrubbed and re-purposed.  Subsequent
syscalls from that core resolved the executing core (then re-derived from the
state, with a `bootCoreId` fallback since deleted) to the boot core, so
their scheduling effects landed on the wrong core — a denial of service against
every thread on that core, not only the caller.

Partly pre-existing rather than introduced by the per-core sweep: the pre-SMP
`removeRunnable` clears `currentOnCore bootCoreId` in exactly the same way, so
the boot-core instance predates this cut and the all-cores sweep widened it.

Scans **every** core rather than the executing one alone, matching
`setThreadCpuAffinityWithMigration`'s guard against rebinding a running thread:
dequeue-on-dispatch means a running thread is in no run queue, so the sweep
cannot repair it wherever it runs.  Held as a `Bool` here because the predicate
sits below `runningCoreOf?` in the import DAG; the two agree
(`runningCoreOf?_isSome_iff_threadCurrentOnSomeCore`). -/
noncomputable def threadCurrentOnSomeCore (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  SeLe4n.Kernel.Concurrency.allCores.any (fun c =>
    st.scheduler.currentOnCore c == some tid)

/-- Whether one of the cores `cs` runs `tid`, by structural recursion over the
current-thread codes: the compiled current test, which builds no closure over
the state and no `some tid`. -/
def threadCurrentOnCores (st : SystemState) (tid : SeLe4n.ThreadId) :
    List SeLe4n.Kernel.Concurrency.CoreId → Bool
  | [] => false
  | c :: cs => SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get c) tid || threadCurrentOnCores st tid cs

theorem threadCurrentOnCores_eq_any (st : SystemState) (tid : SeLe4n.ThreadId)
    (cs : List SeLe4n.Kernel.Concurrency.CoreId) :
    threadCurrentOnCores st tid cs = cs.any fun c => st.scheduler.currentOnCore c == some tid := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [threadCurrentOnCores, List.any_cons, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, SchedulerState.currentOnCore_eq_some_iff]

/-- The compiled current test (`threadCurrentOnCores`). -/
@[inline] def threadCurrentOnSomeCoreImpl (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  threadCurrentOnCores st tid SeLe4n.Kernel.Concurrency.allCores

@[csimp] theorem threadCurrentOnSomeCore_eq_impl :
    @threadCurrentOnSomeCore = @threadCurrentOnSomeCoreImpl := by
  funext st tid
  exact (threadCurrentOnCores_eq_any st tid _).symm

/-- **WS-BP BP7.9: a thread some core still holds** — current there, or the
owner of that core's FP/SIMD registers (`MachineState.fpOwnedOnSomeCore`).

The destroy path refuses both, for one reason: the core has state that belongs
to the thread and will be written back under its id.  A current thread's is its
scheduler slot; an FP owner's is its live FP/SIMD values, which the core's next
entry saves into the thread's TCB (`Architecture.fpReleaseOnCore`).  An owner is
current wherever it owns, except in the window between a remote core taking it
off that core's `current` slot and that core taking the SGI the change sent it —
and a retype in that window would let the release write a destroyed thread's FP
state into whatever TCB is created under its id, which the new thread would then
load: one thread reading another's registers.  Refusing it
(`.revocationRequired`, "switch away first") closes the window without a second
writer of the owner table.

**PR #904 review (`v0.36.41`)**: and a thread some core's registers still hold
as its resident EL0 context (`MachineState.residentOnSomeCore`).  The window is
the same one — a remote deschedule clears the slot while the thread still runs
there — and the write-back is the vacated core's saving of its trap frame into
the resident's TCB at its next entry, so a retype there would hand one thread's
general-purpose registers to the thread created under the id.

A final delete does not refuse: it finalises the thread as seL4's `finaliseCap`
does, taking it off whichever core runs or queues it and releasing every core's
FP/SIMD and resident hold on it (`finaliseThreadReleaseCores`), so the window is
closed by there being no record left to write back under the id; the retire after
it still asks this question, before it writes. -/
def threadHeldOnSomeCore (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  threadCurrentOnSomeCore st tid || st.machine.fpOwnedOnSomeCore tid ||
    st.machine.residentOnSomeCore tid

/-- **WS-SM SM8.B (PR #861 review round 39): the retype's running-target
rejection**, as a named predicate on the object being destroyed.

The **named form** of the guard, for statements *about* the pipeline: the
security tests assert it (a non-running victim is admitted, a running one is
not) and the documentation cites it.  `lifecyclePreRetypeCleanup` itself tests
`threadCurrentOnSomeCore` directly inside its `.tcb` arm — the arm has already
matched on the object, so routing the Bool through this per-object match there
would only make the existing proofs' reductions longer.  Only a TCB can be
running, so every other object kind is admitted outright
(`retypeRunningTargetRejected_tcb` is the one reduction consumers need; the
non-TCB arms reduce by `rfl`). -/
noncomputable def retypeRunningTargetRejected (st : SystemState) (currentObj : KernelObject) : Bool :=
  match currentObj with
  | .tcb tcb => threadHeldOnSomeCore st tcb.tid
  | _ => false

@[simp] theorem retypeRunningTargetRejected_tcb (st : SystemState) (tcb : TCB) :
    retypeRunningTargetRejected st (.tcb tcb) = threadHeldOnSomeCore st tcb.tid := rfl

/-- WS-SM SM8.B: the guard is exactly "some core has this thread current". -/
theorem threadCurrentOnSomeCore_iff (st : SystemState) (tid : SeLe4n.ThreadId) :
    threadCurrentOnSomeCore st tid = true
      ↔ ∃ c, st.scheduler.currentOnCore c = some tid := by
  unfold threadCurrentOnSomeCore
  constructor
  · intro h
    obtain ⟨c, -, hc⟩ := List.any_eq_true.mp h
    exact ⟨c, by simpa using hc⟩
  · intro ⟨c, hc⟩
    exact List.any_eq_true.mpr
      ⟨c, SeLe4n.Kernel.Concurrency.mem_allCores c, by simp [hc]⟩

-- ============================================================================
-- WS-H2: Lifecycle Safety Guards
-- ============================================================================

/-- WS-WQ: the ring writes rewrite TCB links alone, so every endpoint is where
it was. -/
theorem removeLinks_keeps_endpoint {st : SystemState} {oid : SeLe4n.ObjId}
    {e : Endpoint} {h t : UInt64} (hE : st.getEndpoint? oid = some e) :
    ({ st with objects := WaitRing.removeLinks st.objects h t } : SystemState).getEndpoint? oid =
      some e := by
  rw [SystemState.getEndpoint?_eq_some_iff] at hE ⊢
  rw [(WaitRing.LinkRewrite.removeLinks st.objects h t).non_tcb fun x e' => by rw [hE] at e'; cases e']
  exact hE

/-- **Dequeue a thread from the endpoint it waits on** (seL4's `tcbEPDequeue`,
which `cancelIPC` runs on the endpoint the thread state names), in constant
time:

* the ring and the ring of run leaders close over the thread
  (`WaitRing.removeLinks`), and the thread's own four links go to `0`;
* the endpoint's word names the ring's first waiter once the thread has left
  (`WaitRing.removeHead`): its successor when it was first, nothing when it
  waited alone, the same first waiter otherwise.  The direction bit is kept: an
  empty ring has no direction to read.

It writes the thread, its ring neighbours and the endpoint, nothing else. -/
noncomputable def removeFromBlockingEndpoint (st : SystemState) (tid : SeLe4n.ThreadId)
    (endpointId : SeLe4n.ObjId) : SystemState :=
  match st.getEndpointWitnessed? endpointId with
  | some ⟨ep, hEp⟩ =>
    let ep' : Endpoint :=
      { ep with waitHeadCode := WaitRing.removeHead st.objects ep.waitHeadCode tid.word }
    let st1 : SystemState :=
      { st with objects := WaitRing.removeLinks st.objects ep.waitHeadCode tid.word }
    st1.rewriteObject endpointId (.endpoint ep')
      (SystemState.rewriteAdmissible_endpoint (removeLinks_keeps_endpoint hEp) ep')
  | none => st

/-- The writes of `removeFromBlockingEndpoint`, each in its slot, with the
ring's new first waiter `headCode` already read: the rings closed over `tid`,
then the endpoint's cell rewritten where it stands (`popEndpoint`).  Out of
line, so the read is an argument: it is made before the store is written, and
the store reaches the writes unshared. -/
@[noinline] def removeEpWaiterWrites (st : SystemState) (oid : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (h headCode : UInt64) : SystemState :=
  let st1 : SystemState := { st with objects := WaitRing.removeLinks st.objects h tid.word }
  st1.modifyObject oid (popEndpoint headCode)

/-- The compiled dequeue: the new first waiter read off the store before any
write. -/
def removeFromBlockingEndpointCode (st : SystemState) (tid : SeLe4n.ThreadId)
    (endpointId : SeLe4n.ObjId) : SystemState :=
  match st.getEndpointWitnessed? endpointId with
  | some ⟨ep, _⟩ =>
    removeEpWaiterWrites st endpointId tid ep.waitHeadCode
      (WaitRing.removeHead st.objects ep.waitHeadCode tid.word)
  | none => st

/-- The compiled dequeue is the dequeue: the endpoint's rewrite is the table's
`insert` on a key that is present, which is `modify`. -/
@[csimp] theorem removeFromBlockingEndpoint_eq_code :
    @removeFromBlockingEndpoint = @removeFromBlockingEndpointCode := by
  funext st tid endpointId
  unfold removeFromBlockingEndpoint removeFromBlockingEndpointCode
  cases hW : st.getEndpointWitnessed? endpointId with
  | none => rfl
  | some p =>
    obtain ⟨ep, hE⟩ := p
    dsimp only
    unfold removeEpWaiterWrites SystemState.rewriteObject SystemState.modifyObject
    have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
    have hEo' : (WaitRing.removeLinks st.objects ep.waitHeadCode tid.word)[endpointId]? =
        some (.endpoint ep) := by
      rw [(WaitRing.LinkRewrite.removeLinks _ _ _).non_tcb fun x e => by
        rw [hEo] at e; cases e]
      exact hEo
    dsimp only
    rw [ObjectStore.modify_of_getElem? hEo']
    rfl

/-- **Take a thread off the endpoint ring it waits on**, whichever endpoint its
IPC state names (sending, calling or receiving there); a thread waiting on no
endpoint is on no endpoint ring, and nothing is written.  The destroy path's
dequeue: the thread's own state names the one ring to edit, so nothing sweeps
the store. -/
noncomputable def removeFromEndpointWaitQueue (st : SystemState) (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some tcb =>
    match tcb.ipcState with
    | .blockedOnSend e | .blockedOnReceive e | .blockedOnCall e =>
      removeFromBlockingEndpoint st tid e
    | _ => st
  | none => st

/-- WS-WQ: the ring writes rewrite TCB links alone, so every notification is
where it was. -/
theorem removeLinks_keeps_notification {st : SystemState} {oid : SeLe4n.ObjId}
    {n : Notification} {h t : UInt64} (hN : st.getNotification? oid = some n) :
    ({ st with objects := WaitRing.removeLinks st.objects h t } : SystemState).getNotification? oid =
      some n := by
  rw [SystemState.getNotification?_eq_some_iff] at hN ⊢
  rw [(WaitRing.LinkRewrite.removeLinks st.objects h t).non_tcb fun x e => by rw [hN] at e; cases e]
  exact hN

/-- R4-A.2 (M-12), WS-ZA ZA4.4: Remove a thread from the notification wait queue
it is linked into.

A thread blocked on a notification is in that notification's ring, so the
thread's own `ipcState` names the one queue to edit and its links name the
neighbours to splice together (seL4's `tcbEPDequeue`).  This is constant time;
the list form swept every notification in the store.

* The ring and the ring of run leaders close over the thread
  (`WaitRing.removeLinks`); a thread that leads its priority run hands the lead
  to the waiter behind it, or the run ends.
* The notification's word names the queue's first waiter once the thread has
  left (`WaitRing.removeHead`): its successor when it was first, nothing when
  it waited alone, the same first waiter otherwise.

A thread not blocked on a notification is in no queue, and nothing is written.
The thread's own four links go to `0` (`WaitRing.removeLinks`): a thread on no
ring names no neighbour, as seL4's `tcbQueueRemove` leaves it.

**WS-SM SM6.E (invariant fix)**: removing the **last** waiter of a `.waiting`
notification transitions it to `.idle` — `notificationQueueWellFormed` requires
a `.waiting` notification to have a nonempty queue.  A `.waiting` notification
has `pendingBadge = none`, so the `.idle` transition is well-formed by
construction. -/
noncomputable def removeFromNotificationWaitQueue (st : SystemState) (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some tcb =>
      match tcb.ipcState with
      | .blockedOnNotification oid =>
          match st.getNotificationWitnessed? oid with
          | some ⟨notif, hN⟩ =>
              let hc := WaitRing.removeHead st.objects notif.waitHeadCode tid.word
              let notif' : Notification := { notif with
                waitHeadCode := hc
                state := if notif.state = .waiting ∧ hc = 0 then .idle else notif.state }
              let st1 : SystemState :=
                { st with objects := WaitRing.removeLinks st.objects notif.waitHeadCode tid.word }
              st1.rewriteObject oid (.notification notif')
                (SystemState.rewriteAdmissible_notification
                  (removeLinks_keeps_notification hN) notif')
          | none => st
      | _ => st
  | none => st

/-- **A notification waiter's leaving, as an update of the notification's cell**
(`headCode` the queue's first waiter once the waiter has left,
`WaitRing.removeHead`): the notification names that first waiter, and a
`.waiting` notification whose queue empties goes `.idle`, as
`removeFromNotificationWaitQueue` rewrites it.  `ObjectStore.modify` hands the
update the cell exclusively, so it is rewritten where it stands. -/
@[inline] def cancelledNotificationObject (headCode : UInt64) : KernelObject → KernelObject
  | .notification n =>
    .notification { n with
      waitHeadCode := headCode
      state := if n.state = .waiting ∧ headCode = 0 then .idle else n.state }
  | o => o

/-- The writes of `removeFromNotificationWaitQueue`, each in its slot, with the
queue's new first waiter `headCode` already read: the rings closed over `tid`,
then the notification's cell rewritten where it stands
(`cancelledNotificationObject`).  Out of line, so the read is an argument: it is
made before the store is written, and the store reaches the writes unshared. -/
@[noinline] def removeNtfnWaiterWrites (st : SystemState) (oid : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (h headCode : UInt64) : SystemState :=
  let st1 : SystemState := { st with objects := WaitRing.removeLinks st.objects h tid.word }
  st1.modifyObject oid (cancelledNotificationObject headCode)

/-- The compiled unlink: the new first waiter read off the store before any
write.  Read where the specification binds it, the compiler placed the read
after the link writes and held the store across them, so the first write copied
the whole object table. -/
def removeFromNotificationWaitQueueCode (st : SystemState) (tid : SeLe4n.ThreadId) :
    SystemState :=
  match st.getTcb? tid with
  | some tcb =>
      match tcb.ipcState with
      | .blockedOnNotification oid =>
          match st.getNotificationWitnessed? oid with
          | some ⟨notif, _⟩ =>
              removeNtfnWaiterWrites st oid tid notif.waitHeadCode
                (WaitRing.removeHead st.objects notif.waitHeadCode tid.word)
          | none => st
      | _ => st
  | none => st

/-- The compiled unlink is the unlink: the notification's rewrite is the
table's `insert` on a key that is present, which is `modify`. -/
@[csimp] theorem removeFromNotificationWaitQueue_eq_code :
    @removeFromNotificationWaitQueue = @removeFromNotificationWaitQueueCode := by
  funext st tid
  unfold removeFromNotificationWaitQueue removeFromNotificationWaitQueueCode
  cases st.getTcb? tid with
  | none => rfl
  | some tcb =>
    dsimp only
    cases tcb.ipcState with
    | blockedOnNotification oid =>
      dsimp only
      cases hW : st.getNotificationWitnessed? oid with
      | none => rfl
      | some p =>
        obtain ⟨notif, hN⟩ := p
        dsimp only
        unfold removeNtfnWaiterWrites SystemState.rewriteObject SystemState.modifyObject
        have hNo := (SystemState.getNotification?_eq_some_iff _ _ _).mp hN
        have hNo' : (WaitRing.removeLinks st.objects notif.waitHeadCode tid.word)[oid]? =
            some (.notification notif) := by
          rw [(WaitRing.LinkRewrite.removeLinks _ _ _).non_tcb fun x e => by
            rw [hNo] at e; cases e]
          exact hNo
        dsimp only
        rw [ObjectStore.modify_of_getElem? hNo']
        rfl
    | _ => rfl

/-- WS-UC UC3: the unlink never shrinks the object store. -/
@[simp] theorem le_removeFromNotificationWaitQueue_objects_capacity {n : Nat} (st : SystemState)
    (tid : SeLe4n.ThreadId) (h : n ≤ st.objects.capacity) :
    n ≤ (removeFromNotificationWaitQueue st tid).objects.capacity := by
  unfold removeFromNotificationWaitQueue
  repeat' split
  all_goals first
    | exact h
    | (dsimp only
       refine SystemState.le_rewriteObject_objects_capacity _ _ _ _ ?_
       show n ≤ (WaitRing.removeLinks _ _ _).capacity
       rw [(WaitRing.LinkRewrite.removeLinks _ _ _).2.1]; exact h)

/-- WS-H2/H-05, R4-A.3 (M-12): Clean up external references to a TCB being retyped away.
    Removes the ThreadId from:
    1. The scheduler run queue (`removeRunnable`)
    2. All endpoint send/receive queues (`removeFromEndpointWaitQueue`)
    3. All notification waiting lists (`removeFromNotificationWaitQueue`)
    Note: the thread's reservation is ended separately in
    `lifecyclePreRetypeCleanup` BEFORE this function is called
    (`cancelDonationArmOnCore`), because `storeObject` modifies
    lifecycle metadata and `cleanupTcbReferences` must preserve lifecycle for
    its proofs.
    This prevents dangling-reference scenarios after a TCB is retyped. -/
noncomputable def cleanupTcbReferences (st : SystemState) (tid : SeLe4n.ThreadId) : SystemState :=
  -- WS-SM SM8.B (PR #861 review round 15): sweep **every** core, not the boot
  -- core alone.  This runs on the destroy path (`lifecyclePreRetypeCleanup`),
  -- and a retype of a TCB queued on a secondary core used to leave that queue
  -- holding an ObjId that no longer resolves to a `.tcb`, which failed that
  -- core's selection forever.
  let st := removeRunnableFromAllCores st tid
  let st := removeFromEndpointWaitQueue st tid
  removeFromNotificationWaitQueue st tid

-- ============================================================================
-- `v0.35.164`: the per-core donation-cancellation arms, and the destroy path's
-- dispatcher over them
-- ============================================================================
--
-- The two arms lived in `IPC/CrossCore/Cancellation.lean` §2/§2b (WS-SM
-- SM6.E.3) and moved here, definitions only, keeping the `SeLe4n.Kernel`
-- namespace so nothing is renamed: `lifecyclePreRetypeCleanup`
-- (`CleanupPreservation.lean`) is the destroy path's asker, and that module
-- cannot import the cancellation layer — *when a question has one owner and an
-- asker that cannot see it, the owner is in the wrong layer* (`v0.35.59`).
-- What the destroy path did instead is the finding this version records: a
-- context cleanup on a `.donated` holder, a return that
-- migrates no replenishment (register row 57's class on the destroy path), and
-- an index-only removal on a `.bound` thread, which left the SchedContext bound
-- to a destroyed thread with its replenishment stranded on that thread's home
-- core — `schedContextBindingConsistent` and
-- `replenishQueueAffinityConsistent_smp` both false after a successful retype.
-- seL4's `finaliseCap` runs `unbindFromSc` on a TCB; this is that, per core.
--
-- The theorems that read `ipcInvariant` of these arms and the suspend footprint
-- stay in `Cancellation.lean`; the frames the destroy path's proofs read
-- (`_runQueue_current_eq`, `_replenishQueue_{purged,ne}`,
-- `_preserves_objects_invExt`, `_machine_eq`, `_tlbShootdown_eq`) are in
-- `CleanupPreservation.lean` beside `lifecyclePreRetypeCleanup`.

/-- WS-SM SM6.E.3 (plan §3.1): the R5.A in-place SchedContext unbind arm,
across cores.

seL4's `schedContext_unbindTCB` on a bound thread.  The replenish-queue purge is exact
(`SchedContextOps.purgeReplenishment`): it takes the context off the release
queue its own link names, so the arm is handed no core — WS-ZA ZA6.3 removed the
purge-core parameter the dispatchers used to resolve with `determineTargetCore`,
which the exact removal never read.  It is the only form: no single-core twin
remains.

Relocated from `Cancellation.lean` at `v0.35.164` so the destroy path can run
it — see the section note above. -/
noncomputable def cancelBoundDonationOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) :
    Except KernelError SystemState :=
  match tcb.schedContextBinding with
  | .bound scId =>
    let st1 : SystemState := st.updateSchedContext scId fun sc =>
      { sc with boundThreadCode := 0, isActive := false }
    let st2 := SchedContextOps.purgeReplenishment st1 scId
    -- The binding write moves `tid`'s budget eligibility, so it ends in the key hook (KSC-1), as the donation writers do.
    .ok (markKeyChangeFrom st
      (st2.updateTcb tid fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 }) tid)
  | _ => .error .illegalState

/-- **The `.bound` unbind's state, compiled in place.**  The thread's old key is
read off its TCB as two parts before the first write, so neither the
pre-state nor the TCB is held across the context, queue and TCB writes, and each
is written in its slot; the key hook then takes the parts
(`markKeyChangeParts`).  A thread with no TCB keeps the specification's
spelling (`cancelBoundDonationOnCore_of_bound`). -/
@[inline] def cancelBoundDonationPerform (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : SystemState :=
  match st.getTcb? tid with
  | some t0 =>
    let p0 := t0.priority
    let dom0 := t0.domain
    let e0 := hasSufficientBudget st t0
    let st1 := st.updateSchedContext scId fun sc =>
      { sc with boundThreadCode := 0, isActive := false }
    let st2 := SchedContextOps.purgeReplenishment st1 scId
    markKeyChangeParts
      (markCandidacyGainFor
        (st2.updateTcb tid fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 })
        tid e0)
      tid p0 dom0
  | none =>
    let st1 : SystemState := st.updateSchedContext scId fun sc =>
      { sc with boundThreadCode := 0, isActive := false }
    let st2 := SchedContextOps.purgeReplenishment st1 scId
    markKeyChangeFrom st
      (st2.updateTcb tid fun tcb' => { tcb' with scBindingScCode := 0, scBindingOwnerCode := 0 }) tid

/-- **A `.bound` thread's unbind succeeds with the in-place state.** -/
theorem cancelBoundDonationOnCore_of_bound (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (scId : SeLe4n.SchedContextId)
    (h : tcb.schedContextBinding = .bound scId) :
    cancelBoundDonationOnCore st tid tcb = .ok (cancelBoundDonationPerform st tid scId) := by
  unfold cancelBoundDonationOnCore cancelBoundDonationPerform
  rw [h]
  cases hT : st.getTcb? tid with
  | none => rfl
  | some t0 =>
    simp only [markKeyChangeFrom, hT, markKeyChangeFor_eq_parts]
    rfl

/-- **`v0.35.183` (register row 63): the unbind's object store, in two writes.**

The arm writes a SchedContext, a release queue, an index entry and a TCB; off the
release queue's links (WS-ZA ZA6.3: the purge unlinks the context through its
neighbours' links) only the first and the last are object-store writes, and the
scheduler-side ones sit between them.  So the whole of its object picture off
those links is `updateSchedContext` then `updateTcb`, which is what lets the two
projection readings below be one application each of the update accessors' own
lemmas instead of a case analysis over the operation. -/
theorem cancelBoundDonationOnCore_objects (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (hBinding : tcb.schedContextBinding = .bound scId)
    (hInv : st.objects.invExt)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    st'.objectsAgreeOffReleaseLinks ((st.updateSchedContext scId (fun sc => { sc with boundThreadCode := 0, isActive := false })).updateTcb tid
      (fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 })) := by
  simp only [cancelBoundDonationOnCore, hBinding] at h
  injection h with h
  subst h
  have hMid := SystemState.updateSchedContext_preserves_objects_invExt st scId
    (fun sc => { sc with boundThreadCode := 0, isActive := false }) hInv
  -- The key hook writes flags alone; the purge agrees off the release links.
  exact SystemState.objectsAgreeOffReleaseLinks.congr (markKeyChangeFrom_objects _ _ _)
    ((SchedContextOps.purgeReplenishment_agree _ scId).updateTcb
      (SchedContextOps.purgeReplenishment_objects_invExt _ _ hMid) hMid _ _)

/-- **`v0.35.183` (register row 63): what the unbind leaves at every thread key.**

The arm's own reading of the projection `schedContextBindingConsistent` reads:
the target's binding is cleared and every other thread's is where it was. -/
theorem cancelBoundDonationOnCore_getTcb? (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (hBinding : tcb.schedContextBinding = .bound scId)
    (hInv : st.objects.invExt)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    st'.getTcb? tid
        = (st.getTcb? tid).map (fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 })
      ∧ ∀ x : SeLe4n.ThreadId, x.toObjId ≠ tid.toObjId → st'.getTcb? x = st.getTcb? x := by
  have hObjs := cancelBoundDonationOnCore_objects st st' tid tcb scId hBinding hInv h
  have hMid : (st.updateSchedContext scId (fun sc => { sc with boundThreadCode := 0, isActive := false })).objects.invExt :=
    SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv
  have hRead : ∀ x : SeLe4n.ThreadId, st'.getTcb? x
      = ((st.updateSchedContext scId (fun sc => { sc with boundThreadCode := 0, isActive := false })).updateTcb tid
          (fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 })).getTcb? x :=
    fun x => hObjs.getTcb? x
  refine ⟨?_, fun x hNe => ?_⟩
  · rw [hRead tid, SystemState.updateTcb_getTcb?_self _ _ _ hMid,
      SystemState.updateSchedContext_getTcb? st scId _ hInv tid]
  · rw [hRead x, SystemState.updateTcb_getTcb?_ne _ _ _ hMid x (Ne.symm hNe),
      SystemState.updateSchedContext_getTcb? st scId _ hInv x]

/-- **`v0.35.183` (register row 63): what the unbind leaves at every scheduling
context.**

The other projection: the target's context loses its bound thread, and every
other context is untouched. -/
theorem cancelBoundDonationOnCore_getSchedContext? (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (hBinding : tcb.schedContextBinding = .bound scId)
    (hInv : st.objects.invExt)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    (st'.getSchedContext? scId).map (·.boundThread)
        = (st.getSchedContext? scId).map (fun _ => none)
      ∧ ∀ s : SeLe4n.SchedContextId, s.toObjId ≠ scId.toObjId →
          (st'.getSchedContext? s).map SchedContext.withoutRelease =
            (st.getSchedContext? s).map SchedContext.withoutRelease := by
  have hObjs := cancelBoundDonationOnCore_objects st st' tid tcb scId hBinding hInv h
  have hMid : (st.updateSchedContext scId (fun sc => { sc with boundThreadCode := 0, isActive := false })).objects.invExt :=
    SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv
  refine ⟨?_, fun s hNe => ?_⟩
  · rw [hObjs.getSchedContext?_map (·.boundThread) (fun _ => rfl) scId,
      SystemState.updateTcb_getSchedContext? _ _ _ hMid,
      SystemState.updateSchedContext_getSchedContext?_self st scId _ hInv]
    cases st.getSchedContext? scId <;> rfl
  · rw [hObjs.getSchedContext? s, SystemState.updateTcb_getSchedContext? _ _ _ hMid,
      SystemState.updateSchedContext_getSchedContext?_ne st scId _ hInv s (Ne.symm hNe)]

/-- **`v0.35.185` (register row 63): the unbind leaves the target `.unbound`.**

Read straight off the arm's own per-key characterisation: the pointwise reading
at `tid` is the pre-state record with its binding cleared, which is what the
`.bound` arm exists to do. -/
theorem cancelBoundDonationOnCore_target_unbound (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (hBinding : tcb.schedContextBinding = .bound scId)
    (hTcb : st.getTcb? tid = some tcb)
    (hInv : st.objects.invExt)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st')
    (t : TCB) (hT : st'.getTcb? tid = some t) :
    t.schedContextBinding = SchedContextBinding.unbound := by
  have hSelf := (cancelBoundDonationOnCore_getTcb? st st' tid tcb scId hBinding hInv h).1
  rw [hT, hTcb] at hSelf
  have hEq : t = { tcb with scBindingScCode := 0, scBindingOwnerCode := 0 } :=
    Option.some.inj hSelf
  rw [hEq]; rfl

/-- **`v0.35.183` (register row 63): the unbind preserves Z4-O.**

It clears **both** sides of one reciprocal pair — the thread's binding and the
context's `boundThread` — which is exactly why the invariant survives: removing a
pair cannot break the reciprocity of any other.  What has to be *derived* is that
no other pair is touched, and both halves of that come from Z4-O itself.

* No other thread is `.bound scId`: the forward clause at `tid` puts `tid` in that
  context's `boundThread`, and a `boundThread` is one `Option`, so a second such
  thread would have to *be* `tid`.
* The target's own context is not some *other* thread's: the backward clause at a
  context bound to `tid` makes `tid`'s binding name **that** context, and `tid`'s
  binding is `.bound scId`.

`hTcb` is the arm's own soundness condition — the record it is handed is the one
the store holds — stated where it binds, exactly as `cancelDonationArmOnCore`'s
callers already supply it. -/
theorem cancelBoundDonationOnCore_preserves_schedContextBindingConsistent_of_reciprocal
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
 (scId : SeLe4n.SchedContextId)
    (hBinding : tcb.schedContextBinding = .bound scId)
    (t0 : TCB) (hTcb : st.getTcb? tid = some t0)
    (hNames : t0.schedContextBinding = .bound scId ∨
      ∃ o, t0.schedContextBinding = .donated scId o)
    (hRecip : ∃ sc, st.getSchedContext? scId = some sc ∧ sc.boundThread = some tid)
    (hInv : st.objects.invExt)
    (hCons : schedContextBindingConsistent st)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    schedContextBindingConsistent st' := by
  obtain ⟨hTSelf, hTNe⟩ :=
    cancelBoundDonationOnCore_getTcb? st st' tid tcb scId hBinding hInv h
  obtain ⟨hSSelf, hSNe⟩ :=
    cancelBoundDonationOnCore_getSchedContext? st st' tid tcb scId hBinding hInv h
  -- The pair the arm clears.
  obtain ⟨sc, hScPre, hScBound⟩ := hRecip
  constructor
  · intro x tcbX hObjX s hBoundX
    have hX : st'.getTcb? x = some tcbX := (SystemState.getTcb?_eq_some_iff st' x tcbX).mpr hObjX
    by_cases hXT : x.toObjId = tid.toObjId
    · -- The target itself: its binding is cleared, so it is not `.bound`.
      have hXEq : x = tid := SeLe4n.ThreadId.toObjId_injective x tid hXT
      subst hXEq
      rw [hTSelf, hTcb] at hX
      have hVal : ({ t0 with scBindingScCode := 0, scBindingOwnerCode := 0 } : TCB) = tcbX :=
        Option.some.inj hX
      rw [← hVal] at hBoundX
      exact absurd hBoundX (by intro h; cases h)
    · rw [hTNe x hXT] at hX
      obtain ⟨sc0, hSc0Raw, hBound0⟩ := hCons.1 x tcbX
        ((SystemState.getTcb?_eq_some_iff st x tcbX).mp hX) s hBoundX
      have hSc0 : st.getSchedContext? s = some sc0 :=
        (SystemState.getSchedContext?_eq_some_iff st s sc0).mpr hSc0Raw
      by_cases hSS : s.toObjId = scId.toObjId
      · -- `s` *is* the cleared context, so `x` would have to be the target.
        have hSEq : s = scId := SeLe4n.SchedContextId.toObjId_injective s scId hSS
        subst hSEq
        rw [hScPre] at hSc0
        rw [← Option.some.inj hSc0, hScBound] at hBound0
        exact absurd (congrArg SeLe4n.ThreadId.toObjId (Option.some.inj hBound0)).symm hXT
      · obtain ⟨sc0', hSc0', e⟩ := SchedContext.map_withoutRelease_some (hSNe s hSS) hSc0
        exact ⟨sc0', (SystemState.getSchedContext?_eq_some_iff st' s sc0').mp hSc0',
          by rw [SchedContext.proj_eq_of_withoutRelease_eq (·.boundThread) e]; exact hBound0⟩
  · intro s scX hObjS y hBoundY
    have hS : st'.getSchedContext? s = some scX :=
      (SystemState.getSchedContext?_eq_some_iff st' s scX).mpr hObjS
    by_cases hSS : s.toObjId = scId.toObjId
    · -- The cleared context binds nothing.
      have hSEq : s = scId := SeLe4n.SchedContextId.toObjId_injective s scId hSS
      subst hSEq
      rw [hS, hScPre] at hSSelf
      have hNone : scX.boundThread = none := Option.some.inj hSSelf
      rw [hBoundY] at hNone
      exact absurd hNone (by simp)
    · obtain ⟨scX0, hS0, e⟩ := SchedContext.map_withoutRelease_some (hSNe s hSS).symm hS
      obtain ⟨tcb0, hT0, hBind0⟩ := hCons.2 s scX0
        ((SystemState.getSchedContext?_eq_some_iff st s scX0).mp hS0) y
        (by rw [SchedContext.proj_eq_of_withoutRelease_eq (·.boundThread) e]; exact hBoundY)
      have hT0' : st.getTcb? y = some tcb0 :=
        (SystemState.getTcb?_eq_some_iff st y tcb0).mpr hT0
      by_cases hYT : y.toObjId = tid.toObjId
      · -- `y` is the target, whose binding names the cleared context, not `s`.
        have hYEq : y = tid := SeLe4n.ThreadId.toObjId_injective y tid hYT
        subst hYEq
        rw [hTcb] at hT0'
        rw [← Option.some.inj hT0'] at hBind0
        have hSEq : s = scId := by
          rcases hNames with hN | ⟨o, hN⟩ <;> rw [hN] at hBind0 <;>
            rcases hBind0 with hEq | ⟨_, hEq⟩ <;> first
              | (injection hEq with hEq; exact hEq.symm)
              | (injection hEq with hEq _; exact hEq.symm)
              | exact absurd hEq (by simp)
        exact absurd (congrArg SeLe4n.SchedContextId.toObjId hSEq) hSS
      · refine ⟨tcb0, (SystemState.getTcb?_eq_some_iff st' y tcb0).mp ?_, hBind0⟩
        rw [hTNe y hYT]; exact hT0'

/-- The `.bound` arm's own reading: the stored record is the one it is handed,
whose forward clause names the context back. -/
theorem cancelBoundDonationOnCore_preserves_schedContextBindingConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
 (scId : SeLe4n.SchedContextId)
    (hBinding : tcb.schedContextBinding = .bound scId)
    (hTcb : st.getTcb? tid = some tcb)
    (hInv : st.objects.invExt)
    (hCons : schedContextBindingConsistent st)
    (h : cancelBoundDonationOnCore st tid tcb = .ok st') :
    schedContextBindingConsistent st' :=
  let ⟨sc, hScRaw, hScBound⟩ := hCons.1 tid tcb
    ((SystemState.getTcb?_eq_some_iff st tid tcb).mp hTcb) scId hBinding
  cancelBoundDonationOnCore_preserves_schedContextBindingConsistent_of_reciprocal st st' tid tcb
    scId hBinding tcb hTcb (.inl hBinding)
    ⟨sc, (SystemState.getSchedContext?_eq_some_iff st scId sc).mpr hScRaw, hScBound⟩
    hInv hCons h

/-- The binding a `.donated` thread's codes stand for once its owner code is
cleared: the context it holds, as its own. -/
theorem schedContextBinding_ownerCleared_of_donated {t : TCB}
    {scId : SeLe4n.SchedContextId} {owner : SeLe4n.ThreadId}
    (h : t.schedContextBinding = .donated scId owner) :
    ({ t with scBindingOwnerCode := 0 } : TCB).schedContextBinding = .bound scId := by
  unfold TCB.schedContextBinding at h ⊢
  obtain ⟨hc, -⟩ := SchedContextBinding.ofCodes_eq_donated h
  show SchedContextBinding.ofCodes t.scBindingScCode 0 = _
  obtain ⟨e, h0⟩ := (SeLe4n.SchedContextId.linkIs_iff _ _).mp hc
  have h0' : scId.word ≠ 0 := e ▸ h0
  simp only [SchedContextBinding.ofCodes, ↓reduceIte, e, h0']

/-- **WS-SX SX8: the donated arm across cores is seL4's `schedContext_unbindTCB`.**

A thread that holds a context on loan is unbound from it exactly as a thread
holding its own is: the in-place unbind (`cancelBoundDonationOnCore`) on the
thread's binding read as the context's own (`{ tcb with scBindingOwnerCode :=
0 }`), the same step the finalisation's `finaliseThreadUnbindSchedContext`
runs.  The context goes back to no one: it keeps its reply stack (`scReply`)
and stays unheld at that stack's head, and the lender gets it back only through
`reply_pop`, when the reply it waits on is answered or deleted.  No settle: an
unheld context is on no release queue.

So the arm never refuses on a `.donated` binding
(`cancelDonatedDonationOnCore_ok_of_donated`); it returns `.error .illegalState`
on any other binding, exactly like the bound arm. -/
noncomputable def cancelDonatedDonationOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) : Except KernelError SystemState :=
  match tcb.schedContextBinding with
  | .donated _ _ => cancelBoundDonationOnCore st tid { tcb with scBindingOwnerCode := 0 }
  | _ => .error .illegalState

/-- The donated arm is the bound arm on the owner-cleared record. -/
theorem cancelDonatedDonationOnCore_of_donated (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (h : tcb.schedContextBinding = .donated scId owner) :
    cancelDonatedDonationOnCore st tid tcb
      = cancelBoundDonationOnCore st tid { tcb with scBindingOwnerCode := 0 } := by
  simp only [cancelDonatedDonationOnCore, h]

/-- **A successful donated arm is the bound arm on the owner-cleared record**,
which reads as `.bound` at the context the thread held: every theorem about the
bound arm that is handed the record, not the stored one, reads the donated arm
through this. -/
theorem cancelDonatedDonationOnCore_ok_view {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB}
    (h : cancelDonatedDonationOnCore st tid tcb = .ok st') :
    ∃ scId owner, tcb.schedContextBinding = .donated scId owner ∧
      ({ tcb with scBindingOwnerCode := 0 } : TCB).schedContextBinding = .bound scId ∧
      cancelBoundDonationOnCore st tid { tcb with scBindingOwnerCode := 0 } = .ok st' := by
  cases hB : tcb.schedContextBinding with
  | unbound => simp [cancelDonatedDonationOnCore, hB] at h
  | bound _ => simp [cancelDonatedDonationOnCore, hB] at h
  | donated scId owner =>
    exact ⟨scId, owner, rfl, schedContextBinding_ownerCleared_of_donated hB,
      (cancelDonatedDonationOnCore_of_donated st tid tcb scId owner hB).symm.trans h⟩

/-- **The donated arm never refuses a `.donated` holder**: it is the in-place
unbind of the context the thread holds. -/
theorem cancelDonatedDonationOnCore_ok_of_donated (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (h : tcb.schedContextBinding = .donated scId owner) :
    cancelDonatedDonationOnCore st tid tcb = .ok (cancelBoundDonationPerform st tid scId) := by
  rw [cancelDonatedDonationOnCore_of_donated st tid tcb scId owner h]
  exact cancelBoundDonationOnCore_of_bound st tid _ scId
    (schedContextBinding_ownerCleared_of_donated h)

/-- **`v0.35.164`: the per-core donation-cancellation arm, `Except`-shaped** — the
three-way binding match the suspend pipeline's G3 spells inline
(`Lifecycle.Suspend.suspendThreadOnCore`, pinned to this definition by
`suspendDonationArm_eq_cancelDonationArmOnCore`), named, so that the destroy
path runs the same step: `.unbound` is the identity, `.bound` is the in-place
unbind with the exact replenish purge, and `.donated` is the same unbind on the
binding read as the context's own (seL4's `schedContext_unbindTCB` on whichever
thread runs on the context), so the step never refuses
(`cancelDonationArmOnCore_ok`).

Two spellings of one dispatcher exist deliberately, and one is defined through
the other: the bracket form in `IPC/CrossCore/Cancellation.lean` is this
arm in the `withLockSet` bracket convention — the post-state paired with the
outcome, the **pre**-state on an error so a bracket still releases cleanly —
and its body is one `match` over this definition, so a step added here reaches
it by construction.  The suspend's G3 is the one spelling that is not defined
through this one, for the reason its pin records: collapsing it would restate
every proof that splits on G3's match.

Called by `lifecyclePreRetypeCleanup`'s TCB arm (the destroy path) since
`v0.35.164`: a thread is destroyed with its reservation ended the way a
suspended thread's is — seL4's `finaliseCap` → `unbindFromSc`. -/
noncomputable def cancelDonationArmOnCore (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) :
    Except KernelError SystemState :=
  match tcb.schedContextBinding with
  | .unbound => .ok st
  | .bound _ => cancelBoundDonationOnCore st tid tcb
  | .donated _ _ => cancelDonatedDonationOnCore st tid tcb

/-- The `.unbound` arm is the identity — the arm the detachment pack
(`retypeTargetDetached`) puts every retype target on. -/
theorem cancelDonationArmOnCore_of_unbound (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (h : tcb.schedContextBinding = .unbound) :
    cancelDonationArmOnCore st tid tcb = .ok st := by
  simp only [cancelDonationArmOnCore, h]

/-- The `.bound` arm is the per-core unbind at the thread's home core. -/
theorem cancelDonationArmOnCore_of_bound (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (scId : SeLe4n.SchedContextId) (h : tcb.schedContextBinding = .bound scId) :
    cancelDonationArmOnCore st tid tcb
      = cancelBoundDonationOnCore st tid tcb := by
  simp only [cancelDonationArmOnCore, h]

/-- The `.donated` arm is the settling return. -/
theorem cancelDonationArmOnCore_of_donated (st : SystemState) (tid : SeLe4n.ThreadId)
    (tcb : TCB) (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (h : tcb.schedContextBinding = .donated scId owner) :
    cancelDonationArmOnCore st tid tcb = cancelDonatedDonationOnCore st tid tcb := by
  simp only [cancelDonationArmOnCore, h]

/-- **WS-SX SX8: the destroy path's reservation arm never refuses**, on any
binding: `.unbound` is the identity and both other arms are the in-place unbind
of a `.bound` record (`cancelBoundDonationOnCore_of_bound`). -/
theorem cancelDonationArmOnCore_ok (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) :
    ∃ st', cancelDonationArmOnCore st tid tcb = .ok st' := by
  cases hB : tcb.schedContextBinding with
  | unbound => exact ⟨st, cancelDonationArmOnCore_of_unbound st tid tcb hB⟩
  | bound scId =>
    exact ⟨_, (cancelDonationArmOnCore_of_bound st tid tcb scId hB).trans
      (cancelBoundDonationOnCore_of_bound st tid tcb scId hB)⟩
  | donated scId owner =>
    exact ⟨_, (cancelDonationArmOnCore_of_donated st tid tcb scId owner hB).trans
      (cancelDonatedDonationOnCore_ok_of_donated st tid tcb scId owner hB)⟩

-- ============================================================================
-- `v0.35.165`: the reservation a destroyed SchedContext still holds
-- ============================================================================

/-- **`v0.35.165`: release the binding a scheduling context still holds, so a
retype does not leave a thread bound to a destroyed object.**

`lifecyclePreRetypeCleanup`'s `.schedContext` arm refused a context that heads a
reply stack (`scReply.isSome`) and nothing else, so a context **bound** to a
thread passed: the retype then left that thread `.bound scId` (or `.donated scId
owner`, which is the binding a donee holds) naming an object the slot no longer
carries, and `scId`'s replenish entries
queued on that thread's home core under an id the slot's next occupant inherits.
seL4's `finaliseCap` runs `schedContext_unbindAllTCBs` on a scheduling-context
capability; this is that, per core.

**The three writes are `schedContextUnbind`'s own, composed from the same
primitives in the same order** (`SchedContext/Operations.lean` — this module
imports it for exactly that reason): the bound thread's binding cleared through
`updateTcb`, `scId`'s replenishments purged with `purgeReplenishment` on the
core its own release link names (WS-ZA ZA6.3).  What it does
**not** do is rewrite the SchedContext record — the retype replaces the object
outright — or touch the scheduler's run queues and current slots, which is what
keeps the arm's write set empty and the destroy path's confinement result
unchanged.

The TCB-absent arm purges the same way: the purge reads its core from the
context's link, so a bound thread already gone from the store, with no
`cpuAffinity` left to read, costs it nothing.

The binding is cleared whatever it is — `.bound scId` on an owner and `.donated
scId owner` on a donee are the two bindings a context's `boundThread` can name,
and both lose the reservation when the object is destroyed.  A donee's context
is **not** returned to its owner here: the owner is already `.unbound`
(`donationOwnerValid`) and the object it would receive no longer exists. -/
noncomputable def releaseSchedContextBinding (st : SystemState) (scId : SeLe4n.SchedContextId)
    (sc : SeLe4n.Kernel.SchedContext) : SystemState :=
  match sc.boundThread with
  | none => st
  | some tid =>
    match st.getTcb? tid with
    | some tcb =>
      let st1 := st.updateTcb tid fun t =>
        { t with scBindingScCode := 0, scBindingOwnerCode := 0 }
      let st2 := SchedContextOps.purgeReplenishment st1 scId
      -- The reschedule-SGI accumulator (KSC-1): the bound thread leaves
      -- the destroyed reservation, so a queued or current thread's core is
      -- flagged exactly when its key changed.
      markKeyChangeFor st2
        tid tcb.schedKey
    | none =>
      let st1 := SchedContextOps.purgeReplenishment st scId
      st1

/-- `v0.35.165`: a context bound to nothing has no binding to release. -/
@[simp] theorem releaseSchedContextBinding_of_unbound (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (h : sc.boundThread = none) :
    releaseSchedContextBinding st scId sc = st := by
  simp only [releaseSchedContextBinding, h]

/-- `v0.35.165`: the release at a context bound to a thread the store holds. -/
theorem releaseSchedContextBinding_of_bound (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hBound : sc.boundThread = some tid) (hTcb : st.getTcb? tid = some tcb) :
    releaseSchedContextBinding st scId sc =
      (let st1 := st.updateTcb tid fun t =>
        { t with scBindingScCode := 0, scBindingOwnerCode := 0 }
       let st2 := SchedContextOps.purgeReplenishment st1 scId
       markKeyChangeFor st2
         tid tcb.schedKey) := by
  simp only [releaseSchedContextBinding, hBound, hTcb]

/-- `v0.35.165`: the release at a context whose bound thread the store has lost —
the all-cores sweep, for the reason `schedContextUnbind`'s own `none` arm gives. -/
theorem releaseSchedContextBinding_of_missing_tcb (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (tid : SeLe4n.ThreadId)
    (hBound : sc.boundThread = some tid) (hTcb : st.getTcb? tid = none) :
    releaseSchedContextBinding st scId sc =
      (let st1 := SchedContextOps.purgeReplenishment st scId
       st1) := by
  simp only [releaseSchedContextBinding, hBound, hTcb]

/-! ### Frames

The release writes one TCB's `schedContextBinding`, one core's replenish queue
(or every core's, on the TCB-absent arm) — and nothing else.  A replenish
queue is not one of the six `observableSlotsConfinedToCores` slots, so **every** per-core observable is the
pre-state's, which is what keeps the destroy path's write set empty across this
arm.  Stated as `@[simp]` frames on the release rather than left to unfold at
each use site, for the reason the purges' own frames give. -/

@[simp] theorem releaseSchedContextBinding_runQueueOnCore (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (releaseSchedContextBinding st scId sc).scheduler.runQueueOnCore c
      = st.scheduler.runQueueOnCore c := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split <;> simp [SystemState.updateTcb_scheduler]

@[simp] theorem releaseSchedContextBinding_currentOnCore (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (releaseSchedContextBinding st scId sc).scheduler.currentOnCore c
      = st.scheduler.currentOnCore c := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split <;> simp [SystemState.updateTcb_scheduler]

@[simp] theorem releaseSchedContextBinding_activeDomainOnCore (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (releaseSchedContextBinding st scId sc).scheduler.activeDomainOnCore c
      = st.scheduler.activeDomainOnCore c := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split <;> simp [SystemState.updateTcb_scheduler]

@[simp] theorem releaseSchedContextBinding_domainTimeRemainingOnCore (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (releaseSchedContextBinding st scId sc).scheduler.domainTimeRemainingOnCore c
      = st.scheduler.domainTimeRemainingOnCore c := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split <;> simp [SystemState.updateTcb_scheduler]

@[simp] theorem releaseSchedContextBinding_domainScheduleIndexOnCore (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (releaseSchedContextBinding st scId sc).scheduler.domainScheduleIndexOnCore c
      = st.scheduler.domainScheduleIndexOnCore c := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split <;> simp [SystemState.updateTcb_scheduler]

@[simp] theorem releaseSchedContextBinding_machine (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext) :
    (releaseSchedContextBinding st scId sc).machine = st.machine := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split <;> simp [SystemState.updateTcb_machine]

@[simp] theorem releaseSchedContextBinding_tlbShootdown (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext) :
    (releaseSchedContextBinding st scId sc).tlbShootdown = st.tlbShootdown := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split
    · simp only [markKeyChangeFor_tlbShootdown, SchedContextOps.purgeReplenishment_tlbShootdown]
      rw [SystemState.updateTcb_eq_objects_update]
    · simp

@[simp] theorem releaseSchedContextBinding_lifecycle (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext) :
    (releaseSchedContextBinding st scId sc).lifecycle = st.lifecycle := by
  unfold releaseSchedContextBinding
  split
  · rfl
  · split <;> simp [SystemState.updateTcb_lifecycle]

/-- **`v0.35.185` (register row 63): what the release writes to the object table.**

Its **one** object write off the release queue's links, on the arm that has one:
the released thread's binding, cleared.  The replenish purge writes the release
queue and the contexts' release links (WS-ZA ZA6.3), and the index removal is a
record field — so off those links the whole of the release's object picture is
that `updateTcb`.

Stated as an object agreement rather than a state equation, because those two
other writes are real and this claim is not about them. -/
theorem releaseSchedContextBinding_objects_of_bound (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hBound : sc.boundThread = some tid) (hTcb : st.getTcb? tid = some tcb) :
    (releaseSchedContextBinding st scId sc).objectsAgreeOffReleaseLinks
      (st.updateTcb tid fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 }) := by
  rw [releaseSchedContextBinding_of_bound st scId sc tid tcb hBound hTcb]
  exact SystemState.objectsAgreeOffReleaseLinks.congr (markKeyChangeFor_objects _ _ _)
    (SchedContextOps.purgeReplenishment_agree _ _)

/-- **`v0.35.185`**: and the two arms that write no object off the release links —
a context bound to nothing, and one whose bound thread the store has lost, where
the whole of the release is the replenish purge and the index removal. -/
theorem releaseSchedContextBinding_objects_of_no_tcb (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (h : ∀ tid, sc.boundThread = some tid → st.getTcb? tid = none) :
    (releaseSchedContextBinding st scId sc).objectsAgreeOffReleaseLinks st := by
  cases hB : sc.boundThread with
  | none => rw [releaseSchedContextBinding_of_unbound st scId sc hB]; exact .refl _
  | some tid =>
    rw [releaseSchedContextBinding_of_missing_tcb st scId sc tid hB (h tid hB)]
    exact SchedContextOps.purgeReplenishment_agree _ _

/-- `v0.35.165`: the release keeps the object table's extension invariant — its
one object write is the typed TCB rewrite. -/
theorem releaseSchedContextBinding_preserves_objects_invExt (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (hInv : st.objects.invExt) :
    (releaseSchedContextBinding st scId sc).objects.invExt := by
  unfold releaseSchedContextBinding
  split
  · exact hInv
  · split
    · simpa using SchedContextOps.purgeReplenishment_objects_invExt _ _
        (SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv)
    · exact SchedContextOps.purgeReplenishment_objects_invExt _ _ hInv

end SeLe4n.Kernel
