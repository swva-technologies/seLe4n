-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Suspend
import SeLe4n.Kernel.IPC.Invariant.QueueSplicePreservation
import SeLe4n.Kernel.IPC.EndpointQueue.Core
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame
import SeLe4n.Kernel.Scheduler.Operations.ReschedulePending
import SeLe4n.Kernel.Scheduler.Operations.Selection
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.SchedContext.Invariant.BindingLabels
-- WS-SM SM6.E: cleanup-primitive `objects.invExt` lemmas
-- (`removeFromAll*_preserves_objects_invExt`,
-- `cancelDonatedDonationOnCore_preserves_objects_invExt`), composed by the
-- cancellation invariant surface below.
import SeLe4n.Kernel.Lifecycle.Operations.CleanupPreservation

/-! # D1-I: Suspension & Resumption Preservation Theorems

Proves that the suspend's and the resume's helper functions preserve
the kernel's scheduler and lifecycle fields.

## Proof structure

### Transport lemmas (D1-I)
Each helper function preserves non-object state fields:
- `cancelIpcBlocking` preserves scheduler, lifecycle
- `cancelDonation` preserves scheduler
- `clearPendingState` preserves scheduler, lifecycle

Note: `cancelDonation` does NOT preserve lifecycle in the `.donated` case
because `returnDonatedSchedContext` calls `storeObject`, which updates
`lifecycle.objectTypes`. The `cancelIpcBlocking`
and `clearPendingState` helpers DO preserve lifecycle because they only use
direct record-with updates on the `objects` field.
-/

namespace SeLe4n.Kernel.Lifecycle.Suspend

open SeLe4n
open SeLe4n.Kernel.Concurrency (bootCoreId)
open SeLe4n.Model
open SeLe4n.Kernel

-- ============================================================================
-- D1-I: Transport lemmas — scheduler field preservation
-- ============================================================================

/-- **WS-RR RR7.22 (residual, remediation)**: the donation return preserves the
scheduler except the reschedule flags — its three `storeObject`s write `objects`
and the bookkeeping maps, the key-change hook (KSC-1) raises flags only, and the
replenishment migration that *does* write the rest of the scheduler sits at the
`OnCore` layer, where the two home cores are resolved for the bracket. -/
theorem returnDonationToCancelledCaller_scheduler_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) :
    (returnDonationToCancelledCaller st tid tcb).scheduler =
      { st.scheduler with reschedulePending :=
          (returnDonationToCancelledCaller st tid tcb).scheduler.reschedulePending } := by
  refine returnDonationToCancelledCaller_elimPops (P := fun s =>
    s.scheduler = { st.scheduler with reschedulePending := s.scheduler.reschedulePending })
    rfl (fun scId holder n st' _ hPop => ?_) (fun _ _ _ _ _ hK => ?_)
  · exact returnDonatedSchedContext_scheduler_eq _ st' holder scId tid n hPop
  · dsimp only; rw [keepDonatedSchedContext_scheduler_eq hK]

/-- **WS-RR RR7.22 (residual, remediation)**: the donation return never touches
the machine, hence no core's register bank. -/
theorem returnDonationToCancelledCaller_machine_eq (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) :
    (returnDonationToCancelledCaller st tid tcb).machine = st.machine := by
  exact returnDonationToCancelledCaller_elimPops (P := fun s => s.machine = st.machine) rfl
    (fun scId holder n st' _ hPop =>
      returnDonatedSchedContext_machine_eq _ st' holder scId tid n hPop)
    (fun _ _ _ _ _ hK => keepDonatedSchedContext_machine_eq hK)

/-- **WS-RR RR7.22 (residual, remediation)**: the donation return is the identity
at a key that holds no TCB.

Not a special case but a consequence of the operation's shape: the return's
second step looks the *caller* up, so a caller with no TCB makes the whole return
fail with `.objectNotFound`, and the arm declines. -/
theorem returnDonationToCancelledCaller_eq_self_of_getTcb?_none (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hT : st.getTcb? tid = none) :
    returnDonationToCancelledCaller st tid tcb = st := by
  unfold returnDonationToCancelledCaller
  rw [hT]
  cases cancelledCallerDonation? st tid tcb <;> rfl

/-- **WS-RR RR7.22 (residual, remediation)**, restated at WS-OD OD1.4: the
donation return carries every pre-state TCB's `TCB.placement`.

The statement is the one its single consumer (`cancelIpcBlocking_tcb_lookup`)
actually needs — placement (home core and run-queue links), which the hand-back
does not touch.  The three-step chain in that consumer
reads exactly this shape from `removeFromEndpointWaitQueue_tcb_lookup` and
`restoreToReadyCancelled_tcb_lookup`, so the reply arm now matches its
siblings. -/
theorem returnDonationToCancelledCaller_tcb_lookup (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt)
    (k : SeLe4n.ObjId) (t0 : TCB) (hk : st.objects[k]? = some (.tcb t0)) :
    ∃ t', (returnDonationToCancelledCaller st tid tcb).objects[k]? = some (.tcb t') ∧
      t'.placement = t0.placement := by
  -- The refusal arm is all-or-nothing: it returns the *pre*-state, so the
  -- pre-state's own TCB is the witness; each pop rewrites a thread's binding only.
  exact returnDonationToCancelledCaller_elimFrame (P := fun s =>
      ∃ t', s.objects[k]? = some (.tcb t') ∧ t'.placement = t0.placement)
    hInv ⟨t0, hk, rfl⟩ fun _ hF => by
    obtain ⟨_, hkB, _, _, rfl⟩ := hF.tcbFwd k t0 hk
    exact ⟨_, hkB, rfl⟩

/-- **WS-RR RR7.22 (residual, remediation)**: the donation return preserves the
object store's invariant — three `storeObject`s, each of which does. -/
theorem returnDonationToCancelledCaller_preserves_objects_invExt (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt) :
    (returnDonationToCancelledCaller st tid tcb).objects.invExt := by
  exact returnDonationToCancelledCaller_elimFrame hInv hInv fun _ hF => hF.objInv

/-- `v0.35.4`: ...and its completeness. -/
theorem returnDonationToCancelledCaller_preserves_objectIndexSetComplete (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt)
    (hComplete : SeLe4n.Model.objectIndexSetComplete st) :
    SeLe4n.Model.objectIndexSetComplete (returnDonationToCancelledCaller st tid tcb) := by
  exact returnDonationToCancelledCaller_elimPops hComplete
    (fun scId holder n st' _ hPop =>
      returnDonatedSchedContext_preserves_objectIndexSetComplete _ st' holder scId tid n
        hInv hComplete hPop)
    (fun _ _ _ _ _ hK =>
      keepDonatedSchedContext_preserves_objectIndexSetComplete hInv hComplete hK)

/-- **WS-RR RR7.22 (residual, remediation)**: the donation return is the identity
when there is nothing to return — no recorded reply target, no such thread, or a
holder whose binding is not a donation naming this caller. -/
@[simp] theorem returnDonationToCancelledCaller_none (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (h : cancelledCallerDonation? st tid tcb = none) :
    returnDonationToCancelledCaller st tid tcb = st := by
  unfold returnDonationToCancelledCaller
  rw [h]

/-- The splice writes only Reply objects, never a notification. -/
theorem cutThreadReplyFrameOut_preserves_ipcInvariant (st : SystemState) (tcb : TCB)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (cutThreadReplyFrameOut st tcb) := by
  rcases cutThreadReplyFrameOut_cases st tcb with h | ⟨_, _, h⟩
  · rw [h]; exact hIpc
  · intro oid ntfn hN
    exact hIpc oid ntfn (cutReplyFrameOut_notification_backward hInv h oid ntfn hN)

/-- D1-I: cancelIpcBlocking only modifies `objects`, preserving the scheduler
    except the reschedule flags (the donation return's KSC-1 key-change hook).
    Each IPC state branch either (a) is a no-op, (b) uses
    removeFromEndpointWaitQueue (which preserves scheduler) then inserts into
    objects, or (c) uses removeFromNotificationWaitQueue then inserts. -/
theorem cancelIpcBlocking_scheduler_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) :
    (cancelIpcBlocking st tid tcb).scheduler =
      { st.scheduler with
          reschedulePending := (cancelIpcBlocking st tid tcb).scheduler.reschedulePending } := by
  unfold cancelIpcBlocking
  cases tcb.ipcState with
  | ready => rfl
  | blockedOnSend _ | blockedOnReceive _ | blockedOnCall _ =>
    -- restoreToReadyCancelled preserves scheduler, the targeted dequeue preserves scheduler
    rw [restoreToReadyCancelled_scheduler_eq, removeFromBlockingEndpoint_scheduler_eq]
  | blockedOnReply _ =>
    -- WS-SM SM6.D (PR #822 review): the reply-link consume only writes `objects`.
    -- WS-RR RR7.22 (residual, remediation): so does the donation return — its
    -- three `storeObject`s leave the scheduler alone, which is why the
    -- replenishment migration sits at the `OnCore` layer and not here.
    simp only [consumeReplyLink_scheduler_eq,
      restoreToReadyCancelled_scheduler_eq, cutThreadReplyFrameOut_scheduler_eq]
    exact returnDonationToCancelledCaller_scheduler_eq st tid tcb
  | blockedOnNotification _ =>
    rw [restoreToReadyCancelled_scheduler_eq, removeFromNotificationWaitQueue_scheduler_eq]

/-- WS-SM SM8.B: **the IPC-blocking teardown never touches the machine** — and
hence never touches any core's register bank.

The companion of `cancelIpcBlocking_scheduler_eq`, over the same five
`ipcState` arms.  It exists because per-core confinement
(`observableSlotsConfinedToCores`) reads the register banks *as well as* the
scheduler slots: under SM5.I each core banks its own `RegisterFile` inside one
`MachineState`, so "this step wrote no other core's registers" is a genuine
obligation, and a scheduler frame alone does not discharge it.  Without this,
the composed cross-core cancellation `cancelIpcBlockingOnCore` had no
information-flow write set. -/
theorem cancelIpcBlocking_machine_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) :
    (cancelIpcBlocking st tid tcb).machine = st.machine := by
  unfold cancelIpcBlocking
  cases tcb.ipcState with
  | ready => rfl
  | blockedOnSend _ | blockedOnReceive _ | blockedOnCall _ =>
    rw [restoreToReadyCancelled_machine_eq, removeFromBlockingEndpoint_machine_eq]
  | blockedOnReply _ =>
    dsimp only
    rw [consumeReplyLink_machine_eq,
      restoreToReadyCancelled_machine_eq,
      cutThreadReplyFrameOut_machine_eq, returnDonationToCancelledCaller_machine_eq]
  | blockedOnNotification _ =>
    rw [restoreToReadyCancelled_machine_eq, removeFromNotificationWaitQueue_machine_eq]

/-- D1-I: clearPendingState only modifies `objects`, preserving the scheduler. -/
theorem clearPendingState_scheduler_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (clearPendingState st tid).scheduler = st.scheduler := by
  unfold clearPendingState; exact SystemState.updateTcb_scheduler _ _ _

-- ============================================================================
-- D1-I: Transport lemmas — lifecycle preservation (retired at WS-RR RR8.5)
-- ============================================================================
-- `cancelIpcBlocking_lifecycle_eq` is DELETED.  It said the cancellation leaves
-- `lifecycle` definitionally unchanged when no donation is returned and no frame
-- sits above the victim's, and both hypotheses existed for one reason: a
-- `storeObject` on that arm rewrites the lifecycle bookkeeping at the key it
-- stores (WS-RR RR7.22 residual; `v0.35.4`).  Since WS-RR RR8.5 the reply-link
-- teardown is the reply path's own `consumeCallerReply`
-- (`SystemState.consumeCallerReplyLink`) rather than a pair of raw inserts, so
-- it runs through `storeObject` too, and the frame would need a third hypothesis
-- — `tcb.replyObject = none` — which `blockedOnReplyHasReplyObject` refutes on
-- every reachable `.blockedOnReply` state: the theorem could only hold
-- vacuously.  Nothing consumed it (its own docstring said so).  A caller that
-- needs the lifecycle metadata across a cancellation needs a *semantic* frame —
-- the values `storeObject` rewrites there are the ones already present — and
-- that is a statement about `storeObject`, owed once, not about this arm.

/-- D1-I: clearPendingState preserves lifecycle. -/
theorem clearPendingState_lifecycle_eq
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    (clearPendingState st tid).lifecycle = st.lifecycle := by
  unfold clearPendingState; exact SystemState.updateTcb_lifecycle _ _ _

-- ============================================================================
-- D1-I: Transport lemmas — lifecycle preservation (retired at WS-RR RR8.5)
-- ============================================================================
-- `cancelIpcBlocking_lifecycle_eq` is DELETED.  It said the cancellation leaves
-- `lifecycle` definitionally unchanged when no donation is returned and no frame
-- sits above the victim's, and both hypotheses existed for one reason: a
-- `storeObject` on that arm rewrites the lifecycle bookkeeping at the key it
-- stores (WS-RR RR7.22 residual; `v0.35.4`).  Since WS-RR RR8.5 the reply-link
-- teardown is the reply path's own `consumeCallerReply`
-- (`SystemState.consumeCallerReplyLink`) rather than a pair of raw inserts, so
-- it runs through `storeObject` too, and the frame would need a third hypothesis
-- — `tcb.replyObject = none` — which `blockedOnReplyHasReplyObject` refutes on
-- every reachable `.blockedOnReply` state: the theorem could only hold
-- vacuously.  Nothing consumed it (its own docstring said so).  A caller that
-- needs the lifecycle metadata across a cancellation needs a *semantic* frame —
-- the values `storeObject` rewrites there are the ones already present — and
-- that is a statement about `storeObject`, owed once, not about this arm.

/-- WS-RC R5.B.2 / Phase Q1: `restoreToReady` preserves `invExt` (the
    object store's count invariant) on the `objects` field. -/
theorem restoreToReadyStaging_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool)
    (hObjInv : st.objects.invExt) :
    (restoreToReadyStaging st tid restart).objects.invExt := by
  unfold restoreToReadyStaging
  exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hObjInv

theorem restoreToReady_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) :
    (restoreToReady st tid).objects.invExt :=
  restoreToReadyStaging_invExt st tid false hObjInv

/-- **WS-RR RR7.14**: and the cancellation spelling — the staged frame is one
more field of the same single TCB insert. -/
theorem restoreToReadyCancelled_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) :
    (restoreToReadyCancelled st tid).objects.invExt :=
  restoreToReadyStaging_invExt st tid _ hObjInv

-- ============================================================================
-- WS-SM SM6.E: cancellation preserves `objects.invExt`
-- ============================================================================
-- The single-core cancellation invariant surface consumed by the SM6.E
-- cross-core cancellation module (`IPC.CrossCore.Cancellation`): every
-- cancellation arm is a composition of store-sweep removals
-- (`removeFromAll*`, CleanupPreservation), single-object `insert`s, and
-- `storeObject` steps — each preserving the object store's invariant.

/-- WS-SM SM6.E: `consumeReplyLink` preserves `objects.invExt`.

**WS-RR RR8.5**: a corollary of the reply path's
`consumeCallerReply_preserves_objects_invExt` through the bridge
`consumeCallerReply_eq_link` — the cancellation teardown *is* that step, so the
fact is proved once. -/
theorem consumeReplyLink_preserves_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) :
    (consumeReplyLink st tid tcb).objects.invExt := by
  unfold consumeReplyLink
  cases tcb.replyObject with
  | none => exact hInv
  | some rid =>
    exact SystemState.consumeCallerReply_preserves_objects_invExt st _ tid rid hInv
      (SystemState.consumeCallerReply_eq_link st tid rid)

/-- WS-SM SM6.E: `cancelIpcBlocking` preserves `objects.invExt` — every
`ipcState` arm composes a store-sweep removal (endpoint queues / notification
waiter lists), the reply-link consume, and the `restoreToReady` TCB clear,
each of which preserves the object store's invariant. -/
theorem cancelIpcBlocking_preserves_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) :
    (cancelIpcBlocking st tid tcb).objects.invExt := by
  unfold cancelIpcBlocking
  cases tcb.ipcState with
  | ready => exact hInv
  | blockedOnSend _ | blockedOnReceive _ | blockedOnCall _ =>
    exact restoreToReadyCancelled_invExt _ _
      (removeFromBlockingEndpoint_preserves_objects_invExt st tid _ hInv)
  | blockedOnReply _ =>
    exact 
      (consumeReplyLink_preserves_objects_invExt _ _ _
      (restoreToReadyCancelled_invExt _ _
        (cutThreadReplyFrameOut_preserves_objects_invExt _ tcb
          (returnDonationToCancelledCaller_preserves_objects_invExt st tid tcb hInv))))
  | blockedOnNotification _ =>
    exact restoreToReadyCancelled_invExt _ _
      (removeFromNotificationWaitQueue_preserves_objects_invExt st tid hInv)

-- ============================================================================
-- WS-SM SM6.E: per-key TCB lookup frames of the cancellation teardown
-- ============================================================================
-- The teardown never changes the *kind* or the `TCB.placement` of a key that
-- holds a TCB (it rewrites IPC/queue-link fields only), and never
-- materialises a TCB at the victim's key when none was there.  These frames
-- are what `cancelIpcBlocking_determineTargetCore_eq` (`IPC.CrossCore.Cancellation`
-- §3) reads: the victim's home core — the `.bound` arm's replenish purge core
-- in `suspendThreadOnCore` — is the same before and after the teardown.  Until
-- WS-RR RR8.6 they also discharged the resolution hypotheses of the
-- deschedule's bridge to the composite, which is definitional now that both
-- read the placement at the state the removal acts on.

/-- WS-SM SM6.E: `restoreToReady` preserves TCB-kind and `TCB.placement` at
every key — the conditional rewrite clears IPC and queue-link fields only. -/
theorem restoreToReadyStaging_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool)
    (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (restoreToReadyStaging st tid restart).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement := by
  unfold restoreToReadyStaging
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact ⟨t0, hPre, rfl⟩
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT]
    cases restart with
    | false =>
        exact insert_tcb_rewrite_lookup (motive := fun a b => a.placement = b.placement)
          st.objects tid.toObjId k t _ t0 (fun _ => rfl) hInv
          ((SystemState.getTcb?_eq_some_iff st tid t).mp hT) rfl hPre
    | true =>
        exact insert_tcb_rewrite_lookup (motive := fun a b => a.placement = b.placement)
          st.objects tid.toObjId k t _ t0 (fun _ => rfl) hInv
          ((SystemState.getTcb?_eq_some_iff st tid t).mp hT) rfl hPre

theorem restoreToReady_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId) (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (restoreToReady st tid).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement :=
  restoreToReadyStaging_tcb_lookup st tid false k t0 hInv hPre

/-- **WS-RR RR7.14**: and the cancellation spelling.  The staged frame writes
`registerContext`, which is neither the object's kind nor its `TCB.placement`. -/
theorem restoreToReadyCancelled_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId) (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (restoreToReadyCancelled st tid).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement :=
  restoreToReadyStaging_tcb_lookup st tid _ k t0 hInv hPre

/-- WS-SM SM6.E: `consumeReplyLink` preserves TCB-kind and `TCB.placement` at
every key.

**WS-RR RR8.5**: read off the consume's two sharp pointwise readings — the
caller's own key holds the pre-state TCB with `replyObject` cleared and nothing
else moved (`consumeCallerReply_tcb_caller`), and every other TCB-holding key is
untouched (`consumeCallerReply_tcb_other`). -/
theorem consumeReplyLink_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (consumeReplyLink st tid tcb).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement := by
  unfold consumeReplyLink
  cases tcb.replyObject with
  | none => exact ⟨t0, hPre, rfl⟩
  | some rid =>
    have hStep := SystemState.consumeCallerReply_eq_link st tid rid
    by_cases hk : k = tid.toObjId
    · subst hk
      exact ⟨{ t0 with replyObjectCode := 0 },
        SystemState.consumeCallerReply_tcb_caller st _ tid rid hInv hStep t0 hPre, rfl⟩
    · exact ⟨t0, SystemState.consumeCallerReply_tcb_other st _ tid rid hInv hStep k t0 hk hPre,
        rfl⟩

/-- The reply arm of `cancelIpcBlocking` keeps every thread a thread, at its
placement. -/
theorem cancelIpcBlocking_tcb_lookup_reply
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (consumeReplyLink (restoreToReadyCancelled
        (cutThreadReplyFrameOut (returnDonationToCancelledCaller st tid tcb) tcb) tid)
        tid tcb).objects[k]? = some (.tcb t') ∧ t'.placement = t0.placement := by
    -- WS-RR RR7.22 (residual, remediation): the donation return is the extra
    -- step — the binding hand-back.  It does not touch `TCB.placement`, which is what this chain tracks, so the reply arm reads the
    -- same shape as its three siblings.
    obtain ⟨t₀, hL0, hAff0⟩ :=
      returnDonationToCancelledCaller_tcb_lookup st tid tcb hInv k t0 hPre
    have hInvR := returnDonationToCancelledCaller_preserves_objects_invExt st tid tcb hInv
    -- `v0.35.4`: the frame cut writes only Reply objects, so the TCB is untouched.
    have hLD := cutThreadReplyFrameOut_tcb_eq _ tcb hInvR k t₀ hL0
    have hInvD := cutThreadReplyFrameOut_preserves_objects_invExt _ tcb hInvR
    obtain ⟨t₁, hL1, hAff1⟩ :=
      restoreToReadyCancelled_tcb_lookup
        (cutThreadReplyFrameOut (returnDonationToCancelledCaller st tid tcb) tcb) tid k _
        hInvD hLD
    obtain ⟨t₂, hL2, hAff2⟩ :=
      consumeReplyLink_tcb_lookup
        (restoreToReadyCancelled
          (cutThreadReplyFrameOut (returnDonationToCancelledCaller st tid tcb) tcb) tid)
        tid tcb k t₁ (restoreToReadyCancelled_invExt _ tid hInvD) hL1
    exact ⟨t₂, hL2, (hAff2.trans hAff1).trans hAff0⟩

/-- WS-SM SM6.E: `cancelIpcBlocking` preserves TCB-kind and `TCB.placement` at
every key — each `ipcState` arm composes the sweep frames with the teardown
rewrites, none of which changes a stored TCB's kind or `TCB.placement`. -/
theorem cancelIpcBlocking_tcb_lookup
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (cancelIpcBlocking st tid tcb).objects[k]? = some (.tcb t')
      ∧ t'.placement = t0.placement := by
  unfold cancelIpcBlocking
  cases hS : tcb.ipcState with
  | ready => exact ⟨t0, hPre, rfl⟩
  | blockedOnSend _ | blockedOnReceive _ | blockedOnCall _ =>
    obtain ⟨hInvE, t₁, hL1, hAff1⟩ :=
      removeFromBlockingEndpoint_tcb_lookup st tid _ k t0 hInv hRings hT (by rw [hS]; rfl) hPre
    obtain ⟨t₂, hL2, hAff2⟩ :=
      restoreToReadyCancelled_tcb_lookup (removeFromBlockingEndpoint st tid _) tid k t₁
        hInvE hL1
    exact ⟨t₂, hL2, hAff2.trans hAff1⟩
  | blockedOnReply _ => exact cancelIpcBlocking_tcb_lookup_reply st tid tcb k t0 hInv hPre
  | blockedOnNotification _ =>
    obtain ⟨hInvN, t₁, hL1, hAff1⟩ :=
      removeFromNotificationWaitQueue_tcb_lookup st tid k t0 hInv hRings hPre
    obtain ⟨t₂, hL2, hAff2⟩ :=
      restoreToReadyCancelled_tcb_lookup (removeFromNotificationWaitQueue st tid) tid k t₁
        hInvN hL1
    exact ⟨t₂, hL2, hAff2.trans hAff1⟩

/-- WS-WQ WQ3.3: `cancelIpcBlocking` keeps every thread a thread. -/
theorem cancelIpcBlocking_tcb_present
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (k : SeLe4n.ObjId) (t0 : TCB)
    (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    ∃ t' : TCB, (cancelIpcBlocking st tid tcb).objects[k]? = some (.tcb t') := by
  unfold cancelIpcBlocking
  cases tcb.ipcState with
  | ready => exact ⟨t0, hPre⟩
  | blockedOnSend e | blockedOnReceive e | blockedOnCall e =>
    have hR := removeFromBlockingEndpoint_reach st tid e hInv
    obtain ⟨t₁, hL1, -⟩ := hR.tcb_forward hPre
    obtain ⟨t₂, hL2, -⟩ :=
      restoreToReadyCancelled_tcb_lookup (removeFromBlockingEndpoint st tid e) tid k t₁ hR.1 hL1
    exact ⟨t₂, hL2⟩
  | blockedOnReply _ =>
    obtain ⟨t₂, hL2, -⟩ := cancelIpcBlocking_tcb_lookup_reply st tid tcb k t0 hInv hPre
    exact ⟨t₂, hL2⟩
  | blockedOnNotification _ =>
    obtain ⟨t₁, hL1, -⟩ := removeFromNotificationWaitQueue_tcb_forward st tid k t0 hInv hPre
    obtain ⟨t₂, hL2, -⟩ :=
      restoreToReadyCancelled_tcb_lookup (removeFromNotificationWaitQueue st tid) tid k t₁
        (removeFromNotificationWaitQueue_reach st tid hInv).1 hL1
    exact ⟨t₂, hL2⟩

/-- WS-SM SM6.E: `restoreToReady` is the identity when the thread resolves
to no TCB — the rewrite is guarded on the TCB read. -/
theorem restoreToReadyStaging_eq_self_of_getTcb?_none
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool)
    (h : st.getTcb? tid = none) :
    restoreToReadyStaging st tid restart = st := by
  unfold restoreToReadyStaging
  exact SystemState.updateTcb_eq_self_of_none h _

theorem restoreToReady_eq_self_of_getTcb?_none
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (h : st.getTcb? tid = none) :
    restoreToReady st tid = st :=
  restoreToReadyStaging_eq_self_of_getTcb?_none st tid false h

/-- **WS-RR RR7.14**: and the cancellation spelling — the frame is staged into
a TCB, so no TCB means nothing to stage into and nothing written. -/
theorem restoreToReadyCancelled_eq_self_of_getTcb?_none
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (h : st.getTcb? tid = none) :
    restoreToReadyCancelled st tid = st :=
  restoreToReadyStaging_eq_self_of_getTcb?_none st tid _ h

/-- WS-SM SM6.E: the teardown never materialises a TCB at the victim's key —
`getTcb?`-resolution failure is preserved by `cancelIpcBlocking` (the sweeps
write endpoint/notification values, the guarded TCB rewrites are identities,
and the Reply write can never alias the victim's key into a TCB). -/
theorem cancelIpcBlocking_getTcb?_none
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (hT : st.getTcb? tid = none) :
    (cancelIpcBlocking st tid tcb).getTcb? tid = none := by
  have hNo : ∀ t : TCB, st.objects[tid.toObjId]? ≠ some (.tcb t) := fun t h => by
    have hSome := (SystemState.getTcb?_eq_some_iff st tid t).mpr h
    rw [hT] at hSome
    cases hSome
  unfold cancelIpcBlocking
  cases tcb.ipcState with
  | ready => exact hT
  | blockedOnSend ep | blockedOnReceive ep | blockedOnCall ep =>
    obtain ⟨hInvE, hNoE⟩ := removeFromBlockingEndpoint_no_tcb st tid ep hInv hNo
    have hTE : (removeFromBlockingEndpoint st tid ep).getTcb? tid = none := by
      cases hX : (removeFromBlockingEndpoint st tid ep).getTcb? tid with
      | none => rfl
      | some t =>
        exact absurd ((SystemState.getTcb?_eq_some_iff _ tid t).mp hX) (hNoE t)
    show (restoreToReadyCancelled (removeFromBlockingEndpoint st tid ep) tid).getTcb? tid
      = none
    rw [restoreToReadyCancelled_eq_self_of_getTcb?_none _ tid hTE]
    exact hTE
  | blockedOnReply _ =>
    show (consumeReplyLink
      (restoreToReadyCancelled
        (cutThreadReplyFrameOut (returnDonationToCancelledCaller st tid tcb) tcb) tid)
      tid tcb).getTcb? tid = none
    rw [returnDonationToCancelledCaller_eq_self_of_getTcb?_none st tid tcb hT]
    -- `v0.35.4`: the frame cut writes only Reply objects, so the victim's key
    -- still holds no TCB after it.
    have hTD : (cutThreadReplyFrameOut st tcb).getTcb? tid = none := by
      rw [cutThreadReplyFrameOut_getTcb?_eq st tcb hInv tid]; exact hT
    have hInvD : (cutThreadReplyFrameOut st tcb).objects.invExt :=
      cutThreadReplyFrameOut_preserves_objects_invExt st tcb hInv
    have hNoD : ∀ t : TCB,
        (cutThreadReplyFrameOut st tcb).objects[tid.toObjId]? ≠ some (.tcb t) := by
      intro t h
      have hSome := (SystemState.getTcb?_eq_some_iff _ tid t).mpr h
      rw [hTD] at hSome
      cases hSome
    generalize hD : cutThreadReplyFrameOut st tcb = sD at hTD hInvD hNoD ⊢
    rw [restoreToReadyCancelled_eq_self_of_getTcb?_none sD tid hTD]
    unfold consumeReplyLink
    cases tcb.replyObject with
    | none => exact hTD
    | some rid =>
      show (sD.consumeCallerReplyLink tid rid).getTcb? tid = none
      -- WS-RR RR8.5: the teardown is the reply path's consume, which never
      -- materialises a TCB at a key that held none — every post-state TCB reads
      -- back to a pre-state one (`consumeCallerReply_tcb_forward`).
      cases hX : (sD.consumeCallerReplyLink tid rid).getTcb? tid with
      | none => rfl
      | some t =>
        exfalso
        obtain ⟨ty, hTy, -⟩ := SystemState.consumeCallerReply_tcb_forward sD _ tid rid hInvD
          (SystemState.consumeCallerReply_eq_link sD tid rid) tid.toObjId t
          ((SystemState.getTcb?_eq_some_iff _ tid t).mp hX)
        exact hNoD ty hTy
  | blockedOnNotification _ =>
    obtain ⟨hInvN, hNoN⟩ := removeFromNotificationWaitQueue_no_tcb st tid hInv hNo
    have hTN : (removeFromNotificationWaitQueue st tid).getTcb? tid = none := by
      cases hX : (removeFromNotificationWaitQueue st tid).getTcb? tid with
      | none => rfl
      | some t =>
        exact absurd ((SystemState.getTcb?_eq_some_iff _ tid t).mp hX) (hNoN t)
    show (restoreToReadyCancelled (removeFromNotificationWaitQueue st tid) tid).getTcb? tid
      = none
    rw [restoreToReadyCancelled_eq_self_of_getTcb?_none _ tid hTN]
    exact hTN

-- ============================================================================
-- WS-SM SM6.E: cancellation preserves `ipcInvariant`
-- ============================================================================
-- The notification well-formedness invariant across the cancellation
-- teardown and the donation arms: every object write is either a
-- non-notification insert (TCB rewrites, the Reply-caller clear, the
-- SchedContext unbind) or the notification unlink's queue-end rewrite
-- (well-formed by `notificationQueueWellFormed_unlink`).

/-- WS-SM SM6.E: `restoreToReady` preserves `ipcInvariant` — its only write
is a `.tcb` rewrite. -/
theorem restoreToReadyStaging_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (restoreToReadyStaging st tid restart) := by
  unfold restoreToReadyStaging
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact hIpc
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT]
    exact ipcInvariant_insert_tcb st tid.toObjId _ hInv hIpc

theorem restoreToReady_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (restoreToReady st tid) :=
  restoreToReadyStaging_preserves_ipcInvariant st tid false hInv hIpc

/-- **WS-RR RR7.14**: and the cancellation spelling — still a single `.tcb`
rewrite, so still notification-safe. -/
theorem restoreToReadyCancelled_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (restoreToReadyCancelled st tid) :=
  restoreToReadyStaging_preserves_ipcInvariant st tid _ hInv hIpc

/-- WS-SM SM6.E: `consumeReplyLink` preserves `ipcInvariant`.

**WS-RR RR8.5**: the reply path's `consumeCallerReply_preserves_ipcInvariant`
through the bridge — the consume reads `.notification` objects nowhere and writes
a `.reply` slot and a `.tcb` slot. -/
theorem consumeReplyLink_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (consumeReplyLink st tid tcb) := by
  unfold consumeReplyLink
  cases tcb.replyObject with
  | none => exact hIpc
  | some rid =>
    exact consumeCallerReply_preserves_ipcInvariant st _ tid rid hInv hIpc
      (SystemState.consumeCallerReply_eq_link st tid rid)

/-- **WS-RR RR7.22 (residual, remediation)**: the donation return preserves
`ipcInvariant` — it writes a SchedContext and two TCBs, never a notification. -/
theorem returnDonationToCancelledCaller_preserves_ipcInvariant (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (returnDonationToCancelledCaller st tid tcb) := by
  exact returnDonationToCancelledCaller_elimFrame hInv hIpc fun _ hF oid ntfn hN =>
    hIpc oid ntfn (hF.notification_backward oid ntfn hN)

/-- WS-SM SM6.E: `cancelIpcBlocking` preserves `ipcInvariant` — every
`ipcState` arm composes the sweeps' notification-safe rewrites with the
non-notification teardown writes. -/
theorem cancelIpcBlocking_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (cancelIpcBlocking st tid tcb) := by
  unfold cancelIpcBlocking
  cases tcb.ipcState with
  | ready => exact hIpc
  | blockedOnSend _ | blockedOnReceive _ | blockedOnCall _ =>
    exact restoreToReadyCancelled_preserves_ipcInvariant _ tid
      (removeFromBlockingEndpoint_preserves_objects_invExt st tid _ hInv)
      (removeFromBlockingEndpoint_preserves_ipcInvariant st tid _ hInv hIpc)
  | blockedOnReply _ =>
    have hInvR := returnDonationToCancelledCaller_preserves_objects_invExt st tid tcb hInv
    have hInvD := cutThreadReplyFrameOut_preserves_objects_invExt _ tcb hInvR
    exact 
      (consumeReplyLink_preserves_ipcInvariant _ tid tcb
      (restoreToReadyCancelled_invExt _ tid hInvD)
      (restoreToReadyCancelled_preserves_ipcInvariant _ tid hInvD
        (cutThreadReplyFrameOut_preserves_ipcInvariant _ tcb hInvR
          (returnDonationToCancelledCaller_preserves_ipcInvariant st tid tcb hInv hIpc))))
  | blockedOnNotification _ =>
    exact restoreToReadyCancelled_preserves_ipcInvariant _ tid
      (removeFromNotificationWaitQueue_preserves_objects_invExt st tid hInv)
      (removeFromNotificationWaitQueue_preserves_ipcInvariant st tid hInv hIpc)

-- ============================================================================
-- WS-ZA ZA6.33: the suspend's head cut — what it keeps
-- ============================================================================

/-- WS-ZA ZA6.33: a context's head cleared is a kind-preserving
write. -/
theorem updateSchedContext_kindPreservingWrite (st : SystemState)
    (scId : SeLe4n.SchedContextId) (f : SchedContext → SchedContext)
    (hInv : st.objects.invExt) :
    kindPreservingWrite st (st.updateSchedContext scId f) := by
  unfold SystemState.updateSchedContext
  split
  · next sc h _ =>
    refine SystemState.rewriteObject_kindPreservingWrite _ _ _ _ hInv (fun old hOld => ?_)
      (fun old hOld => ?_) (fun old hOld => ?_) (fun old hOld => ?_) (fun old hOld => ?_)
    all_goals
      rw [(SystemState.getSchedContext?_eq_some_iff st scId sc).mp h] at hOld; cases hOld; rfl
  · exact kindPreservingWrite.refl st

/-- WS-ZA ZA6.33: the head cut keeps the store's invariant. -/
theorem cutHeadFrameKeepingContext_preserves_objects_invExt (st : SystemState)
    (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt) :
    (cutHeadFrameKeepingContext st rid).objects.invExt :=
  cutHeadFrameKeepingContext_closed (fun s => s.objects.invExt)
    (fun s s1 _ _ _ h _ _ hS => SystemState.updateSchedContext_preserves_objects_invExt _ _ _
      (storeObject_preserves_objects_invExt s s1 _ _ h hS))
    (fun s _ _ _ _ h _ _ _ => by
      show (markKeyChangeFrom _ _ _).objects.invExt
      rw [markKeyChangeFrom_objects]
      exact SystemState.updateTcb_preserves_objects_invExt _ _ _ h)
    st rid hInv

/-- WS-ZA ZA6.33: **the head cut is a kind-preserving write**: a reply for a
reply, a context for a context, a thread for a thread. -/
theorem cutHeadFrameKeepingContext_kindPreservingWrite (st : SystemState)
    (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt) :
    kindPreservingWrite st (cutHeadFrameKeepingContext st rid) := by
  refine (cutHeadFrameKeepingContext_closed
    (fun s => s.objects.invExt ∧ kindPreservingWrite st s) ?_ ?_ st rid
    ⟨hInv, kindPreservingWrite.refl st⟩).2
  · intro s s1 rid' r _ ⟨h, hK⟩ _ hR hS
    have hK1 : kindPreservingWrite s s1 :=
      storeObject_kindPreservingWrite h hS ((SystemState.getReply?_eq_some_iff s rid' r).mp hR)
        rfl (by simp [KernelObject.objectType])
    have hI1 := storeObject_preserves_objects_invExt s s1 _ _ h hS
    exact ⟨SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI1,
      hK.trans (hK1.trans (updateSchedContext_kindPreservingWrite _ _ _ hI1))⟩
  · intro s _ holder _ _ ⟨h, hK⟩ _ _ _
    refine ⟨by rw [markKeyChangeFrom_objects]; exact SystemState.updateTcb_preserves_objects_invExt _ _ _ h, ?_⟩
    exact hK.trans ((SystemState.updateTcb_kindPreservingWrite s holder _ h).trans
      (kindPreservingWrite.of_objects_eq (markKeyChangeFrom_objects _ _ _)
        (markKeyChangeFrom_ghostsKept _ _ _)))

/-- A context rewrite moves no object of another kind. -/
theorem updateSchedContext_objects_backward_of_kind (s : SystemState)
    (scId : SeLe4n.SchedContextId) (f : SchedContext → SchedContext) (h : s.objects.invExt)
    (oid : SeLe4n.ObjId) (o : KernelObject) (hk : ¬ donationReturnWritesKind o)
    (hp : (s.updateSchedContext scId f).objects[oid]? = some o) : s.objects[oid]? = some o := by
  by_cases hEq : scId.toObjId = oid
  · subst hEq
    unfold SystemState.updateSchedContext at hp
    split at hp
    · rw [SystemState.rewriteObject_objects_self _ _ _ _ h] at hp
      cases hp; exact absurd trivial hk
    · exact hp
  · rwa [SystemState.updateSchedContext_objects_ne _ _ _ _ hEq h] at hp

/-- A thread rewrite moves no object of another kind. -/
theorem updateTcb_objects_backward_of_kind (s : SystemState)
    (tid : SeLe4n.ThreadId) (f : TCB → TCB) (h : s.objects.invExt)
    (oid : SeLe4n.ObjId) (o : KernelObject) (hk : ¬ donationReturnWritesKind o)
    (hp : (s.updateTcb tid f).objects[oid]? = some o) : s.objects[oid]? = some o := by
  by_cases hEq : tid.toObjId = oid
  · subst hEq
    unfold SystemState.updateTcb at hp
    split at hp
    · rw [SystemState.rewriteObject_objects_self _ _ _ _ h] at hp
      cases hp; exact absurd trivial hk
    · exact hp
  · rwa [SystemState.updateTcb_objects_ne _ _ _ _ hEq h] at hp

/-- WS-ZA ZA6.33: **the head cut moves only objects of the kinds the donation
return writes**: a key holding anything but a context, a reply or a thread
afterwards held it before. -/
theorem cutHeadFrameKeepingContext_objects_backward_of_kind (st : SystemState)
    (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt) (oid : SeLe4n.ObjId) (o : KernelObject)
    (hKind : ¬ donationReturnWritesKind o)
    (hPost : (cutHeadFrameKeepingContext st rid).objects[oid]? = some o) :
    st.objects[oid]? = some o := by
  refine (cutHeadFrameKeepingContext_closed
    (fun s => s.objects.invExt ∧ ((s.objects[oid]? = some o) → st.objects[oid]? = some o))
    ?_ ?_ st rid ⟨hInv, id⟩).2 hPost
  · intro s s1 rid' r _ ⟨h, hB⟩ _ _ hS
    have hI1 := storeObject_preserves_objects_invExt s s1 _ _ h hS
    refine ⟨SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI1, fun hp => hB ?_⟩
    have h1 := updateSchedContext_objects_backward_of_kind _ _ _ hI1 oid o hKind hp
    by_cases hEq : oid = rid'.toObjId
    · subst hEq
      rw [storeObject_objects_eq s s1 _ _ h hS] at h1
      cases h1; exact absurd trivial hKind
    · rwa [storeObject_objects_ne s s1 _ _ _ hEq h hS] at h1
  · intro s _ holder _ _ ⟨h, hB⟩ _ _ _
    refine ⟨by rw [markKeyChangeFrom_objects]; exact SystemState.updateTcb_preserves_objects_invExt _ _ _ h,
      fun hp => hB ?_⟩
    rw [markKeyChangeFrom_objects] at hp
    exact updateTcb_objects_backward_of_kind _ _ _ h oid o hKind hp

/-- WS-ZA ZA6.33: the head cut keeps `ipcInvariant`: it writes no notification. -/
theorem cutHeadFrameKeepingContext_preserves_ipcInvariant (st : SystemState)
    (rid : SeLe4n.ReplyId) (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (cutHeadFrameKeepingContext st rid) := fun oid ntfn hN =>
  hIpc oid ntfn (cutHeadFrameKeepingContext_objects_backward_of_kind st rid hInv oid _
    (donationReturnWritesKind_notification ntfn) hN)

/-- WS-ZA ZA6.33: the thread-keyed head cut keeps the store's invariant. -/
theorem cutThreadHeadFrameKeepingContext_preserves_objects_invExt (st : SystemState)
    (tcb : TCB) (hInv : st.objects.invExt) :
    (cutThreadHeadFrameKeepingContext st tcb).objects.invExt := by
  unfold cutThreadHeadFrameKeepingContext; split
  · exact hInv
  · exact cutHeadFrameKeepingContext_preserves_objects_invExt _ _ hInv

/-- WS-ZA ZA6.33: ...and `ipcInvariant`. -/
theorem cutThreadHeadFrameKeepingContext_preserves_ipcInvariant (st : SystemState)
    (tcb : TCB) (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (cutThreadHeadFrameKeepingContext st tcb) := by
  unfold cutThreadHeadFrameKeepingContext; split
  · exact hIpc
  · exact cutHeadFrameKeepingContext_preserves_ipcInvariant _ _ hInv hIpc

/-- WS-ZA ZA6.33: the cancelled caller's head cut keeps the store's invariant. -/
theorem cutCancelledCallerHead_preserves_objects_invExt (st : SystemState)
    (tcb : TCB) (hInv : st.objects.invExt) :
    (cutCancelledCallerHead st tcb).objects.invExt := by
  unfold cutCancelledCallerHead; split
  · exact cutThreadHeadFrameKeepingContext_preserves_objects_invExt _ _ hInv
  · exact hInv

/-- WS-ZA ZA6.33: ...and `ipcInvariant`. -/
theorem cutCancelledCallerHead_preserves_ipcInvariant (st : SystemState)
    (tcb : TCB) (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (cutCancelledCallerHead st tcb) := by
  unfold cutCancelledCallerHead; split
  · exact cutThreadHeadFrameKeepingContext_preserves_ipcInvariant _ _ hInv hIpc
  · exact hIpc

/-- WS-ZA ZA6.33: the suspend's IPC cancel keeps the store's invariant. -/
theorem cancelIpcKeepingContexts_preserves_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt) :
    (cancelIpcKeepingContexts st tid tcb).objects.invExt :=
  cancelIpcBlocking_preserves_objects_invExt _ tid tcb
    (cutCancelledCallerHead_preserves_objects_invExt st tcb hInv)

/-- WS-ZA ZA6.33: ...and `ipcInvariant`. -/
theorem cancelIpcKeepingContexts_preserves_ipcInvariant
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (hIpc : ipcInvariant st) :
    ipcInvariant (cancelIpcKeepingContexts st tid tcb) :=
  cancelIpcBlocking_preserves_ipcInvariant _ tid tcb
    (cutCancelledCallerHead_preserves_objects_invExt st tcb hInv)
    (cutCancelledCallerHead_preserves_ipcInvariant st tcb hInv hIpc)

/-- WS-ZA ZA6.33: the release removal writes the release links alone. -/
theorem releaseRemoveThread_releaseOnlyWrite (st : SystemState) (tid : SeLe4n.ThreadId) :
    (releaseRemoveThread st tid).releaseOnlyWrite st := by
  rcases releaseRemoveThread_cases st tid with e | ⟨s, _, e⟩ <;> rw [e]
  · exact SystemState.releaseOnlyWrite.refl st
  · exact SchedContextOps.purgeReplenishment_releaseOnlyWrite st s

/-- WS-ZA ZA6.33: ...so it agrees with its pre-state off the release links. -/
theorem releaseRemoveThread_agree (st : SystemState) (tid : SeLe4n.ThreadId) :
    (releaseRemoveThread st tid).objectsAgreeOffReleaseLinks st := by
  rcases releaseRemoveThread_cases st tid with e | ⟨s, _, e⟩ <;> rw [e]
  · exact SystemState.objectsAgreeOffReleaseLinks.refl st
  · exact SchedContextOps.purgeReplenishment_agree st s

/-- WS-ZA ZA6.33: ...and keeps the store's invariant. -/
theorem releaseRemoveThread_objects_invExt (st : SystemState) (tid : SeLe4n.ThreadId)
    (h : st.objects.invExt) : (releaseRemoveThread st tid).objects.invExt := by
  rcases releaseRemoveThread_cases st tid with e | ⟨s, _, e⟩ <;> rw [e]
  · exact h
  · exact SchedContextOps.purgeReplenishment_objects_invExt st s h

end SeLe4n.Kernel.Lifecycle.Suspend
