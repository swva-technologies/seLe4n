-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Invariant.CancellationNotificationShape
import SeLe4n.Kernel.IPC.Invariant.TimeoutAbortPreservation

/-!
# The IPC teardown's placement frame

The cancellation teardown (`Lifecycle.Suspend.cancelIpcBlocking`) rewrites
TCBs, but never a thread's placement fields (`TCB.placement`: its affinity and
its run-queue links).  Stated per step and then for the whole teardown, below
the cross-core cancellation module, because that module resolves the victim's
placement on the post-teardown state and the run-queue membership it reads
lives in those links (WS-ZA ZA4.5).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId)

/-- WS-RR RR8.11: the restore rewrites the victim's own TCB and writes nothing
where no TCB was. -/
private theorem restoreToReadyStaging_placement_frame (st : SystemState)
    (tid : SeLe4n.ThreadId) (restart : Bool)
    (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((Lifecycle.Suspend.restoreToReadyStaging st tid restart).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement := by
  cases hT : st.getTcb? tid with
  | none =>
    rw [Lifecycle.Suspend.restoreToReadyStaging_eq_self_of_getTcb?_none st tid restart hT]
  | some tcb =>
    by_cases hk : x = tid
    · subst hk
      have hPost : (Lifecycle.Suspend.restoreToReadyStaging st x restart).getTcb? x
          = some (restoredTcb tcb restart) := by
        rw [restoreToReadyStaging_eq]
        simp only [hT]
        exact (SystemState.getTcb?_eq_some_iff _ x _).mpr
          (ObjectStore.getElem?_insert_self st.objects x.toObjId _ hInv)
      rw [hPost, hT]
      cases restart with
      | false => simp [restoredTcb, TCB.placement, TCB.runPrevCode, TCB.runNextCode, TCB.waitPrevCode, TCB.waitNextCode]
      | true => simp [restoredTcb, TCB.restoredToRestart, TCB.placement, TCB.runPrevCode, TCB.runNextCode, TCB.waitPrevCode, TCB.waitNextCode]
    · have hPost : (Lifecycle.Suspend.restoreToReadyStaging st tid restart).getTcb? x
          = st.getTcb? x := by
        unfold SystemState.getTcb?
        rw [restoreToReadyStaging_objects_ne st tid restart x.toObjId hInv
          (fun hc => hk (SeLe4n.ThreadId.toObjId_injective x tid hc))]
      rw [hPost]

/-- WS-RR RR8.11, WS-WQ: the guarded endpoint-queue removal rewrites ring links
only, in **both** directions (`EndpointRingWrite.getTcb_map`): it materialises
no thread and drops none. -/
theorem endpointQueueRemove_map_frame {α : Type} (f : TCB → α)
    (hLinkFree : ∀ (t : TCB) np nn lp ln,
      f { t with
        waitPrevWord := np, waitNextWord := nn, runLeadPrevWord := lp, runLeadNextWord := ln } = f t)
    {endpointId : SeLe4n.ObjId}
    {isReceiveQ : Bool} {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') (x : SeLe4n.ThreadId) :
    (st'.getTcb? x).map f = (st.getTcb? x).map f :=
  (endpointQueueRemove_ringWrite h).getTcb_map hInv f
    (fun _ _ ⟨_, _, _, _, e⟩ => by subst e; exact (hLinkFree _ _ _ _ _).symm) x

/-- WS-WQ WQ3.3: **the guarded endpoint-queue removal leaves every queued thread
as it was** when the thread it removes waits on that endpoint: the removal
writes the waiter and its ring neighbours, all of which wait on the endpoint and
so are on no run queue (`waitRingsConsistent.unqueued`). -/
theorem endpointQueueRemove_queued_kept {endpointId : SeLe4n.ObjId}
    {isReceiveQ : Bool} {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hW : ∀ t, st.objects[tid.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = some endpointId)
    (h : endpointQueueRemove endpointId isReceiveQ tid st = .ok st')
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    st'.objects[k]? = st.objects[k]? := by
  unfold endpointQueueRemove at h
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    cases o with
    | endpoint ep =>
      simp only [] at h
      cases hL : lookupTcb st tid with
      | none => rw [hL] at h; cases h
      | some tcb =>
        rw [hL] at h
        simp only [] at h
        split at h
        · cases h
        next hG =>
        cases hS : storeObject endpointId _ st with
        | error e => rw [hS] at h; cases h
        | ok p =>
          obtain ⟨⟨⟩, st1⟩ := p
          rw [hS] at h
          cases h
          have hE : st.objects[endpointId]? = some (.endpoint ep) := by
            unfold SystemState.getObject? at hO; exact hO
          have hT := lookupTcb_some_objects st tid tcb hL
          have h1 : ∀ x, x ≠ endpointId → st1.objects[x]? = st.objects[x]? := fun x hx =>
            storeObject_objects_ne' st endpointId x _ ((), st1) hx hInv hS
          obtain ⟨q, hq⟩ := hRings.holderRing hE trivial
          have hH : ep.headCodeOf isReceiveQ = ep.waitHeadCode := by
            unfold Endpoint.headCodeOf at hG ⊢
            split
            · rfl
            · simp_all
          have hne : ∀ x ∈ q, WaitRing.keyOf x ≠ endpointId := fun x hx e => by
            obtain ⟨t, hT', _⟩ := (hq.2 x).mp hx
            rw [e, hE] at hT'; cases hT'
          have hk : k ≠ endpointId := fun e => by subst e; rw [hE] at hPre; cases hPre
          dsimp only
          rw [hH]
          by_cases h0 : k.word = 0
          · have hk0 : k = WaitRing.keyOf 0 := by cases k; cases h0; rfl
            subst hk0
            rw [WaitRing.removeLinks_get_zero, h1 _ hk]
          · have hy : k.word ∉ q := fun hm => by
              obtain ⟨t, hT', hb⟩ := (hq.2 _).mp hm
              have hT'' : st.objects[k]? = some (.tcb t) := hT'
              rw [hPre] at hT''; cases hT''
              have := hRings.unqueued (tid := SeLe4n.ThreadId.ofObjId k) hPre hb
              omega
            have hi := hq.1.view_congr (o' := st1.objects) fun x hx => h1 _ (hne x hx)
            have hl : ∀ x ∈ q, WaitRing.Live st1.objects x := fun x hx => by
              obtain ⟨hx0, t, ht⟩ := hq.live hx
              exact ⟨hx0, t, by rw [h1 _ (hne x hx)]; exact ht⟩
            have e := WaitRing.removeLinks_get_of_not_mem hi hl (hq.mem_of_waits hT (hW tcb hT))
              hy h0
            exact e.trans (h1 _ hk)
    | _ => cases h

/-- The timeout's abort keeps the table references: the splice's frame, then a
thread stored over the removed thread. -/
theorem abortPendingIpcOnEndpoint_tableReferenceFrame {epId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hA : abortPendingIpcOnEndpoint epId isReceiveQ tid st = .ok st') :
    SystemState.TableReferenceFrame st st' := by
  obtain ⟨st1, tcb1, hRem, hLook, hStore⟩ := abortPendingIpcOnEndpoint_shape hA
  have hInv1 := endpointQueueRemove_preserves_objects_invExt _ _ _ _ _ hInv hRem
  exact (endpointQueueRemove_tableReferenceFrame hInv hRem).trans
    (.storeObject hInv1 hStore
      (SystemState.TableReferenceFrame.tcb_over (lookupTcb_some_objects _ _ _ hLook)))

/-- WS-RR RR8.11: the reclaim moves no thread's home core — the pop rebinds
scheduling contexts (`returnDonatedSchedContext_getTcb?_placement_eq`). -/
private theorem returnDonationToCancelledCaller_placement_frame (st : SystemState)
    (v : SeLe4n.ThreadId) (tcbV : TCB) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((Lifecycle.Suspend.returnDonationToCancelledCaller st v tcbV).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimFrame
    (P := fun s => (s.getTcb? x).map TCB.placement = (st.getTcb? x).map TCB.placement)
    hInv rfl fun _ hF => hF.getTcb?_map_eq TCB.placement (fun _ _ _ => rfl) x

/-- WS-RR RR8.11: **the consume materialises no thread.**  The backward half the
tree lacked: its two stores are at keys their own lookups found occupied, so a TCB
the post-state holds had a TCB at the same key before. -/
private theorem consumeCallerReply_getTcb?_backward {st st' : SystemState}
    {caller : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} (hInv : st.objects.invExt)
    (hStep : SystemState.consumeCallerReply caller rid st = .ok ((), st'))
    (x : SeLe4n.ThreadId) (t' : TCB) (hT' : st'.getTcb? x = some t') :
    ∃ t0, st.getTcb? x = some t0 := by
  unfold SystemState.consumeCallerReply at hStep
  cases hCons : SystemState.consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hInv1 := SystemState.consumeReply_preserves_objects_invExt st st1 rid hInv hCons
    have hMid : ∀ (y : SeLe4n.ThreadId) (t : TCB), st1.getTcb? y = some t → st.getTcb? y = some t := by
      intro y t hy
      unfold SystemState.consumeReply at hCons
      cases hG : st.getReply? rid with
      | none => rw [hG] at hCons; cases hCons; exact hy
      | some r0 =>
        rw [hG] at hCons
        by_cases hk : y.toObjId = rid.toObjId
        · exfalso
          have hPost : st1.objects[y.toObjId]? = some (.reply r0.consumed) := by
            rw [hk]; exact storeObject_objects_eq' st _ _ _ hInv hCons
          rw [(SystemState.getTcb?_eq_some_iff st1 y t).mp hy] at hPost
          exact absurd hPost (by simp)
        · refine (SystemState.getTcb?_eq_some_iff st y t).mpr ?_
          rw [← storeObject_objects_ne st st1 rid.toObjId y.toObjId _ hk hInv hCons]
          exact (SystemState.getTcb?_eq_some_iff st1 y t).mp hy
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep] at hT'
      exact ⟨t', hMid x t' hT'⟩
    | some tcb =>
      simp only [hT] at hStep
      by_cases hk : x.toObjId = caller.toObjId
      · refine ⟨tcb, hMid x tcb ?_⟩
        rw [show x = caller from SeLe4n.ThreadId.toObjId_injective x caller hk]
        exact hT
      · refine ⟨t', hMid x t' ?_⟩
        refine (SystemState.getTcb?_eq_some_iff st1 x t').mpr ?_
        rw [← storeObject_objects_ne st1 st' caller.toObjId x.toObjId _ hk hInv1 hStep]
        exact (SystemState.getTcb?_eq_some_iff st' x t').mp hT'

/-- WS-RR RR8.11: the reply-link teardown clears one TCB field and consumes one
Reply, so it frames every projection that ignores the reply link. -/
theorem consumeReplyLink_map_frame {α : Type} (f : TCB → α)
    (hf : ∀ t : TCB, f { t with replyObjectCode := 0 } = f t) (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((Lifecycle.Suspend.consumeReplyLink st tid tcb).getTcb? x).map f
      = (st.getTcb? x).map f := by
  unfold Lifecycle.Suspend.consumeReplyLink
  cases hR : tcb.replyObject with
  | none => rfl
  | some rid =>
    have hStep := SystemState.consumeCallerReply_eq_link st tid rid
    refine SystemState.map_tcbField_eq_of_refines f (fun t0 hT0 => ?_)
      (fun t' hT' => consumeCallerReply_getTcb?_backward hInv hStep x t' hT')
    by_cases hk : x.toObjId = tid.toObjId
    · refine ⟨{ t0 with replyObjectCode := 0 }, ?_, hf t0⟩
      refine (SystemState.getTcb?_eq_some_iff _ x _).mpr ?_
      rw [hk]
      exact SystemState.consumeCallerReply_tcb_caller st _ tid rid hInv hStep t0
        (by rw [← hk]; exact (SystemState.getTcb?_eq_some_iff st x t0).mp hT0)
    · exact ⟨t0, (SystemState.getTcb?_eq_some_iff _ x t0).mpr
        (SystemState.consumeCallerReply_tcb_other st _ tid rid hInv hStep x.toObjId t0 hk
          ((SystemState.getTcb?_eq_some_iff st x t0).mp hT0)), rfl⟩

/-- The reply-link teardown writes no thread's TCB but its own: every other
thread reads the TCB it read before, its reply link included. -/
theorem consumeReplyLink_getTcb?_ne (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) (hx : x ≠ tid) :
    (Lifecycle.Suspend.consumeReplyLink st tid tcb).getTcb? x = st.getTcb? x := by
  unfold Lifecycle.Suspend.consumeReplyLink
  cases hR : tcb.replyObject with
  | none => rfl
  | some rid =>
    have hStep := SystemState.consumeCallerReply_eq_link st tid rid
    have hk : x.toObjId ≠ tid.toObjId := fun e => hx (SeLe4n.ThreadId.toObjId_injective _ _ e)
    have e := SystemState.map_tcbField_eq_of_refines id (x := x)
      (fun t0 hT0 => ⟨t0, (SystemState.getTcb?_eq_some_iff _ x t0).mpr
        (SystemState.consumeCallerReply_tcb_other st _ tid rid hInv hStep x.toObjId t0 hk
          ((SystemState.getTcb?_eq_some_iff st x t0).mp hT0)), rfl⟩)
      (fun t' hT' => consumeCallerReply_getTcb?_backward hInv hStep x t' hT')
    simpa using e

/-- **WS-ZA ZA4.6**: the reply arm's prefix — reclaim, splice, restore and the
reply-link teardown — leaves every thread's placement alone. -/
theorem cancelReplyPrefix_placement (st : SystemState) (v : SeLe4n.ThreadId)
    (tcbV : TCB) (restart : Bool)
    (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((Lifecycle.Suspend.consumeReplyLink
        (Lifecycle.Suspend.restoreToReadyStaging
          (cutThreadReplyFrameOut
            (Lifecycle.Suspend.returnDonationToCancelledCaller st v tcbV) tcbV) v restart)
        v tcbV).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement := by
  have hR := Lifecycle.Suspend.returnDonationToCancelledCaller_preserves_objects_invExt
    st v tcbV hInv
  have hS := cutThreadReplyFrameOut_preserves_objects_invExt
    (Lifecycle.Suspend.returnDonationToCancelledCaller st v tcbV) tcbV hR
  rw [consumeReplyLink_map_frame TCB.placement (fun _ => rfl) _ v tcbV
      (Lifecycle.Suspend.restoreToReadyStaging_invExt _ v _ hS) x,
    restoreToReadyStaging_placement_frame _ v _ hS x,
    cutThreadReplyFrameOut_getTcb?_eq _ tcbV hR x,
    returnDonationToCancelledCaller_placement_frame st v tcbV hInv x]

/-- WS-WQ WQ3.3: **the teardown's victim waits where its record says**: the
ring the passed record names is the one the stored thread waits on.  Every
caller passes the stored record (`cancelVictimWaits.of_getTcb`). -/
def cancelVictimWaits (st : SystemState) (v : SeLe4n.ThreadId) (tcbV : TCB) : Prop :=
  ∀ e, tcbV.ipcState.ringWait? = some e →
    ∃ t, st.objects[v.toObjId]? = some (.tcb t) ∧ t.ipcState.ringWait? = some e

theorem cancelVictimWaits.of_getTcb {st : SystemState} {v : SeLe4n.ThreadId} {tcbV : TCB}
    (hT : st.getTcb? v = some tcbV) : cancelVictimWaits st v tcbV :=
  fun _ h => ⟨tcbV, (SystemState.getTcb?_eq_some_iff st v tcbV).mp hT, h⟩

/-- **WS-RR RR8.11: the teardown moves no thread's home core.**  The composite of
the per-step frames above, stated in the `Option.map` form so its `none` case is
the statement that the teardown materialises no thread — which is what a reader of
`replenishQueueAffinityConsistentOnCore` needs, since a scheduling context's
`boundThread` is tied to no stored TCB by any invariant. -/
theorem cancelIpcBlocking_placement_frame (st : SystemState) (v : SeLe4n.ThreadId)
    (tcbV : TCB) (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hW : cancelVictimWaits st v tcbV) (x : SeLe4n.ThreadId) :
    ((Lifecycle.Suspend.cancelIpcBlocking st v tcbV).getTcb? x).map TCB.placement
      = (st.getTcb? x).map TCB.placement := by
  unfold Lifecycle.Suspend.cancelIpcBlocking Lifecycle.Suspend.restoreToReadyCancelled
  cases hIp : tcbV.ipcState with
  | ready => rfl
  | blockedOnSend e =>
    rw [(restoreToReadyStaging_placement_frame _ v _
        (removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv) x),
      removeFromBlockingEndpoint_placement_frame hInv hRings (hW e (by rw [hIp]; rfl)).choose_spec.1
        (hW e (by rw [hIp]; rfl)).choose_spec.2 x]
  | blockedOnReceive e =>
    rw [(restoreToReadyStaging_placement_frame _ v _
        (removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv) x),
      removeFromBlockingEndpoint_placement_frame hInv hRings (hW e (by rw [hIp]; rfl)).choose_spec.1
        (hW e (by rw [hIp]; rfl)).choose_spec.2 x]
  | blockedOnCall e =>
    rw [(restoreToReadyStaging_placement_frame _ v _
        (removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv) x),
      removeFromBlockingEndpoint_placement_frame hInv hRings (hW e (by rw [hIp]; rfl)).choose_spec.1
        (hW e (by rw [hIp]; rfl)).choose_spec.2 x]
  | blockedOnNotification _ =>
    rw [(restoreToReadyStaging_placement_frame _ v _
        (removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv) x),
      removeFromNotificationWaitQueue_placement_frame hInv hRings x]
  | blockedOnReply ep =>
    exact (cancelReplyPrefix_placement st v tcbV _ hInv x)

/-- WS-WQ WQ3.3: the teardown moves no thread's home or run-queue core, with no
ring invariant: a ring removal rewrites only the shared pair, which neither field
reads. -/
theorem cancelIpcBlocking_coreFields_frame (st : SystemState) (v : SeLe4n.ThreadId)
    (tcbV : TCB) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    ((Lifecycle.Suspend.cancelIpcBlocking st v tcbV).getTcb? x).map
        (fun t => (t.cpuAffinity, t.runCoreCode))
      = (st.getTcb? x).map (fun t => (t.cpuAffinity, t.runCoreCode)) := by
  have hOf : ∀ {o o' : Option TCB}, o.map TCB.placement = o'.map TCB.placement →
      o.map (fun t => (t.cpuAffinity, t.runCoreCode))
        = o'.map (fun t => (t.cpuAffinity, t.runCoreCode)) := fun {o o'} h => by
    cases o <;> cases o' <;> simp_all [TCB.placement]
  unfold Lifecycle.Suspend.cancelIpcBlocking Lifecycle.Suspend.restoreToReadyCancelled
  cases hIp : tcbV.ipcState with
  | ready => rfl
  | blockedOnSend e =>
    rw [hOf (restoreToReadyStaging_placement_frame _ v _
        (removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv) x)]
    exact (removeFromBlockingEndpoint_reach st v e hInv).tcbField_frame _ (fun _ _ _ _ _ => rfl) x
  | blockedOnReceive e =>
    rw [hOf (restoreToReadyStaging_placement_frame _ v _
        (removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv) x)]
    exact (removeFromBlockingEndpoint_reach st v e hInv).tcbField_frame _ (fun _ _ _ _ _ => rfl) x
  | blockedOnCall e =>
    rw [hOf (restoreToReadyStaging_placement_frame _ v _
        (removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv) x)]
    exact (removeFromBlockingEndpoint_reach st v e hInv).tcbField_frame _ (fun _ _ _ _ _ => rfl) x
  | blockedOnNotification _ =>
    rw [hOf (restoreToReadyStaging_placement_frame _ v _
        (removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv) x)]
    exact removeFromNotificationWaitQueue_tcbField_frame _ (fun _ _ _ _ _ => rfl) st v hInv x
  | blockedOnReply ep =>
    exact hOf (cancelReplyPrefix_placement st v tcbV _ hInv x)

/-- **WS-ZA ZA4.5**: the teardown moves no thread's run-queue core. -/
theorem cancelIpcBlocking_runCoresAgree (st : SystemState) (v : SeLe4n.ThreadId)
    (tcbV : TCB) (hInv : st.objects.invExt) :
    SystemState.RunCoresAgree (Lifecycle.Suspend.cancelIpcBlocking st v tcbV) st := fun y => by
  have h := cancelIpcBlocking_coreFields_frame st v tcbV hInv y
  revert h
  cases (Lifecycle.Suspend.cancelIpcBlocking st v tcbV).getTcb? y <;>
    cases st.getTcb? y <;> simp_all

/-- The restore makes its thread ready and leaves it active (a restarted thread
is `.Restart`, not `.Inactive`). -/
theorem restoreToReadyStaging_stateMono (st : SystemState) (tid : SeLe4n.ThreadId)
    (restart : Bool) (hInv : st.objects.invExt) :
    SystemState.StateMono st (Lifecycle.Suspend.restoreToReadyStaging st tid restart) := by
  unfold Lifecycle.Suspend.restoreToReadyStaging
  exact SystemState.StateMono.updateTcb hInv tid fun x =>
    ⟨fun _ => by cases restart <;> rfl,
      fun h => by
        cases restart with
        | false => exact h
        | true =>
          show TCB.Active x.restoredToRestart
          unfold TCB.Active at h ⊢
          simp [TCB.restoredToRestart, TCB.restartState, h],
      by cases restart <;> rfl⟩

/-- The reclaim's pop rebinds scheduling contexts and blocks no thread. -/
private theorem returnDonationToCancelledCaller_stateMono (st : SystemState)
    (v : SeLe4n.ThreadId) (tcbV : TCB) (hInv : st.objects.invExt) :
    SystemState.StateMono st (Lifecycle.Suspend.returnDonationToCancelledCaller st v tcbV) :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimFrame hInv
    (SystemState.StateMono.refl _) fun _ hF => SystemState.StateMono.of_stateFields
      (hF.getTcb?_map_eq (fun x => (x.ipcState, x.threadState, x.cpuAffinity)) (fun _ _ _ => rfl))

/-- **The teardown blocks and suspends no thread**: it readies the victim and,
on the reply arm, the donation holder, and otherwise patches queue links,
scheduling-context bindings and the reply link. -/
theorem cancelIpcBlocking_stateMono (st : SystemState) (v : SeLe4n.ThreadId)
    (tcbV : TCB) (hInv : st.objects.invExt) :
    SystemState.StateMono st (Lifecycle.Suspend.cancelIpcBlocking st v tcbV) := by
  have hQ : ∀ e, SystemState.StateMono st (removeFromBlockingEndpoint st v e) := fun e =>
    SystemState.StateMono.of_stateFields fun t =>
      (removeFromBlockingEndpoint_reach st v e hInv).tcbField_frame
        (fun x => (x.ipcState, x.threadState, x.cpuAffinity)) (fun _ _ _ _ _ => rfl) t
  unfold Lifecycle.Suspend.cancelIpcBlocking Lifecycle.Suspend.restoreToReadyCancelled
  cases hIp : tcbV.ipcState with
  | ready => exact SystemState.StateMono.refl _
  | blockedOnSend e | blockedOnReceive e | blockedOnCall e =>
    exact (hQ e).trans (restoreToReadyStaging_stateMono _ v _
      (removeFromBlockingEndpoint_preserves_objects_invExt st v e hInv))
  | blockedOnNotification _ =>
    exact (SystemState.StateMono.of_stateFields fun t =>
      removeFromNotificationWaitQueue_tcbField_frame (fun x => (x.ipcState, x.threadState, x.cpuAffinity))
        (fun _ _ _ _ _ => rfl) st v hInv t).trans
      (restoreToReadyStaging_stateMono _ v _
        (removeFromNotificationWaitQueue_preserves_objects_invExt st v hInv))
  | blockedOnReply ep =>
    have hR := Lifecycle.Suspend.returnDonationToCancelledCaller_preserves_objects_invExt
      st v tcbV hInv
    have hS := cutThreadReplyFrameOut_preserves_objects_invExt
      (Lifecycle.Suspend.returnDonationToCancelledCaller st v tcbV) tcbV hR
    exact (((returnDonationToCancelledCaller_stateMono st v tcbV hInv).trans
      (SystemState.StateMono.of_getTcb (cutThreadReplyFrameOut_getTcb?_eq _ tcbV hR))).trans
      (restoreToReadyStaging_stateMono _ v _ hS)).trans
      (SystemState.StateMono.of_stateFields fun t =>
        consumeReplyLink_map_frame (fun x => (x.ipcState, x.threadState, x.cpuAffinity)) (fun _ => rfl) _ v tcbV
          (Lifecycle.Suspend.restoreToReadyStaging_invExt _ v _ hS) t)

end SeLe4n.Kernel
