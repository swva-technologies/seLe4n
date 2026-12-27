-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.NotificationInvariant
import SeLe4n.Kernel.IPC.Operations.NotificationBind

/-!
# WS-SM SM6.B — Bound-notification delivery across cores

`notificationSignalBoundOnCore` is the cross-core canonical notification signal:
when a notification with a `BlockedOnReceive` bound TCB and no waiters is
signalled, the badge is delivered directly to the bound TCB — dequeued from its
endpoint, woken on its *home* core via the SM5.C `wakeThread` (surfacing the
`.reschedule` SGI for a remote bound TCB) — otherwise it falls through to the
cross-core `notificationSignalOnCore`.

This module proves the bound-delivery semantics (path reductions + cross-core SGI
emission) and the IPC-invariant preservation of the bound-aware signal and the
bind / unbind operations.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- §1  The cross-core bound-aware signal transition
-- ============================================================================

/-- WS-SM SM6.B: the canonical cross-core notification signal.  On the
bound-delivery path the bound TCB is dequeued from its endpoint
(`endpointQueueRemoveStep`), delivered the badge, and woken cross-core
(`wakeThread`, surfacing the optional `.reschedule` SGI); otherwise the unchanged
cross-core `notificationSignalOnCore` runs. -/
@[inline] def notificationSignalBoundOnCore (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (executingCore : CoreId) (st : SystemState) :
    SystemState × Except KernelError (Option (CoreId × SgiKind)) :=
  match boundDeliveryTarget? st notificationId with
  | some (t, epId) =>
      match endpointQueueRemoveStep epId true t st with
      | .error e => (st, .error e)
      | .ok ((), st1) =>
          -- IPC de-threading D3 (Finding F-1): the bound TCB was
          -- `.blockedOnReceive`; a non-`Call` badge delivery clears its
          -- server-first `pendingReceiveReply` stash (no `Call` arrived).
          match storeTcbSignalBoundWoken st1 t badge with
          | .error e => (st, .error e)
          | .ok st2 =>
              ((wakeThread st2 t executingCore).1, .ok (wakeThread st2 t executingCore).2)
  | none => notificationSignalOnCore notificationId badge executingCore st

-- ============================================================================
-- §2  Path reductions
-- ============================================================================

/-- WS-SM SM6.B: the **fall-through** path — no bound-delivery target — is exactly
the cross-core `notificationSignalOnCore`.  (So every `notificationSignalOnCore`
theorem applies verbatim to the unbound / non-receiving case.) -/
theorem notificationSignalBoundOnCore_fallthrough_eq
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (hNone : boundDeliveryTarget? st notificationId = none) :
    notificationSignalBoundOnCore notificationId badge executingCore st
      = notificationSignalOnCore notificationId badge executingCore st := by
  unfold notificationSignalBoundOnCore; rw [hNone]

/-- WS-SM SM6.B: the **bound-delivery** path reduction — the badge is delivered to
the bound TCB, which is dequeued from its endpoint and woken cross-core; the
surfaced SGI is exactly the wake's. -/
theorem notificationSignalBoundOnCore_delivery_eq
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) (st1 st2 : SystemState)
    (hTarget : boundDeliveryTarget? st notificationId = some (t, epId))
    (hRemove : endpointQueueRemoveStep epId true t st = .ok ((), st1))
    (hStore : storeTcbSignalBoundWoken st1 t badge = .ok st2) :
    notificationSignalBoundOnCore notificationId badge executingCore st
      = ((wakeThread st2 t executingCore).1, .ok (wakeThread st2 t executingCore).2) := by
  unfold notificationSignalBoundOnCore
  rw [hTarget]; simp only [hRemove, hStore]

-- ============================================================================
-- §3  Cross-core SGI emission on bound delivery
-- ============================================================================

/-- WS-SM SM6.B: a bound delivery that wakes the bound TCB on a *remote* core
surfaces a `.reschedule` SGI to that core — the cross-core poke for the
directly-delivered notification. -/
theorem notificationSignalBoundOnCore_delivery_remote_wake
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (tTcb2 : TCB) (st1 st2 : SystemState)
    (hTarget : boundDeliveryTarget? st notificationId = some (t, epId))
    (hRemove : endpointQueueRemoveStep epId true t st = .ok ((), st1))
    (hStore : storeTcbSignalBoundWoken st1 t badge = .ok st2)
    (hTcb2 : st2.getTcb? t = some tTcb2)
    (hRemote : determineTargetCore st2 t ≠ executingCore) :
    (notificationSignalBoundOnCore notificationId badge executingCore st).2
      = .ok (some (determineTargetCore st2 t, SgiKind.reschedule)) := by
  rw [notificationSignalBoundOnCore_delivery_eq notificationId badge executingCore st t epId
        st1 st2 hTarget hRemove hStore]
  show Except.ok (wakeThread st2 t executingCore).2
      = Except.ok (some (determineTargetCore st2 t, SgiKind.reschedule))
  rw [wakeThread_emits_sgi_if_remote st2 t executingCore tTcb2 hTcb2 hRemote]

/-- WS-SM SM6.B: a bound delivery whose bound TCB is *local* surfaces no SGI. -/
theorem notificationSignalBoundOnCore_delivery_no_sgi_if_local
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) (st1 st2 : SystemState)
    (hTarget : boundDeliveryTarget? st notificationId = some (t, epId))
    (hRemove : endpointQueueRemoveStep epId true t st = .ok ((), st1))
    (hStore : storeTcbSignalBoundWoken st1 t badge = .ok st2)
    (hLocal : determineTargetCore st2 t = executingCore) :
    (notificationSignalBoundOnCore notificationId badge executingCore st).2 = .ok none := by
  rw [notificationSignalBoundOnCore_delivery_eq notificationId badge executingCore st t epId
        st1 st2 hTarget hRemove hStore]
  show Except.ok (wakeThread st2 t executingCore).2 = Except.ok none
  rw [wakeThread_no_sgi_if_local st2 t executingCore hLocal]

-- ============================================================================
-- §4  IPC-invariant preservation of the bound-aware signal
-- ============================================================================

/-- WS-SM SM6.B: the bound-aware cross-core signal preserves `objects.invExt`.
Fall-through reuses `notificationSignalOnCore_preserves_objects_invExt`; the
delivery path chains the (new) `endpointQueueRemoveStep` / TCB-store / wake invExt
frames. -/
theorem notificationSignalBoundOnCore_preserves_objects_invExt
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (hObjInv : st.objects.invExt) :
    (notificationSignalBoundOnCore notificationId badge executingCore st).1.objects.invExt := by
  unfold notificationSignalBoundOnCore
  cases hTarget : boundDeliveryTarget? st notificationId with
  | none =>
    simp only
    exact notificationSignalOnCore_preserves_objects_invExt notificationId badge executingCore st hObjInv
  | some pair =>
    obtain ⟨t, epId⟩ := pair
    simp only
    cases hRemove : endpointQueueRemoveStep epId true t st with
    | error e => simp only; exact hObjInv
    | ok p =>
      simp only
      have hInv1 := endpointQueueRemoveStep_preserves_objects_invExt st p.2 epId true t hObjInv hRemove
      cases hStore : storeTcbSignalBoundWoken p.2 t badge with
      | error e => simp only; exact hObjInv
      | ok st2 =>
        simp only
        have hInv2 := storeTcbSignalBoundWoken_preserves_objects_invExt p.2 st2 t _ hInv1 hStore
        show (wakeThread st2 t executingCore).1.objects.invExt
        exact wakeThread_preserves_objects_invExt st2 t executingCore hInv2

/-- WS-SM SM6.B: the bound-aware cross-core signal preserves the `ipcInvariant`
notification well-formedness.  Delivery path: `endpointQueueRemoveStep` preserves
it (queue links only), the TCB store does not write a notification, and the wake
is invisible off run-queue links on the just-`.ready` bound TCB. -/
theorem notificationSignalBoundOnCore_preserves_ipcInvariant
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (hInv : ipcInvariant st) (hObjInv : st.objects.invExt) :
    ipcInvariant (notificationSignalBoundOnCore notificationId badge executingCore st).1 := by
  unfold notificationSignalBoundOnCore
  cases hTarget : boundDeliveryTarget? st notificationId with
  | none =>
    simp only
    exact notificationSignalOnCore_preserves_ipcInvariant notificationId badge executingCore st hInv hObjInv
  | some pair =>
    obtain ⟨t, epId⟩ := pair
    simp only
    cases hRemove : endpointQueueRemoveStep epId true t st with
    | error e => simp only; exact hInv
    | ok p =>
      simp only
      have hInv1 := endpointQueueRemoveStep_preserves_ipcInvariant st p.2 epId true t hInv hObjInv hRemove
      have hObj1 := endpointQueueRemoveStep_preserves_objects_invExt st p.2 epId true t hObjInv hRemove
      cases hStore : storeTcbSignalBoundWoken p.2 t badge with
      | error e => simp only; exact hInv
      | ok st2 =>
        simp only
        have hInv2 := storeTcbSignalBoundWoken_preserves_ipcInvariant p.2 st2 t _ hInv1 hObj1 hStore
        have hObj2 := storeTcbSignalBoundWoken_preserves_objects_invExt p.2 st2 t _ hObj1 hStore
        obtain ⟨tr, hTrGet, hTrReady⟩ :=
          storeTcbSignalBoundWoken_getTcb?_ipcState p.2 st2 t _ hObj1 hStore
        show ipcInvariant (wakeThread st2 t executingCore).1
        exact fun oid ntfn' h => hInv2 oid ntfn'
          ((wakeThread_objectsAgreeOffRunLinks_of_ready st2 t executingCore tr hTrGet hTrReady
            hObj2).get_notification_iff.mp h)

open SeLe4n.Model.SystemState in
/-- **WS-RR RR7.22 (residual), WS-WQ**: the bound-aware cross-core signal
preserves the whole IPC bundle.

The bound delivery is `remove; receive-complete; wake`.  The removal is a ring
write, which keeps every conjunct (`EndpointRingWrite.ipcInvariantFull`); the
receive-completing store keeps them for a thread with no timeout budget that is
not blocked on a reply (the delivered thread is blocked receiving); and the wake
of an already-`.ready` thread is object-lookup-invisible.  Every hypothesis is
the fall-through path's. -/
theorem notificationSignalBoundOnCore_preserves_ipcInvariantFull
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt)
    (hNWC : waitRingsConsistent st)
    (hAllBudgetsNone : allTimeoutBudgetsNone st) :
    ipcInvariantFull (notificationSignalBoundOnCore notificationId badge executingCore st).1 := by
  unfold notificationSignalBoundOnCore
  cases hTarget : boundDeliveryTarget? st notificationId with
  | none =>
    simp only
    exact notificationSignalOnCore_preserves_ipcInvariantFull notificationId badge executingCore
      st hInv hObjInv hNWC hAllBudgetsNone
  | some pair =>
    obtain ⟨t, epId⟩ := pair
    simp only
    cases hRemove : endpointQueueRemoveStep epId true t st with
    | error e => simp only; exact hInv
    | ok p =>
      simp only
      obtain ⟨tcb0, hTcb0, hState0⟩ := boundDeliveryTarget?_some st notificationId t epId hTarget
      have hW := endpointQueueRemoveStep_ringWrite hRemove
      have hObj1 := (hW.objects hObjInv).1
      have hFull1 := hW.ipcInvariantFull hObjInv hInv
      have hNoBudget1 : ∀ (tcb : TCB), p.2.objects[t.toObjId]? = some (.tcb tcb) →
          tcb.timeoutBudget = none := by
        intro tcb hTcb
        obtain ⟨t0, h0, e⟩ := hW.tcb_field_backward hObjInv TCB.timeoutBudget
          (fun _ _ ⟨_, _, _, _, e⟩ => by subst e; rfl) hTcb
        exact e ▸ hAllBudgetsNone t t0 h0
      have hNotReply1 : ∀ (tcb : TCB), p.2.objects[t.toObjId]? = some (.tcb tcb) →
          ∀ ep, tcb.ipcState ≠ .blockedOnReply ep := by
        intro tcb hTcb ep hEq
        obtain ⟨t0, h0, e⟩ := hW.tcb_field_backward hObjInv TCB.ipcState
          (fun _ _ ⟨_, _, _, _, e⟩ => by subst e; rfl) hTcb
        rw [(getTcb?_eq_some_iff st t tcb0).mp hTcb0] at h0
        cases h0
        rw [← e, hState0] at hEq
        cases hEq
      cases hStore : storeTcbSignalBoundWoken p.2 t badge with
      | error e => simp only; exact hInv
      | ok st2 =>
        simp only
        have hFull2 : ipcInvariantFull st2 :=
          storeTcbSignalBoundWoken_preserves_ipcInvariantFull p.2 st2 t _ hObj1 hNoBudget1
            hNotReply1 hFull1 hStore
        have hObj2 := storeTcbSignalBoundWoken_preserves_objects_invExt p.2 st2 t _ hObj1 hStore
        obtain ⟨tr, hTrGet, hTrReady⟩ :=
          storeTcbSignalBoundWoken_getTcb?_ipcState p.2 st2 t _ hObj1 hStore
        show ipcInvariantFull (wakeThread st2 t executingCore).1
        exact ipcInvariantFull_of_objectsAgreeOffRunLinks
          (wakeThread_objectsAgreeOffRunLinks_of_ready st2 t executingCore tr hTrGet hTrReady hObj2)
          hFull2

open SeLe4n.Model.SystemState in
/-- **WS-RR RR7.22 (residual)** flagship: the bound-aware cross-core signal
preserves **every core's** view of the IPC invariant bundle — the whole-bundle
theorem above through `ipcInvariantFull_perCore_of_full`, with core `c`'s
passive slice riding the frame.  No idle-core assumption. -/
theorem notificationSignalBoundOnCore_preserves_ipcInvariantFull_perCore
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState)
    (hInv : ipcInvariantFull_smp st)
    (hObjInv : st.objects.invExt)
    (hNWC : waitRingsConsistent st)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (c : CoreId) :
    ipcInvariantFull_perCore
      (notificationSignalBoundOnCore notificationId badge executingCore st).1 c :=
  ipcInvariantFull_perCore_of_full
    (notificationSignalBoundOnCore_preserves_ipcInvariantFull notificationId badge executingCore
      st (ipcInvariantFull_of_smp hInv) hObjInv hNWC hAllBudgetsNone)

-- ============================================================================
-- §5  Bind / unbind invariant preservation
-- ============================================================================

/-- Storing a **TCB** preserves `ipcInvariant` — the write touches only
`tcbId.toObjId`, which post-store holds a `.tcb` (never a `.notification`), so
every notification lookup is unchanged. -/
theorem storeObject_tcb_preserves_ipcInvariant
    (st st' : SystemState) (tcbId : SeLe4n.ThreadId) (newTcb : TCB)
    (hInv : ipcInvariant st) (hObjInv : st.objects.invExt)
    (hStore : storeObject tcbId.toObjId (.tcb newTcb) st = .ok ((), st')) :
    ipcInvariant st' := by
  intro oid ntfn hObj
  by_cases hNe : oid = tcbId.toObjId
  · rw [hNe, storeObject_objects_eq st st' tcbId.toObjId (.tcb newTcb) hObjInv hStore] at hObj
    simp at hObj
  · exact hInv oid ntfn (by rwa [storeObject_objects_ne st st' tcbId.toObjId oid _ hNe hObjInv hStore] at hObj)

/-- WS-SM SM6.B: `bindNotification` preserves `objects.invExt` (two `storeObject`
steps). -/
theorem bindNotification_preserves_objects_invExt
    (notificationId : SeLe4n.ObjId) (tcbId : SeLe4n.ThreadId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : bindNotification notificationId tcbId st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold bindNotification at hStep
  cases hObjN : st.getNotification? notificationId with
  | none => simp only [hObjN] at hStep; split at hStep <;> simp at hStep
  | some ntfn =>
    simp only [hObjN] at hStep
    cases hLk : lookupTcb st tcbId with
    | none => simp [hLk] at hStep
    | some tcb =>
      simp only [hLk] at hStep; revert hStep
      split
      · simp
      · cases hS1 : storeObject notificationId _ st with
        | error e => simp
        | ok p1 =>
          simp only []
          have hInv1 := storeObject_preserves_objects_invExt' st notificationId _ p1 hObjInv hS1
          cases hS2 : storeObject tcbId.toObjId _ p1.2 with
          | error e => simp
          | ok p2 =>
            simp only [Except.ok.injEq, Prod.mk.injEq]
            intro ⟨_, hEq⟩; subst hEq
            exact storeObject_preserves_objects_invExt' p1.2 tcbId.toObjId _ p2 hInv1 hS2

/-- WS-SM SM6.B: `bindNotification` preserves `ipcInvariant` — the notification
write changes only `boundTCB` (not the queue/badge `notificationQueueWellFormed`
reads), and the TCB write touches no notification. -/
theorem bindNotification_preserves_ipcInvariant
    (notificationId : SeLe4n.ObjId) (tcbId : SeLe4n.ThreadId) (st st' : SystemState)
    (hInv : ipcInvariant st) (hObjInv : st.objects.invExt)
    (hStep : bindNotification notificationId tcbId st = .ok ((), st')) :
    ipcInvariant st' := by
  unfold bindNotification at hStep
  cases hObjN : st.getNotification? notificationId with
  | none => simp only [hObjN] at hStep; split at hStep <;> simp at hStep
  | some ntfn =>
    simp only [hObjN] at hStep
    have hObjRaw : st.objects[notificationId]? = some (.notification ntfn) :=
      (SystemState.getNotification?_eq_some_iff st notificationId ntfn).mp hObjN
    cases hLk : lookupTcb st tcbId with
    | none => simp [hLk] at hStep
    | some tcb =>
      simp only [hLk] at hStep; revert hStep
      split
      · simp
      · cases hS1 : storeObject notificationId _ st with
        | error e => simp
        | ok p1 =>
          simp only []
          have hInv1 : ipcInvariant p1.2 :=
            storeObject_notification_preserves_ipcInvariant st p1.2 notificationId _ hInv hObjInv hS1
              (hInv notificationId ntfn hObjRaw)
          have hObjInv1 := storeObject_preserves_objects_invExt' st notificationId _ p1 hObjInv hS1
          cases hS2 : storeObject tcbId.toObjId _ p1.2 with
          | error e => simp
          | ok p2 =>
            simp only [Except.ok.injEq, Prod.mk.injEq]
            intro ⟨_, hEq⟩; subst hEq
            exact storeObject_tcb_preserves_ipcInvariant p1.2 p2.2 tcbId _ hInv1 hObjInv1 hS2

/-- WS-SM SM6.B: `unbindNotification` preserves `objects.invExt`. -/
theorem unbindNotification_preserves_objects_invExt
    (tcbId : SeLe4n.ThreadId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : unbindNotification tcbId st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold unbindNotification at hStep
  cases hLk : lookupTcb st tcbId with
  | none => simp [hLk] at hStep
  | some tcb =>
    simp only [hLk] at hStep
    cases hBound : tcb.boundNotification with
    | none => simp [hBound] at hStep
    | some notificationId =>
      simp only [hBound] at hStep; revert hStep
      cases hS1 : storeObject tcbId.toObjId _ st with
      | error e => simp
      | ok p1 =>
        simp only []
        have hInv1 := storeObject_preserves_objects_invExt' st tcbId.toObjId _ p1 hObjInv hS1
        cases hObjN : p1.2.getNotification? notificationId with
        | none =>
          simp only [Except.ok.injEq, Prod.mk.injEq]
          intro ⟨_, hEq⟩; subst hEq; exact hInv1
        | some ntfn =>
          simp only []
          cases hS2 : storeObject notificationId _ p1.2 with
          | error e => simp
          | ok p2 =>
            simp only [Except.ok.injEq, Prod.mk.injEq]
            intro ⟨_, hEq⟩; subst hEq
            exact storeObject_preserves_objects_invExt' p1.2 notificationId _ p2 hInv1 hS2

/-- WS-SM SM6.B: `unbindNotification` preserves `ipcInvariant`. -/
theorem unbindNotification_preserves_ipcInvariant
    (tcbId : SeLe4n.ThreadId) (st st' : SystemState)
    (hInv : ipcInvariant st) (hObjInv : st.objects.invExt)
    (hStep : unbindNotification tcbId st = .ok ((), st')) :
    ipcInvariant st' := by
  unfold unbindNotification at hStep
  cases hLk : lookupTcb st tcbId with
  | none => simp [hLk] at hStep
  | some tcb =>
    simp only [hLk] at hStep
    cases hBound : tcb.boundNotification with
    | none => simp [hBound] at hStep
    | some notificationId =>
      simp only [hBound] at hStep; revert hStep
      cases hS1 : storeObject tcbId.toObjId _ st with
      | error e => simp
      | ok p1 =>
        simp only []
        have hInv1 : ipcInvariant p1.2 := storeObject_tcb_preserves_ipcInvariant st p1.2 tcbId _ hInv hObjInv hS1
        have hObjInv1 := storeObject_preserves_objects_invExt' st tcbId.toObjId _ p1 hObjInv hS1
        cases hObjN : p1.2.getNotification? notificationId with
        | none =>
          simp only [Except.ok.injEq, Prod.mk.injEq]
          intro ⟨_, hEq⟩; subst hEq; exact hInv1
        | some ntfn =>
          simp only []
          have hObjRaw : p1.2.objects[notificationId]? = some (.notification ntfn) :=
            (SystemState.getNotification?_eq_some_iff p1.2 notificationId ntfn).mp hObjN
          cases hS2 : storeObject notificationId _ p1.2 with
          | error e => simp
          | ok p2 =>
            simp only [Except.ok.injEq, Prod.mk.injEq]
            intro ⟨_, hEq⟩; subst hEq
            exact storeObject_notification_preserves_ipcInvariant p1.2 p2.2 notificationId _ hInv1 hObjInv1 hS2
              (hInv1 notificationId ntfn hObjRaw)

-- ============================================================================
-- §6  Bound-delivery lock-set coverage (PR #822 review)
--
-- The canonical state-resolved footprint `lockSet_notificationSignalOnCore`
-- (`CrossCore/NotificationSignal`) is now **bound-aware**: on the bound-delivery
-- path (`boundDeliveryTarget? = some (boundTcb, ep)`) it sets the canonical
-- footprint's `boundEndpoint` / `boundTcb` optionals, so the live bound signal's
-- endpoint-dequeue + bound-TCB writes fall inside the acquired 2PL set.  The separate
-- `lockSet_notificationSignalBoundOnCore` that previously carried this — a
-- proven-but-unwired footprint the live path never selected — has been removed as
-- redundant; these state-resolved coverage witnesses delegate to the parametric
-- `lockSet_notificationSignal_bound_{tcb,endpoint}_write_mem`.
-- ============================================================================

/-- WS-SM SM6.B / PR #822 review (coverage): on the bound-delivery path the **bound-TCB
write lock** is a declared member of the canonical signal footprint — the lock under
which the badge + `.ready` write to the dequeued bound TCB happens. -/
theorem lockSet_notificationSignalOnCore_bound_tcb_write_mem
    (st : SystemState) (notificationId : SeLe4n.ObjId) (signaller : SeLe4n.ThreadId)
    (cnodeRootObjId : SeLe4n.ObjId) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (hTarget : boundDeliveryTarget? st notificationId = some (t, epId)) :
    (tcbLock t, AccessMode.write) ∈
      (lockSet_notificationSignalOnCore st notificationId signaller cnodeRootObjId).pairs := by
  unfold lockSet_notificationSignalOnCore
  rw [hTarget]
  exact lockSet_notificationSignal_bound_tcb_write_mem signaller cnodeRootObjId notificationId
    (notificationSignalWaiter? st notificationId) (some epId) t
    (notificationSignalBoundRing st notificationId)

/-- WS-SM SM6.B / PR #822 review (coverage): on the bound-delivery path the **endpoint
write lock** is a declared member of the canonical signal footprint — the lock under
which the bound TCB is dequeued from its endpoint (`endpointQueueRemoveStep`). -/
theorem lockSet_notificationSignalOnCore_bound_endpoint_write_mem
    (st : SystemState) (notificationId : SeLe4n.ObjId) (signaller : SeLe4n.ThreadId)
    (cnodeRootObjId : SeLe4n.ObjId) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (hTarget : boundDeliveryTarget? st notificationId = some (t, epId)) :
    (endpointLock epId, AccessMode.write) ∈
      (lockSet_notificationSignalOnCore st notificationId signaller cnodeRootObjId).pairs := by
  unfold lockSet_notificationSignalOnCore
  rw [hTarget]
  exact lockSet_notificationSignal_bound_endpoint_write_mem signaller cnodeRootObjId notificationId
    (notificationSignalWaiter? st notificationId) epId t
    (notificationSignalBoundRing st notificationId)

/-- **WS-RR RR8.12 (frame)**: the bound-aware signal — the transition the live
`.notificationSignal` arm runs — touches **no** core's replenish queue.

The obligation `schedLockSet_notificationSignalBoundOnCore` owes for declaring an
empty replenish segment.  The bound-delivery path is an endpoint dequeue and a
badge store (both whole-scheduler frames) followed by a wake (a run-queue insert);
the fall-through path *is* `notificationSignalOnCore`, whose own frame applies. -/
theorem notificationSignalBoundOnCore_replenishQueueOnCore (nid : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (ec : CoreId) (st : SystemState) (c : CoreId) :
    (notificationSignalBoundOnCore nid badge ec st).1.scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  unfold notificationSignalBoundOnCore
  cases hTarget : boundDeliveryTarget? st nid with
  | none =>
    simp only []
    exact notificationSignalOnCore_replenishQueueOnCore nid badge ec st c
  | some pair =>
    obtain ⟨t, epId⟩ := pair
    simp only []
    cases hRemove : endpointQueueRemoveStep epId true t st with
    | error e => rfl
    | ok u =>
      obtain ⟨_, st1⟩ := u
      simp only []
      cases hRecv : storeTcbSignalBoundWoken st1 t badge with
      | error e => rfl
      | ok st2 =>
        simp only []
        rw [wakeThread_replenishQueueOnCore,
          storeTcbSignalBoundWoken_scheduler_eq st1 st2 _ _ hRecv,
          endpointQueueRemoveStep_scheduler_eq st st1 epId true t hRemove]

/-- WS-SM SM8.B.2, relocated to production at **WS-RR RR8.12**: **the cores a
bound-aware cross-core signal may write** — the bound TCB's home core when the
badge is delivered directly, otherwise the plain signal's set.

`boundDeliveryTarget?` is the transition's own pre-state resolution, so the
declared set and the transition name the same TCB.  It is also the resolver
`lockSet_notificationSignalOnCore` keys its endpoint and bound-TCB members on, so
the object-domain footprint, the scheduler-domain footprint and the write set all
branch on one fact.

Relocated for the reason `notificationSignalWriteSet`'s docstring gives: the
scheduler-domain footprint below is production and the staged
`InformationFlow/NonInterferenceCrossCore.lean` is not reachable from it. -/
noncomputable def notificationSignalBoundWriteSet (st : SystemState) (notificationId : SeLe4n.ObjId) :
    List CoreId :=
  match boundDeliveryTarget? st notificationId with
  | some (t, _) => [determineTargetCore st t]
  | none => notificationSignalWriteSet st notificationId

/-- **The thread a signal wakes**, read on the state the signal is handed: the
bound thread blocked on a receive, for an idle notification
(`boundDeliveryTarget?`), else the head of the notification's wait queue; none
when the signal accumulates its word. -/
@[inline] def signalWokenThread? (st : SystemState) (n : SeLe4n.ObjId) : Option SeLe4n.ThreadId :=
  match boundDeliveryTarget? st n with
  | some (t, _) => some t
  | none => (st.getNotification? n).bind (·.waitHead)

/-- **The cores seL4's `sendSignal` donation writes**, read on the state the
signal is handed: the woken thread's home core where seL4's guard holds
(`signalDonationCores`), none where the signal wakes nothing or the guard fails.
The wake moves none of the links the guard reads nor the woken thread's home
core (`notificationSignalBoundOnCore_signalDonationCores_eq`), so the entry state
names the donation's cores exactly. -/
noncomputable def signalWakeDonationCores (st : SystemState) (n : SeLe4n.ObjId) : List CoreId :=
  match signalWokenThread? st n with
  | some t => signalDonationCores st n t
  | none => []

/-- **The cores seL4's `sendSignal` writes**: the wake's
(`notificationSignalBoundWriteSet`) and the donation's to the thread it woke
(`signalWakeDonationCores`), both read on the state the signal is handed.  The
write set of the live `.notificationSignal` arm and of the declassifying
signal's dispatch. -/
noncomputable def sendSignalWriteSet (st : SystemState) (n : SeLe4n.ObjId) : List CoreId :=
  notificationSignalBoundWriteSet st n ++ signalWakeDonationCores st n

/-- **The context seL4's `sendSignal` donation writes**, read on the state the
signal is handed: the notification's context where seL4's guard holds for the
thread the signal wakes (`signalDonationContext?`), none otherwise.  Exact, as
the cores are (`notificationSignalBoundOnCore_signalDonationContext?_eq`). -/
noncomputable def signalWakeDonationContext? (st : SystemState) (n : SeLe4n.ObjId) :
    Option SeLe4n.SchedContextId :=
  (signalWokenThread? st n).bind (signalDonationContext? st n)

/-- **WS-RR RR8.12**: the scheduler-domain footprint of the **live**
`.notificationSignal` arm.

`API.dispatchWithCapChecked` routes `.notificationSignal` through
`notificationSignalBoundCrossCoreDispatch{,Checked}`, hence through
`notificationSignalBoundOnCore` — so this, not
`schedLockSet_notificationSignalOnCore`, is the footprint the syscall seam must
acquire.  Both exist because the bare signal is a transition in its own right and
the two genuinely differ: on the bound-delivery path the woken thread is the
*bound* TCB, whose home core the plain signal's set does not name.

Defined over `notificationSignalBoundWriteSet`, so the footprint and
`notificationSignalBoundOnCore_confinedToCores` cannot name different cores.
seL4's `sendSignal` then donates the notification's context to the woken thread
(`sendSignalOnCore`), which writes that thread's home core's run and replenish
queues exactly when seL4's guard holds: `signalWakeDonationCores`, read on the
entry state, joins both segments. -/
noncomputable def schedLockSet_notificationSignalBoundOnCore (st : SystemState)
    (notificationId : SeLe4n.ObjId) : List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores
    (notificationSignalBoundWriteSet st notificationId ++ signalWakeDonationCores st notificationId)
    (signalWakeDonationCores st notificationId)

/-- **WS-RR RR8.12**: on the bound-delivery path the footprint names the bound
TCB's home core — the one `wakeThread` writes under.

The relation the live arm needs, and the one a footprint keyed on the *plain*
signal's waiter set would fail: the bound path requires an empty waiter list, so
`notificationSignalWriteSet` is `[]` there and the plain footprint would name no
run queue at all. -/
theorem schedLockSet_notificationSignalBoundOnCore_contains_bound_runQueue_write
    (st : SystemState) (notificationId : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (hTarget : boundDeliveryTarget? st notificationId = some (t, epId)) :
    (LockKey.runQueue (determineTargetCore st t), Concurrency.AccessMode.write)
      ∈ schedLockSet_notificationSignalBoundOnCore st notificationId := by
  refine (mem_schedFootprintOfCores_runQueue_iff _ _ _).mpr (List.mem_append_left _ ?_)
  unfold notificationSignalBoundWriteSet
  rw [hTarget]
  simp

end SeLe4n.Kernel
