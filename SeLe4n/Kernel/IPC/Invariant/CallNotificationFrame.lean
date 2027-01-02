/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDispatch
import SeLe4n.Kernel.IPC.Operations.SchedulerLemmas
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake
import SeLe4n.Kernel.IPC.EndpointQueue.Transport
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTickCbsPreservation

/-!
# WS-SX SX69.2 — the Call creates no notification

The timeout fault the reply's tail sends (`replyTimeoutTail`) is a Call to the
answered thread's timeout handler.  A Call writes the endpoint, the threads it
meets and the reply object it links, never a notification: every notification
after it was there before (`endpointCallWithCapsOnCore_notificationsBack`),
which with its kind-preserving writes is what the reply-receive's signal
completion needs of the reply step.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model

/-- **Every notification after a step was one before**, with the same content. -/
def notificationsBack (st st' : SystemState) : Prop :=
  ∀ (k : SeLe4n.ObjId) (n : Notification),
    st'.objects[k]? = some (.notification n) → st.objects[k]? = some (.notification n)

namespace notificationsBack

theorem refl (st : SystemState) : notificationsBack st st := fun _ _ h => h

theorem trans {a b c : SystemState} (h1 : notificationsBack a b) (h2 : notificationsBack b c) :
    notificationsBack a c := fun k n h => h1 k n (h2 k n h)

theorem of_offRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st) :
    notificationsBack st st' := fun _ _ hn => h.get_notification_iff.mp hn

theorem updateTcb (st : SystemState) (t : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) : notificationsBack st (st.updateTcb t f) := fun k n hn => by
  by_cases hk : t.toObjId = k
  · subst hk
    cases hT : st.getTcb? t with
    | none => rw [SystemState.updateTcb_eq_self_of_none hT] at hn; exact hn
    | some x =>
      rw [SystemState.updateTcb_eq_of_some hT] at hn
      rw [ObjectStore.getElem?_insert_self st.objects _ _ hInv] at hn; cases hn
  · rw [SystemState.updateTcb_objects_ne _ _ _ _ hk hInv] at hn; exact hn

theorem mapTcbInPlace (st : SystemState) (t : SeLe4n.ThreadId) (g : TCB → TCB) :
    notificationsBack st (st.mapTcbInPlace t g) := fun k n hn => by
  rw [SystemState.objects_mapTcbInPlace] at hn
  split at hn
  · cases h : st.objects[k]? with
    | none => rw [h] at hn; cases hn
    | some o =>
      rw [h] at hn
      cases o <;> simp [KernelObject.mapTcb] at hn
      subst hn; rfl
  · exact hn

/-- A store of an object that is no notification. -/
theorem storeObject {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hInv : st.objects.invExt) (hS : SeLe4n.Model.storeObject id obj st = .ok ((), st'))
    (hN : ∀ n, obj ≠ .notification n) : notificationsBack st st' := fun k n hn => by
  by_cases hk : k = id
  · subst hk
    rw [storeObject_objects_eq st st' k obj hInv hS] at hn; cases hn; exact absurd rfl (hN n)
  · rw [storeObject_objects_ne st st' id k obj hk hInv hS] at hn; exact hn

/-- The server-first reply link writes the reply and two threads. -/
theorem linkServerStashedReply {st st' : SystemState} {c srv : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : SystemState.linkServerStashedReply c srv st = .ok ((), st')) :
    notificationsBack st st' := by
  replace h := SystemState.linkServerStashedReply_core h
  unfold SystemState.linkServerStashedReplyCore at h
  cases hStash : (st.getTcb? srv).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at h
  | some rid =>
    simp only [hStash] at h
    cases hLink : SystemState.linkCallerReply c rid st with
    | error e => simp [hLink] at h
    | ok p1 =>
      obtain ⟨⟨⟩, st1⟩ := p1
      simp only [hLink] at h
      have b1 : notificationsBack st st1 := by
        unfold SystemState.linkCallerReply at hLink
        cases hR : SystemState.linkReply rid c st with
        | error e => simp [hR] at hLink
        | ok p0 =>
          obtain ⟨⟨⟩, st0⟩ := p0
          simp only [hR] at hLink
          have b0 : notificationsBack st st0 := by
            unfold SystemState.linkReply at hR
            split at hR
            · split at hR
              · exact storeObject hInv hR (fun _ e => KernelObject.noConfusion e)
              · cases hR
            · cases hR
          have hI0 := SystemState.linkReply_preserves_objects_invExt st st0 rid c hInv hR
          split at hLink
          · cases hLink
          · split at hLink
            · exact b0.trans (storeObject hI0 hLink (fun _ e => KernelObject.noConfusion e))
            · cases hLink
      have hI1 := _root_.SeLe4n.Model.linkCallerReply_preserves_objects_invExt _ _ _ _ hInv hLink
      cases hT : st1.getTcb? srv with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact b1
      | some sTcb =>
        simp only [hT] at h
        exact b1.trans (storeObject hI1 h (fun _ e => KernelObject.noConfusion e))

/-- A wake of a thread that is ready writes its run links alone. -/
theorem wake (st : SystemState) (r : SeLe4n.ThreadId) (c : Concurrency.CoreId)
    (hInv : st.objects.invExt)
    (hR : ∀ x, st.objects[r.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    notificationsBack st (wakeThread st r c).1 := by
  cases hT : st.getTcb? r with
  | none =>
    rw [wakeThread_state_eq_enqueue]
    unfold enqueueRunnableOnCore
    rw [SystemState.getTcbWitnessed?_eq_none hT]
    exact refl _
  | some x =>
    exact of_offRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st r c x hT
      (hR x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)) hInv)

end notificationsBack

/-- **The cross-core Call creates no notification**: the endpoint's queue
operation, the IPC-state stores, the receiver's wake (it is ready by then), the
reply link, the caller's removal and its marks write endpoints, threads and a
reply alone. -/
theorem endpointCallOnCore_notificationsBack
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (ec : Concurrency.CoreId) (st : SystemState) (hObjInv : st.objects.invExt) :
    notificationsBack st (endpointCallOnCore endpointId caller payload ec st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact .refl st
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => exact .refl st
      | ok st' =>
        simp only
        have b1 : notificationsBack st st' := fun k n hn =>
          endpointQueueEnqueue_notification_backward _ _ _ _ _ k n hObjInv hEnq hn
        have h1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st'
          hObjInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
        | error e => exact .refl st
        | ok st'' =>
          simp only
          have b2 : notificationsBack st' st'' := fun k n hn =>
            storeTcbIpcStateAndMessage_notification_backward _ _ _ _ _ k n h1 hMsg hn
          exact ((b1.trans b2).trans
            (.of_offRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _))).trans
            (.mapTcbInPlace _ _ _)
    | some rHd =>
      simp only
      by_cases hLk : callRendezvousLinks st rHd payload = true
      rotate_left
      · rw [ite_eq_right hLk]
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => exact .refl st
        | ok pair =>
          obtain ⟨r, rt, st1⟩ := pair
          simp only
          have b1 : notificationsBack st st1 := fun k n hn =>
            endpointQueuePopHead_notification_backward _ _ _ _ _ k n hObjInv hPop hn
          have h1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1
            r _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete st1 r (some (sendPayloadMessage st caller payload)) with
          | error e => exact .refl st
          | ok st2 =>
            simp only
            rcases hCl : lookupTcb st caller with _ | _
            · exact .refl st
            simp only
            have b2 : notificationsBack st1 st2 := fun k n hn =>
              storeTcbReceiveComplete_notification_backward _ _ _ _ k n h1 hMsg hn
            have h2 := storeTcbReceiveComplete_preserves_objects_invExt _ st2 r _ h1 hMsg
            have b3 := notificationsBack.wake st2 r ec h2
              (fun x hx => storeTcbReceiveComplete_ipcState_eq _ _ _ _ h1 hMsg x hx)
            exact (((b1.trans b2).trans b3).trans
              (.of_offRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _))).trans
              (.updateTcb _ caller _ (removeRunnableOnCore_objects_invExt _ _ _
                (wakeThread_preserves_objects_invExt st2 r ec h2)))
      rw [ite_eq_left hLk]
      cases hPop : endpointQueuePopHead endpointId true st with
      | error e => exact .refl st
      | ok pair =>
        obtain ⟨r, rt, st1⟩ := pair
        simp only
        have b1 : notificationsBack st st1 := fun k n hn =>
          endpointQueuePopHead_notification_backward _ _ _ _ _ k n hObjInv hPop hn
        have h1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1
          r _ hObjInv hPop
        cases hMsg : storeTcbIpcStateAndMessage st1 r .ready (some (sendPayloadMessage st caller payload)) with
        | error e => exact .refl st
        | ok st2 =>
          simp only
          have b2 : notificationsBack st1 st2 := fun k n hn =>
            storeTcbIpcStateAndMessage_notification_backward _ _ _ _ _ k n h1 hMsg hn
          have h2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 r _ _ h1 hMsg
          have b3 := notificationsBack.wake st2 r ec h2
            (fun x hx => storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ h1 hMsg x hx)
          have hW := wakeThread_preserves_objects_invExt st2 r ec h2
          cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 r ec).1 caller
              (.blockedOnReply endpointId) none with
          | error e => exact .refl st
          | ok st4 =>
            simp only
            have b4 : notificationsBack _ st4 := fun k n hn =>
              storeTcbIpcStateAndMessage_notification_backward _ _ _ _ _ k n hW hCS hn
            have h4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              (wakeThread st2 r ec).1 st4 caller _ _ hW hCS
            cases hLink : SystemState.linkServerStashedReply caller r st4 with
            | error e => exact .refl st
            | ok pL =>
              obtain ⟨_, st5⟩ := pL
              simp only
              have b5 : notificationsBack st4 st5 := fun k n hn =>
                notificationsBack.linkServerStashedReply h4 hLink k n hn
              exact (((((b1.trans b2).trans b3).trans b4).trans b5).trans
                (.of_offRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)))

open SeLe4n.Kernel.Concurrency (CoreId)

/-! ### No context is written by the fault Call -/

/-- The receive-completing store writes one thread, no context. -/
theorem storeTcbReceiveComplete_getSchedContext? {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {msg : Option IpcMessage} (hInv : st.objects.invExt)
    (h : storeTcbReceiveComplete st tid msg = .ok st') (s : SchedContextId) :
    st'.getSchedContext? s = st.getSchedContext? s := by
  unfold storeTcbReceiveComplete at h
  obtain ⟨tcb, hL, hS⟩ := modifyTcb_ok_decompose h
  exact storeObject_tcb_getSchedContext?_eq st st' tid tcb _ s
    ((SystemState.getTcb?_eq_some_iff st tid tcb).mpr (lookupTcb_some_objects st tid tcb hL))
    hInv hS

/-- The server-first link stores a reply object and two threads, no context. -/
theorem linkServerStashedReply_getSchedContext? {st st' : SystemState}
    {caller server : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : SystemState.linkServerStashedReply caller server st = .ok ((), st'))
    (s : SchedContextId) : st'.getSchedContext? s = st.getSchedContext? s := by
  replace h := SystemState.linkServerStashedReply_core h
  unfold SystemState.linkServerStashedReplyCore at h
  split at h
  · cases h
  · rename_i rid _
    cases hL : SystemState.linkCallerReply caller rid st with
    | error e => rw [hL] at h; cases h
    | ok p =>
      obtain ⟨_, st1⟩ := p
      rw [hL] at h
      simp only at h
      have h1 := linkCallerReply_getSchedContext?_eq st st1 caller rid s hInv hL
      have hI1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hInv hL
      split at h
      · cases h; exact h1
      · rename_i sTcb hT
        exact (storeObject_tcb_getSchedContext?_eq st1 st' server sTcb _ s hT hI1 h).trans h1

/-- **The Call writes no scheduling context**: its stores are endpoints,
threads and reply objects, and its run-queue moves write run links. -/
theorem endpointCallOnCore_getSchedContext? (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (ec : CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (s : SchedContextId) :
    (endpointCallOnCore endpointId caller payload ec st).1.getSchedContext? s =
      st.getSchedContext? s := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> rfl
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => rfl
      | ok st1 =>
        simp only
        have h1 := endpointQueueEnqueue_getSchedContext?_eq endpointId false caller st st1 s hInv hEnq
        have hI1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
        | error e => rfl
        | ok st2 =>
          simp only
          have h2 := storeTcbIpcStateAndMessage_getSchedContext?_eq st1 st2 caller _ _ s hI1 hMsg
          rw [((recordSendCap_objectsAgreeOffRunLinks _ caller _ _ _).getSchedContext? s),
            ((removeRunnableOnCore_objectsAgreeOffRunLinks st2 caller ec).getSchedContext? s), h2, h1]
    | some rHd =>
      simp only
      split
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error e => rfl
        | ok pair =>
          obtain ⟨r, rt, st1⟩ := pair
          simp only
          have h1 := endpointQueuePopHead_getSchedContext?_eq endpointId true st st1 r rt s hInv hPop
          have hI1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1 r rt hInv hPop
          cases hMsg : storeTcbIpcStateAndMessage st1 r .ready
              (some (sendPayloadMessage st caller payload)) with
          | error e => rfl
          | ok st2 =>
            simp only
            have h2 := storeTcbIpcStateAndMessage_getSchedContext?_eq st1 st2 r _ _ s hI1 hMsg
            have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 r _ _ hI1 hMsg
            have hW : (wakeThread st2 r ec).1.getSchedContext? s = st2.getSchedContext? s :=
              enqueueRunnableOnCore_getSchedContext? st2 _ r hI2 s
            have hIW := wakeThread_preserves_objects_invExt st2 r ec hI2
            cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 r ec).1 caller
                (.blockedOnReply endpointId) none with
            | error e => rfl
            | ok st4 =>
              simp only
              have h4 := storeTcbIpcStateAndMessage_getSchedContext?_eq _ st4 caller _ _ s hIW hCS
              have hI4 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ st4 caller _ _ hIW hCS
              cases hLink : SystemState.linkServerStashedReply caller r st4 with
              | error e => rfl
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only
                rw [((removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller ec).getSchedContext? s),
                  linkServerStashedReply_getSchedContext? hI4 hLink, h4, hW, h2, h1]
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error e => rfl
        | ok pair =>
          obtain ⟨r, rt, st1⟩ := pair
          simp only
          have h1 := endpointQueuePopHead_getSchedContext?_eq endpointId true st st1 r rt s hInv hPop
          have hI1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1 r rt hInv hPop
          cases hMsg : storeTcbReceiveComplete st1 r (some (sendPayloadMessage st caller payload)) with
          | error e => rfl
          | ok st2 =>
            simp only
            have h2 := storeTcbReceiveComplete_getSchedContext? hI1 hMsg s
            have hI2 := storeTcbReceiveComplete_preserves_objects_invExt _ st2 r _ hI1 hMsg
            cases hCl : lookupTcb st caller with
            | none => rfl
            | some _ =>
              simp only
              have hIW := wakeThread_preserves_objects_invExt st2 r ec hI2
              rw [SystemState.updateTcb_getSchedContext? _ _ _
                  (removeRunnableOnCore_objects_invExt _ _ _ hIW),
                ((removeRunnableOnCore_objectsAgreeOffRunLinks _ caller ec).getSchedContext? s)]
              show (enqueueRunnableOnCore st2 _ r).getSchedContext? s = _
              rw [enqueueRunnableOnCore_getSchedContext? st2 _ r hI2 s, h2, h1]

/-- ...and nor does the capability half after it. -/
theorem endpointCallWithCapsOnCore_getSchedContext? (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (ec : CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (s : SchedContextId) :
    (endpointCallWithCapsOnCore endpointId caller payload ec st).1.getSchedContext? s =
      st.getSchedContext? s := by
  have h0 := endpointCallOnCore_getSchedContext? endpointId caller payload ec st hInv s
  have hI0 := endpointCallOnCore_preserves_objects_invExt endpointId caller payload ec st hInv
  unfold endpointCallWithCapsOnCore
  generalize endpointCallOnCore endpointId caller payload ec st = r at h0 hI0
  obtain ⟨st1, res⟩ := r
  cases res with
  | error _ => exact h0
  | ok sgi =>
    dsimp only
    split
    · exact h0
    · split
      · split
        · exact h0
        · rename_i hT
          exact (receiveTransferCaps_getSchedContext?_eq s hI0 hT).trans h0
      · exact h0

/-- The woken handler's staged frame writes one thread's registers. -/
theorem stageWokenDelivery_getSchedContext? (st : SystemState) (w? : Option SeLe4n.ThreadId)
    (n : Nat) (hInv : st.objects.invExt) (s : SchedContextId) :
    (Architecture.stageWokenDelivery st w? n).getSchedContext? s = st.getSchedContext? s := by
  unfold Architecture.stageWokenDelivery
  split
  · unfold Architecture.stageDeliveredMessage
    split
    · split
      · split
        · show (Architecture.writeDeliveredFrameToTcb st _ _).getSchedContext? s = _
          exact SystemState.updateTcb_getSchedContext? _ _ _ hInv s
        · rfl
      · rfl
    · rfl
  · rfl

/-! ### No home core is moved by the fault Call -/

/-- The server-first link writes no thread's affinity. -/
theorem linkServerStashedReply_determineTargetCore {st st' : SystemState}
    {caller server : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : SystemState.linkServerStashedReply caller server st = .ok ((), st'))
    (x : SeLe4n.ThreadId) : determineTargetCore st' x = determineTargetCore st x := by
  replace h := SystemState.linkServerStashedReply_core h
  unfold SystemState.linkServerStashedReplyCore at h
  split at h
  · cases h
  · rename_i rid _
    cases hL : SystemState.linkCallerReply caller rid st with
    | error e => rw [hL] at h; cases h
    | ok p =>
      obtain ⟨_, st1⟩ := p
      rw [hL] at h
      simp only at h
      have h1 := linkCallerReply_determineTargetCore_eq st st1 caller rid x hInv hL
      have hI1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hInv hL
      split at h
      · cases h; exact h1
      · rename_i sTcb hT
        exact (storeObject_tcb_determineTargetCore_eq st1 st' server sTcb
          { sTcb with pendingReceiveReplyCode := 0 } x hT rfl hI1 h).trans h1

/-- A thread rewritten in its slot keeping its affinity keeps every home core. -/
theorem updateTcb_determineTargetCore (st : SystemState) (t : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) (hf : ∀ y, (f y).cpuAffinity = y.cpuAffinity)
    (x : SeLe4n.ThreadId) : determineTargetCore (st.updateTcb t f) x = determineTargetCore st x := by
  refine determineTargetCore_congr _ _ x ?_
  by_cases h : t.toObjId = x.toObjId
  · have : t = x := SeLe4n.ThreadId.toObjId_injective _ _ h
    subst this
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, Option.map_map]
    cases st.getTcb? t with
    | none => rfl
    | some y => exact congrArg some (hf y)
  · rw [SystemState.updateTcb_getTcb?_ne _ _ _ hInv _ h]

/-- **The Call moves no thread's home core**: no store it makes writes an
affinity, and its run-queue moves write run links. -/
theorem endpointCallOnCore_determineTargetCore (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (ec : CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    determineTargetCore (endpointCallOnCore endpointId caller payload ec st).1 x =
      determineTargetCore st x := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> rfl
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false caller st with
      | error e => rfl
      | ok st1 =>
        simp only
        have h1 := endpointQueueEnqueue_determineTargetCore_eq endpointId false caller st st1 x hInv hEnq
        have hI1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hInv hEnq
        cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
        | error e => rfl
        | ok st2 =>
          simp only
          have h2 := storeTcbIpcStateAndMessage_determineTargetCore_eq st1 st2 caller _ _ x hI1 hMsg
          rw [determineTargetCore_of_objectsAgreeOffRunLinks
              (recordSendCap_objectsAgreeOffRunLinks _ caller _ _ _) x,
            determineTargetCore_of_objectsAgreeOffRunLinks
              (removeRunnableOnCore_objectsAgreeOffRunLinks st2 caller ec) x, h2, h1]
    | some rHd =>
      simp only
      split
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error e => rfl
        | ok pair =>
          obtain ⟨r, rt, st1⟩ := pair
          simp only
          have h1 := endpointQueuePopHead_determineTargetCore_eq endpointId true st st1 r rt x hInv hPop
          have hI1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1 r rt hInv hPop
          cases hMsg : storeTcbIpcStateAndMessage st1 r .ready
              (some (sendPayloadMessage st caller payload)) with
          | error e => rfl
          | ok st2 =>
            simp only
            have h2 := storeTcbIpcStateAndMessage_determineTargetCore_eq st1 st2 r _ _ x hI1 hMsg
            have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 r _ _ hI1 hMsg
            have hW := wakeThread_determineTargetCore_eq st2 r x ec hI2
            have hIW := wakeThread_preserves_objects_invExt st2 r ec hI2
            cases hCS : storeTcbIpcStateAndMessage (wakeThread st2 r ec).1 caller
                (.blockedOnReply endpointId) none with
            | error e => rfl
            | ok st4 =>
              simp only
              have h4 := storeTcbIpcStateAndMessage_determineTargetCore_eq _ st4 caller _ _ x hIW hCS
              have hI4 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ st4 caller _ _ hIW hCS
              cases hLink : SystemState.linkServerStashedReply caller r st4 with
              | error e => rfl
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only
                rw [determineTargetCore_of_objectsAgreeOffRunLinks
                    (removeRunnableOnCore_objectsAgreeOffRunLinks st5 caller ec) x,
                  linkServerStashedReply_determineTargetCore hI4 hLink, h4, hW, h2, h1]
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error e => rfl
        | ok pair =>
          obtain ⟨r, rt, st1⟩ := pair
          simp only
          have h1 := endpointQueuePopHead_determineTargetCore_eq endpointId true st st1 r rt x hInv hPop
          have hI1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1 r rt hInv hPop
          cases hMsg : storeTcbReceiveComplete st1 r (some (sendPayloadMessage st caller payload)) with
          | error e => rfl
          | ok st2 =>
            simp only
            have h2 := storeTcbReceiveComplete_determineTargetCore_eq st1 st2 r _ x hI1 hMsg
            have hI2 := storeTcbReceiveComplete_preserves_objects_invExt _ st2 r _ hI1 hMsg
            cases hCl : lookupTcb st caller with
            | none => rfl
            | some _ =>
              simp only
              have hIW := wakeThread_preserves_objects_invExt st2 r ec hI2
              rw [updateTcb_determineTargetCore _ _ (TCB.inactiveAfterCall payload.rewindsCaller)
                  (removeRunnableOnCore_objects_invExt _ _ _ hIW) (fun _ => rfl) x,
                determineTargetCore_of_objectsAgreeOffRunLinks
                  (removeRunnableOnCore_objectsAgreeOffRunLinks _ caller ec) x,
                wakeThread_determineTargetCore_eq st2 r x ec hI2, h2, h1]

/-- ...and nor does the capability half after it. -/
theorem endpointCallWithCapsOnCore_determineTargetCore (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload) (ec : CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    determineTargetCore (endpointCallWithCapsOnCore endpointId caller payload ec st).1 x =
      determineTargetCore st x := by
  have h0 := endpointCallOnCore_determineTargetCore endpointId caller payload ec st hInv x
  have hI0 := endpointCallOnCore_preserves_objects_invExt endpointId caller payload ec st hInv
  unfold endpointCallWithCapsOnCore
  generalize endpointCallOnCore endpointId caller payload ec st = r at h0 hI0
  obtain ⟨st1, res⟩ := r
  cases res with
  | error _ => exact h0
  | ok sgi =>
    dsimp only
    split
    · exact h0
    · split
      · split
        · exact h0
        · rename_i hT
          exact (receiveTransferCaps_determineTargetCore_eq x hI0 hT).trans h0
      · exact h0

/-- The woken handler's staged frame writes one thread's registers. -/
theorem stageWokenDelivery_determineTargetCore (st : SystemState) (w? : Option SeLe4n.ThreadId)
    (n : Nat) (hInv : st.objects.invExt) (x : SeLe4n.ThreadId) :
    determineTargetCore (Architecture.stageWokenDelivery st w? n) x = determineTargetCore st x := by
  unfold Architecture.stageWokenDelivery
  split
  · unfold Architecture.stageDeliveredMessage
    split
    · split
      · split
        · show determineTargetCore (Architecture.writeDeliveredFrameToTcb st _ _) x = _
          exact updateTcb_determineTargetCore _ _ (·.withDeliveredFrame _) hInv (fun _ => rfl) x
        · rfl
      · rfl
    · rfl
  · rfl

end SeLe4n.Kernel
