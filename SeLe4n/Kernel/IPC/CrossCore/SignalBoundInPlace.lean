-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace
import SeLe4n.Kernel.IPC.CrossCore.NotificationBind
import SeLe4n.Kernel.IPC.DualQueue.RemoveInPlace

/-!
# A signal delivered to its notification's bound receiver, in place

WS-ZA ZA6.35.  A signal to a notification no thread waits on, whose bound
thread is blocked receiving on an endpoint, hands the badge to that thread
(seL4's `sendSignal`, the `ThreadState_BlockedOnReceive` case of a bound
TCB: `cancelIPC`, then `setThreadState Running` with the badge in its
`badgeRegister`).  The specification's form (`notificationSignalBoundOnCore`)
takes the thread off the endpoint's receive queue (`endpointQueueRemoveDual`),
makes it ready with the badge in its badge register and no message held
(`storeTcbSignalBoundWoken`), and wakes it.  Here the removal is the in-place
removal (`storeQueueRemove`, `queueRemove_inPlace`) and the wake a write of the
thread where it stands (`notificationSignalBoundOnCore_bound_eq`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- **A bound delivery's writes, each in its slot**: the bound thread `t`, blocked
receiving on `epId`, taken off that endpoint's receive queue where every write
stays in its slot (`queueRemoveInPlace`), made ready with the badge in its
badge register (`TCB.signalBoundWoken`) as a write of the thread in its slot,
then the wake. -/
theorem notificationSignalBoundOnCore_bound_eq (nid : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (ep : Endpoint) (tcb : TCB)
    (hTarget : boundDeliveryTarget? st nid = some (t, epId))
    (hE : st.objects[epId]? = some (.endpoint ep))
    (hT : st.objects[t.toObjId]? = some (.tcb tcb))
    (hG : queueRemoveInPlace st epId true t ep tcb = true) :
    notificationSignalBoundOnCore nid badge c st =
      ((wakeThread ((storeQueueRemove st epId true t ep tcb).updateTcb t
          (TCB.signalBoundWoken badge)) t c).1,
        .ok (wakeThread ((storeQueueRemove st epId true t ep tcb).updateTcb t
          (TCB.signalBoundWoken badge)) t c).2) := by
  obtain ⟨hRm, hFr⟩ := queueRemove_inPlace st epId true t ep tcb hE hT hG
  have hG' := hG
  unfold queueRemoveInPlace at hG'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG'
  obtain ⟨⟨⟨⟨⟨⟨hR, _⟩, _⟩, hLT⟩, _⟩, _⟩, _⟩ := hG'
  have hStore : storeTcbSignalBoundWoken (storeQueueRemove st epId true t ep tcb) t badge =
      .ok ((storeQueueRemove st epId true t ep tcb).updateTcb t
        (TCB.signalBoundWoken badge)) :=
    modifyTcb_eq_updateTcb _ hR hFr.removed_tcb (hFr.leaves hLT)
  unfold notificationSignalBoundOnCore
  rw [hTarget]
  simp only [hRm, hStore]

/-- **A bound delivery, written**: the bound thread `t`, blocked receiving on
`epId`, taken off that endpoint's receive queue by the written removal, which
refuses as `queueRemoveRefusal` reads off the entry state; then made ready
with the badge in its badge register and woken.  No queue shape takes the
specification's removal. -/
theorem notificationSignalBoundOnCore_bound_written (nid : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (ep : Endpoint) (tcb : TCB)
    (hTarget : boundDeliveryTarget? st nid = some (t, epId))
    (hE : st.objects[epId]? = some (.endpoint ep))
    (hT : st.getTcb? t = some tcb) :
    notificationSignalBoundOnCore nid badge c st =
      if queueRemoveRefusal st true t ep tcb = 0 then
        ((wakeThread ((storeQueueRemove st epId true t ep tcb).updateTcb t
            (TCB.signalBoundWoken badge)) t c).1,
          .ok (wakeThread ((storeQueueRemove st epId true t ep tcb).updateTcb t
            (TCB.signalBoundWoken badge)) t c).2)
      else (st, .error (queueRemoveRefusalError (queueRemoveRefusal st true t ep tcb))) := by
  unfold notificationSignalBoundOnCore
  rw [hTarget]
  dsimp only
  rw [queueRemove_written st epId true t ep tcb hE hT]
  by_cases h0 : queueRemoveRefusal st true t ep tcb = 0
  · rw [if_pos h0, if_pos h0]
    have hR : t.isReserved = false := by
      cases hR : t.isReserved
      · rfl
      · simp [queueRemoveRefusal, hR] at h0
    obtain ⟨t2, hT2⟩ := Option.isSome_iff_exists.mp
      ((storeQueueRemove_getTcb?_isSome st epId true t ep tcb hE t).trans (by rw [hT]; rfl))
    have hStore : storeTcbSignalBoundWoken (storeQueueRemove st epId true t ep tcb) t badge =
        .ok ((storeQueueRemove st epId true t ep tcb).updateTcb t (TCB.signalBoundWoken badge)) :=
      modifyTcb_eq_updateTcb _ hR hT2 (storeLeavesIndexAndTypes_of_getTcb? hT2)
    dsimp only
    rw [hStore]
  · rw [if_neg h0, if_neg h0]

end SeLe4n.Kernel
