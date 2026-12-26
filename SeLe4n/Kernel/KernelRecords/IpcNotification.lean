-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.IpcReply
import SeLe4n.Kernel.InformationFlow.DeclassifiedSignal

/-!
# The notifications keep the records

WS-ZA ZA6.37.  A signal wakes the notification's head waiter, which the queue
holds blocked on the notification (`waitRingsConsistent`), or a bound
thread blocked on a receive; a wait consumes a badge or blocks the waiter, which
runs and so is parked on nothing.  No thread leaves a parked state, so every
fault record stays parked.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-! The writes of a notification queue and of a thread's notification links keep
every core view; the queue's ends and the links are the notification label
coherence's to carry. -/

namespace RecordsCoreFrame

/-- A step that rewrites notification-queue links only. -/
theorem of_ntfnLinksRewritten {st s : SystemState} (h : ntfnLinksRewritten st s) :
    RecordsCoreFrame st s := by
  obtain ⟨hEq, hInv, hK⟩ := h
  refine ⟨fun k => ?_, by rw [hEq], hInv, by rw [hEq]⟩
  rcases hK k with e | ⟨t, t', ht, ht', np, nn, lp, ln, rfl⟩
  · rw [e]
  · rw [ht, ht']; rfl

theorem detachNtfnHead (st : SystemState) (head : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.detachNtfnHead st head) :=
  of_ntfnLinksRewritten (detachNtfnHead_linksRewritten st head hInv)

theorem linkNtfnWaiter (st : SystemState) (w : SeLe4n.ThreadId) (headCode : UInt64)
    (hInv : st.objects.invExt) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.linkNtfnWaiter st w headCode) :=
  of_ntfnLinksRewritten (linkNtfnWaiter_linksRewritten st w headCode hInv)

/-- A notification stored over a notification. -/
theorem storeNotificationAt {st st' : SystemState} {nid : SeLe4n.ObjId} {n n' : Notification}
    (hInv : st.objects.invExt) (hN : st.getNotification? nid = some n)
    (h : SeLe4n.Model.storeObject nid (.notification n') st = .ok ((), st')) :
    RecordsCoreFrame st st' :=
  storeNotification hInv ((SystemState.getNotification?_eq_some_iff _ _ _).mp hN) h

/-- A core frame keeps a thread ready. -/
theorem ready {st st' : SystemState} (F : RecordsCoreFrame st st') {t : SeLe4n.ThreadId}
    (h : ∀ x, st.getTcb? t = some x → x.ipcState = .ready) :
    ∀ x, st'.getTcb? t = some x → x.ipcState = .ready := fun x hx => by
  obtain ⟨y, hy, hv⟩ := F.getTcb?_view hx
  rw [← (TcbRecordView.core_eq hv).1]; exact h y hy

end RecordsCoreFrame

/-- A frame keeps a thread ready. -/
theorem RecordsFrame.ready {st st' : SystemState} (F : RecordsFrame st st') {t : SeLe4n.ThreadId}
    (h : ∀ x, st.getTcb? t = some x → x.ipcState = .ready) :
    ∀ x, st'.getTcb? t = some x → x.ipcState = .ready :=
  F.core.ready h

/-- The head of a notification queue is not parked. -/
theorem notificationHead_notParked {st : SystemState} (hN : waitRingsConsistent st)
    {nid : SeLe4n.ObjId} {n : Notification} {w : SeLe4n.ThreadId}
    (hG : st.getNotification? nid = some n) (hH : n.waitHead = some w) : NotParkedAt st w :=
  fun x hx => by
    obtain ⟨q, hq⟩ := hN.1 nid n ((SystemState.getNotification?_eq_some_iff st nid n).1 hG)
    obtain ⟨t, hT, hB⟩ := (hq.2 w.word).mp (hq.waitHead_mem hH)
    have hX := (SystemState.getTcb?_eq_some_iff _ _ _).mp hx
    rw [show WaitRing.keyOf w.word = w.toObjId from rfl, hX] at hT
    cases hT
    obtain ⟨obj, hO, hFit⟩ := hN.holder hX hB
    rw [(SystemState.getNotification?_eq_some_iff st nid n).1 hG] at hO; cases hO
    revert hB hFit; cases x.ipcState <;>
      simp [ThreadIpcState.ringWait?, ThreadIpcState.ringHolderFits, ipcParked]

namespace RecordsStep

theorem notificationSignalOnCore {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hN : waitRingsConsistent st) :
    RecordsStep st (_root_.SeLe4n.Kernel.notificationSignalOnCore nid badge c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationSignalOnCore
  split
  · rename_i ntfn hG
    split
    · rename_i w hH
      dsimp only
      have F0 := RecordsCoreFrame.detachNtfnHead st w hInv
      have hG0 : (detachNtfnHead st w).getNotification? nid = some ntfn := by
        rw [(detachNtfnHead_linksRewritten st w hInv).getNotification? nid]; exact hG
      cases hS : SeLe4n.Model.storeObject nid _ (detachNtfnHead st w) with
      | error _ => exact refl hInv
      | ok p =>
        obtain ⟨⟨⟩, st1⟩ := p
        have F1 := F0.trans (RecordsCoreFrame.storeNotificationAt F0.invExt hG0 hS)
        dsimp only
        split
        · exact refl hInv
        · rename_i st2 hT
          have S2 := storeTcbSignalWoken F1.invExt hT
            ((notificationHead_notParked hN hG hH).coreFrame F1)
          obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hT
          have F4 := RecordsCoreFrame.wakeThread _ w c S2.invExt (fun y hy => by
            rw [hx] at hy; cases hy; simp [TCB.signalWoken])
          exact (of_coreFrame F1).trans (S2.trans (of_coreFrame F4))
    · dsimp only
      cases hS : SeLe4n.Model.storeObject nid _ st with
      | error _ => exact refl hInv
      | ok p =>
        obtain ⟨⟨⟩, st1⟩ := p
        exact of_coreFrame (RecordsCoreFrame.storeNotificationAt hInv hG hS)
  · split <;> exact refl hInv

theorem notificationSignalBoundOnCore {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hN : waitRingsConsistent st) :
    RecordsStep st (_root_.SeLe4n.Kernel.notificationSignalBoundOnCore nid badge c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationSignalBoundOnCore
  split
  · rename_i t epId hB
    obtain ⟨tcb, hT, hR⟩ := boundDeliveryTarget?_some st nid t epId hB
    split
    · exact refl hInv
    · rename_i st1 hRm
      have F1 := RecordsCoreFrame.endpointQueueRemoveStep hInv hRm
      split
      · exact refl hInv
      · rename_i st2 hC
        have hNP : NotParkedAt st t := fun x hx => by
          rw [hT] at hx; cases hx; rw [hR]; simp
        have S2 := storeTcbSignalBoundWoken F1.invExt hC (hNP.coreFrame F1)
        obtain ⟨x, -, hx⟩ := modifyTcb_getTcb?_self F1.invExt hC
        have F3 := RecordsCoreFrame.wakeThread st2 t c S2.invExt (fun y hy => by
          rw [hx] at hy; cases hy; simp [TCB.signalBoundWoken])
        exact (of_coreFrame F1).trans (S2.trans (of_coreFrame F3))
  · exact notificationSignalOnCore hInv hN

theorem notificationSignalDeclassifiedOnCore {ctx : GenericLabelingContext}
    {declPolicy : DeclassificationPolicy} {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hN : waitRingsConsistent st) :
    RecordsStep st (_root_.SeLe4n.Kernel.notificationSignalDeclassifiedOnCore ctx declPolicy nid
      badge c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationSignalDeclassifiedOnCore
  have S := notificationSignalBoundOnCore (badge := badge) (c := c) hInv hN (nid := nid)
  generalize _root_.SeLe4n.Kernel.notificationSignalBoundOnCore nid badge c st = r at S
  obtain ⟨st1, res⟩ := r
  cases res <;> dsimp only at S ⊢ <;> repeat' split
  all_goals first
    | exact refl hInv
    | (rename_i hRec
       have hEq := recordDeclassifiedHops_frame _ _ _ _ _ hRec
       exact S.trans (of_frame (RecordsFrame.of_objects_eq S.invExt (by rw [hEq]) (by rw [hEq])
         (by rw [hEq]))))

/-- The wait, from a waiter parked on nothing. -/
theorem notificationWaitOnCore {nid : SeLe4n.ObjId} {waiter : SeLe4n.ThreadId} {c : CoreId}
    {st : SystemState} (hInv : st.objects.invExt) (hW : NotParkedAt st waiter) :
    RecordsStep st (_root_.SeLe4n.Kernel.notificationWaitOnCore nid waiter c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationWaitOnCore
  split
  · rename_i ntfn hG
    split
    · dsimp only
      split
      · exact refl hInv
      · rename_i st1 hS
        have F1 := RecordsCoreFrame.storeNotificationAt hInv hG hS
        split
        · exact refl hInv
        · rename_i st2 hT
          exact (of_coreFrame F1).trans (storeTcbIpcState F1.invExt hT
            (fun x hx => .inl (hW.coreFrame F1 x hx)))
    · split
      · exact refl hInv
      · rename_i tcb hL
        split
        · exact refl hInv
        · split
          · exact refl hInv
          · rename_i st1 hS
            have F1 := RecordsCoreFrame.storeNotificationAt hInv hG hS
            split
            · exact refl hInv
            · rename_i st2 hT
              unfold storeTcbIpcStateAndMessage_fromTcb at hT
              revert hT
              cases hSt : SeLe4n.Model.storeObject waiter.toObjId _ st1 with
              | error _ => intro h; cases h
              | ok p =>
                obtain ⟨⟨⟩, s⟩ := p
                intro h
                have he := Except.ok.inj h
                subst he
                have hO := lookupTcb_some_objects _ _ _ hL
                have hO1 : st1.objects[waiter.toObjId]? = some (.tcb tcb) := by
                  have := (SeLe4n.Model.storeObject_objects_ne st st1 nid waiter.toObjId _
                    (fun e => by rw [e, (SystemState.getNotification?_eq_some_iff _ _ _).mp hG] at hO
                                 cases hO) hInv hS)
                  rw [this]; exact hO
                have S2 := storeObject_tcb F1.invExt hO1 hSt (TcbStaysParked.of_ipc (by simp) (by simp)
                  (by
                    have := hW tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hO)
                    simpa using this))
                have F3 := RecordsCoreFrame.linkNtfnWaiter _ waiter ntfn.waitHeadCode S2.invExt
                have F4 := RecordsCoreFrame.removeRunnableOnCore _ waiter c F3.invExt
                exact (of_coreFrame F1).trans (S2.trans ((of_coreFrame F3).trans (of_coreFrame F4)))
  · split <;> exact refl hInv

theorem notificationWaitCrossCoreDispatchChecked {ctx : LabelingContext} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hW : NotParkedAt st waiter) :
    RecordsStep st (_root_.SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked ctx nid waiter
      c st).1 := by
  unfold _root_.SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked
  split
  · split
    · exact refl hInv
    · exact notificationWaitOnCore hInv hW
  · exact refl hInv

end RecordsStep

end SeLe4n.Kernel
