-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.Tails

/-!
# The IPC primitives' record frames

WS-ZA ZA6.37.  The writes the IPC arms are built from, each as the frame it
keeps: the endpoint ring writes keep every core view
(`RecordsCoreFrame.of_endpointRingWrite`); the reply, notification and scheduling-context stores
keep every record view (`RecordsFrame`); a write to a thread's IPC state keeps
the address-space records and leaves every fault record parked (`RecordsStep`)
when the thread was not fault-blocked or is fault-blocked after it
(`TcbStaysParked`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  One thread's write
-- ============================================================================

/-- **A thread write that keeps its fault record parked**: the thread after the
write carries a fault only parked, given the thread before it did. -/
def TcbStaysParked (x y : TCB) : Prop :=
  y.pendingFault.isSome → (x.pendingFault.isSome → x.faultParked) → y.faultParked

namespace TcbStaysParked

theorem of_view {x y : TCB} (h : y.recordView = x.recordView) : TcbStaysParked x y := by
  intro hF H
  simp only [TCB.recordView, TcbRecordView.mk.injEq] at h
  obtain ⟨hi, hs, hf, -⟩ := h
  have := H (by rw [TCB.pendingFault_isSome] at hF ⊢; exact hf ▸ hF)
  unfold TCB.faultParked at this ⊢
  rw [hi, hs]; exact this

/-- An IPC-state write keeping the fault record and the thread state, out of an
unparked state or into a parked one. -/
theorem of_ipc {x y : TCB} (hpf : y.faultWords.isFault = x.faultWords.isFault)
    (hts : y.threadState = x.threadState) (h : ¬ ipcParked x.ipcState ∨ ipcParked y.ipcState) :
    TcbStaysParked x y := by
  intro hF H
  rw [TCB.pendingFault_isSome] at hF
  rcases H (by rw [TCB.pendingFault_isSome]; exact hpf ▸ hF) with hI | hP
  · exact .inl (hts.trans hI)
  · rcases h with hN | hP'
    · exact absurd hP hN
    · exact .inr hP'

/-- A write that leaves the thread carrying no fault. -/
theorem of_noFault {x y : TCB} (h : y.pendingFault = none) : TcbStaysParked x y := by
  intro hF; rw [h] at hF; cases hF

/-- A write into a parked state. -/
theorem of_parked {x y : TCB} (h : y.faultParked) : TcbStaysParked x y := fun _ _ => h

end TcbStaysParked

namespace RecordsStep

/-- **A TCB stored over a TCB.** -/
theorem storeObject_tcb {st st' : SystemState} {t : SeLe4n.ThreadId} {x y : TCB}
    (hInv : st.objects.invExt) (hOld : st.objects[t.toObjId]? = some (.tcb x))
    (h : storeObject t.toObjId (.tcb y) st = .ok ((), st')) (hS : TcbStaysParked x y) :
    RecordsStep st st' := by
  refine ⟨fun k => ?_, ?_,
    storeObject_asidPoolAt? h hInv (SystemState.asidPoolAt?_of_kind hOld),
    storeObject_preserves_objects_invExt st st' _ _ hInv h, ?_,
    by rw [storeObject_machine_eq st st' _ _ h]⟩
  · by_cases hk : k = t.toObjId
    · subst hk; rw [storeObject_objects_eq st st' _ _ hInv h, hOld]; rfl
    · rw [storeObject_objects_ne st st' _ k _ hk hInv h]
  · exact storeObject_asidPools h
  · intro u tcb' hT hF H
    have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
    by_cases hk : u.toObjId = t.toObjId
    · rw [hk, storeObject_objects_eq st st' _ _ hInv h] at hO
      cases hO
      exact hS hF (H x ((SystemState.getTcb?_eq_some_iff _ _ _).mpr (hk ▸ hOld)))
    · rw [storeObject_objects_ne st st' _ _ _ hk hInv h] at hO
      exact H tcb' ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hO) hF

/-- **The checked TCB write**, when it keeps the thread's fault record parked. -/
theorem modifyTcb {st st' : SystemState} {t : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (h : _root_.SeLe4n.Kernel.modifyTcb st t f = .ok st')
    (hS : ∀ x, st.getTcb? t = some x → TcbStaysParked x (f x)) : RecordsStep st st' := by
  obtain ⟨tcb, hL, hSt⟩ := modifyTcb_ok_decompose h
  have hT := lookupTcb_some_objects st t tcb hL
  exact storeObject_tcb hInv hT hSt (hS tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT))

/-- **The unchecked TCB write**, likewise. -/
theorem updateTcb (st : SystemState) (t : SeLe4n.ThreadId) {f : TCB → TCB}
    (hInv : st.objects.invExt) (hS : ∀ x, st.getTcb? t = some x → TcbStaysParked x (f x)) :
    RecordsStep st (st.updateTcb t f) := by
  have hF : FaultsStayParked st (st.updateTcb t f) := by
    intro u tcb' hU hF H
    by_cases hk : t.toObjId = u.toObjId
    · have hu : u = t := (SeLe4n.ThreadId.toObjId_injective _ _ hk).symm
      subst hu
      rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv] at hU
      cases hT : st.getTcb? u with
      | none => rw [hT] at hU; cases hU
      | some x =>
        rw [hT] at hU; cases hU
        exact hS x hT hF (H x hT)
    · rw [SystemState.updateTcb_getTcb?_ne _ _ _ hInv _ hk] at hU
      exact H tcb' hU hF
  have hP := SystemState.updateTcb_asidPoolAt? st t f
  cases hT : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact refl hInv
  | some x =>
    have hInv' := SystemState.updateTcb_preserves_objects_invExt st t f hInv
    rw [SystemState.updateTcb_eq_of_some hT] at hF hInv' hP ⊢
    have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
    refine ⟨fun k => ?_, rfl, hP, hInv', hF, rfl⟩
    show rootViewOf (st.objects.insert t.toObjId _)[k]? = _
    by_cases hx : t.toObjId = k
    · subst hx; rw [ObjectStore.getElem?_insert_self _ _ _ hInv, hO]; rfl
    · rw [ObjectStore.getElem?_insert_ne _ _ (Ne.symm hx) hInv]

end RecordsStep

-- ============================================================================
-- §2  The IPC object stores
-- ============================================================================

namespace RecordsFrame

/-- A notification stored over a notification, keeping its bound thread and its
queue's ends. -/
theorem storeNotification {st st' : SystemState} {nid : SeLe4n.ObjId} {n n' : Notification}
    (hInv : st.objects.invExt) (hObj : st.objects[nid]? = some (.notification n))
    (h : SeLe4n.Model.storeObject nid (.notification n') st = .ok ((), st'))
    (hV : n'.recordView = n.recordView) : RecordsFrame st st' :=
  storeObject hInv h (by rw [hObj]; simp [hV])

/-- A reply stored over a reply. -/
theorem storeReply {st st' : SystemState} {rid : SeLe4n.ObjId} {r r' : Reply}
    (hInv : st.objects.invExt) (hObj : st.objects[rid]? = some (.reply r))
    (h : SeLe4n.Model.storeObject rid (.reply r') st = .ok ((), st')) : RecordsFrame st st' :=
  storeObject hInv h (by rw [hObj]; rfl)

/-- A scheduling context stored over a scheduling context. -/
theorem storeSchedContext {st st' : SystemState} {k : SeLe4n.ObjId} {s s' : SchedContext}
    (hInv : st.objects.invExt) (hObj : st.objects[k]? = some (.schedContext s))
    (h : SeLe4n.Model.storeObject k (.schedContext s') st = .ok ((), st')) : RecordsFrame st st' :=
  storeObject hInv h (by rw [hObj]; rfl)

end RecordsFrame


-- ============================================================================
-- §3  In-place thread writes, the wake and the dequeue
-- ============================================================================

open SeLe4n.Kernel.Concurrency (CoreId)

namespace RecordsStep

end RecordsStep

namespace RecordsFrame

/-- A thread rewritten in its slot with its record view kept. -/
theorem mapTcbInPlace (st : SystemState) (t : SeLe4n.ThreadId) {g : TCB → TCB}
    (hInv : st.objects.invExt) (hf : ∀ x, (g x).recordView = x.recordView) :
    RecordsFrame st (st.mapTcbInPlace t g) := by
  refine ⟨fun k => ?_, rfl, SystemState.mapTcbInPlace_objects_invExt _ _ _ hInv, rfl⟩
  rw [SystemState.objects_mapTcbInPlace]
  split
  · cases st.objects[k]? with
    | none => rfl
    | some o => cases o <;> simp [KernelObject.mapTcb, recordViewOf, hf]
  · rfl

/-- Setting the IPC state a thread already holds keeps its record view. -/
theorem setIpcState_recordView_of_eq {x : TCB} {s : ThreadIpcState} (h : x.ipcState = s) :
    (x.setIpcState s).recordView = x.recordView := by
  subst h
  exact TCB.recordView_eq_of_fields (by simp) (by simp)
    (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

/-- **The wake of a thread already `.ready`** keeps every record view: its
`.ready` mark rewrites nothing, and the enqueue writes run links. -/
theorem enqueueRunnableOnCore (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hRq : st.runQueueRefined)
    (hR : ∀ x, st.getTcb? tid = some x → x.ipcState = .ready) :
    RecordsFrame st (_root_.SeLe4n.Kernel.enqueueRunnableOnCore st c tid) := by
  unfold _root_.SeLe4n.Kernel.enqueueRunnableOnCore
  split
  · rename_i tcb hT _
    split
    · exact refl hInv
    · dsimp only
      have hO := (SystemState.getTcb?_eq_some_iff st tid tcb).1 hT
      have hA := SystemState.rewriteAdmissible_tcb hT (tcb.setIpcState .ready)
      have F1 := rewriteObject (k := tid.toObjId) (o := .tcb (tcb.setIpcState .ready))
        hA hInv (by rw [hO]; simp [setIpcState_recordView_of_eq (hR tcb hT)])
      have hR1 := SystemState.rewriteObject_tcb_runQueueRefined (t' := tcb.setIpcState .ready) hA hInv hT
        (fun c => by rw [TCB.setIpcState_ready_of_ready (hR tcb hT)]) hRq
      have F2 := F1.trans (of_runLinkStep
        (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ c tid tcb.priority)
        (SystemState.runEnqueueAdmitted_objectsRunStep _ (hR1 c) fun x hx => .inr (by
          rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv] at hx
          cases hx; exact TCB.ipcState_setIpcState _ _))
        (SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer _ _ _ _)
        (SystemState.runEnqueueAdmitted_objects_invExt _ _ _ _ F1.invExt))
      exact F2.trans (withScheduler _ _ F2.invExt)
  · exact refl hInv

theorem wakeThread (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (hInv : st.objects.invExt) (hRq : st.runQueueRefined)
    (hR : ∀ x, st.getTcb? tid = some x → x.ipcState = .ready) :
    RecordsFrame st (_root_.SeLe4n.Kernel.wakeThread st tid c).1 :=
  enqueueRunnableOnCore st _ tid hInv hRq hR

theorem runDescheduleOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (hR : st.runQueueRefinedOnCore c) (hInv : st.objects.invExt) :
    RecordsFrame st (st.runDescheduleOnCore c t) :=
  of_runLinkStep (SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks st c t)
    (SystemState.runDescheduleOnCore_objectsRunStep t hR)
    (SystemState.runDescheduleOnCore_onlyObjectsSchedulerDiffer st c t)
    (SystemState.runDescheduleOnCore_objects_invExt st c t hInv)

theorem removeRunnableOnCore (st : SystemState) (t : SeLe4n.ThreadId) (c : CoreId)
    (hR : st.runQueueRefined) (hInv : st.objects.invExt) :
    RecordsFrame st (_root_.SeLe4n.Kernel.removeRunnableOnCore st t c) :=
  runDescheduleOnCore st c t (hR c) hInv

/-- The scheduling point's drop of a caller whose lent context went back
(WS-SX SX36.2): a run-queue removal, or nothing. -/
theorem dropReturnedContextCaller (returnable : Bool) (caller? : Option SeLe4n.ThreadId)
    (st : SystemState) (c : CoreId) (hR : st.runQueueRefined) (hInv : st.objects.invExt) :
    RecordsFrame st (_root_.SeLe4n.Kernel.dropReturnedContextCaller returnable caller? st c) :=
  dropReturnedContextCaller_induct (fun a b => RecordsFrame a b) returnable caller? st c
    (refl hInv) (fun t => removeRunnableOnCore st t c hR hInv)

theorem recordSendCap (st : SystemState) (t : SeLe4n.ThreadId) (b : Option SeLe4n.Badge)
    (g gr : Bool) (hInv : st.objects.invExt) :
    RecordsFrame st (_root_.SeLe4n.Kernel.recordSendCap st t b g gr) :=
  mapTcbInPlace st t hInv fun _ => rfl

end RecordsFrame

namespace RecordsCoreFrame

/-- The wake of a thread already `.ready`, as kernel records read it. -/
theorem enqueueRunnableOnCore (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hR : ∀ x, st.getTcb? tid = some x → x.ipcState = .ready) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.enqueueRunnableOnCore st c tid) := by
  unfold _root_.SeLe4n.Kernel.enqueueRunnableOnCore
  split
  · rename_i tcb hT _
    split
    · exact refl hInv
    · dsimp only
      have hO := (SystemState.getTcb?_eq_some_iff st tid tcb).1 hT
      have F1 := (RecordsFrame.rewriteObject (k := tid.toObjId) (o := .tcb (tcb.setIpcState .ready))
        (SystemState.rewriteAdmissible_tcb hT _) hInv
        (by rw [hO]; simp [RecordsFrame.setIpcState_recordView_of_eq (hR tcb hT)])).core
      have F2 := F1.trans (of_runLinkWrite
        (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ c tid tcb.priority)
        (SystemState.runEnqueueAdmitted_onlyObjectsSchedulerDiffer _ _ _ _)
        (SystemState.runEnqueueAdmitted_objects_invExt _ _ _ _ F1.invExt))
      exact F2.trans (withScheduler _ _ F2.invExt)
  · exact refl hInv

theorem wakeThread (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (hInv : st.objects.invExt) (hR : ∀ x, st.getTcb? tid = some x → x.ipcState = .ready) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.wakeThread st tid c).1 :=
  enqueueRunnableOnCore st _ tid hInv hR

theorem runDescheduleOnCore (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : RecordsCoreFrame st (st.runDescheduleOnCore c t) :=
  of_runLinkWrite (SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks st c t)
    (SystemState.runDescheduleOnCore_onlyObjectsSchedulerDiffer st c t)
    (SystemState.runDescheduleOnCore_objects_invExt st c t hInv)

theorem removeRunnableOnCore (st : SystemState) (t : SeLe4n.ThreadId) (c : CoreId)
    (hInv : st.objects.invExt) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.removeRunnableOnCore st t c) :=
  runDescheduleOnCore st c t hInv

theorem dropReturnedContextCaller (returnable : Bool) (caller? : Option SeLe4n.ThreadId)
    (st : SystemState) (c : CoreId) (hInv : st.objects.invExt) :
    RecordsCoreFrame st (_root_.SeLe4n.Kernel.dropReturnedContextCaller returnable caller? st c) :=
  dropReturnedContextCaller_induct (fun a b => RecordsCoreFrame a b) returnable caller? st c
    (refl hInv) (fun t => removeRunnableOnCore st t c hInv)

end RecordsCoreFrame

namespace RecordsStep

/-- An IPC-state and message store, out of an unparked state or into a parked
one. -/
theorem storeTcbIpcStateAndMessage {st st' : SystemState} {t : SeLe4n.ThreadId}
    {s : ThreadIpcState} {m : Option IpcMessage} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.storeTcbIpcStateAndMessage st t s m = .ok st')
    (hP : ∀ x, st.getTcb? t = some x → ¬ ipcParked x.ipcState ∨ ipcParked s) :
    RecordsStep st st' :=
  modifyTcb hInv h fun x hx => TcbStaysParked.of_ipc rfl rfl (by simpa using hP x hx)

theorem storeTcbIpcState {st st' : SystemState} {t : SeLe4n.ThreadId} {s : ThreadIpcState}
    (hInv : st.objects.invExt) (h : _root_.SeLe4n.Kernel.storeTcbIpcState st t s = .ok st')
    (hP : ∀ x, st.getTcb? t = some x → ¬ ipcParked x.ipcState ∨ ipcParked s) :
    RecordsStep st st' :=
  modifyTcb hInv h fun x hx => TcbStaysParked.of_ipc rfl rfl (by simpa using hP x hx)

/-- The receive completion: the woken thread made `.ready` out of an unparked
state. -/
theorem storeTcbReceiveComplete {st st' : SystemState} {t : SeLe4n.ThreadId}
    {m : Option IpcMessage} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.storeTcbReceiveComplete st t m = .ok st')
    (hP : ∀ x, st.getTcb? t = some x → ¬ ipcParked x.ipcState) : RecordsStep st st' :=
  modifyTcb hInv h fun x hx => TcbStaysParked.of_ipc rfl rfl (by simpa using hP x hx)

/-- A signal's wake: the woken thread made `.ready`, with the badge in its badge
register, out of an unparked state. -/
theorem storeTcbSignalWoken {st st' : SystemState} {t : SeLe4n.ThreadId}
    {b : SeLe4n.Badge} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.storeTcbSignalWoken st t b = .ok st')
    (hP : ∀ x, st.getTcb? t = some x → ¬ ipcParked x.ipcState) : RecordsStep st st' :=
  modifyTcb hInv h fun x hx => TcbStaysParked.of_ipc rfl rfl (.inl (hP x hx))

/-- …and the bound receiver's. -/
theorem storeTcbSignalBoundWoken {st st' : SystemState} {t : SeLe4n.ThreadId}
    {b : SeLe4n.Badge} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.storeTcbSignalBoundWoken st t b = .ok st')
    (hP : ∀ x, st.getTcb? t = some x → ¬ ipcParked x.ipcState) : RecordsStep st st' :=
  modifyTcb hInv h fun x hx => TcbStaysParked.of_ipc rfl rfl (.inl (hP x hx))

end RecordsStep

-- ============================================================================
-- §4  The reply links
-- ============================================================================

/-- A checked TCB write leaves every other thread as it was. -/
theorem modifyTcb_getTcb?_ne {st st' : SystemState} {t u : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (h : _root_.SeLe4n.Kernel.modifyTcb st t f = .ok st')
    (hne : t.toObjId ≠ u.toObjId) : st'.getTcb? u = st.getTcb? u := by
  obtain ⟨tcb, -, hS⟩ := modifyTcb_ok_decompose h
  unfold SystemState.getTcb?
  rw [storeObject_objects_ne st st' _ _ _ (Ne.symm hne) hInv hS]

theorem TcbStaysParked.of_fields {x y : TCB} (hpf : y.faultWords.isFault = x.faultWords.isFault)
    (hts : y.threadState = x.threadState) (hi : y.ipcState = x.ipcState) : TcbStaysParked x y := by
  intro hF H
  have := H (by rw [TCB.pendingFault_isSome] at hF ⊢; exact hpf ▸ hF)
  unfold TCB.faultParked at this ⊢
  rw [hts, hi]; exact this

namespace RecordsStep

end RecordsStep

namespace RecordsFrame

theorem linkReply {rid : SeLe4n.ReplyId} {caller : SeLe4n.ThreadId} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : SystemState.linkReply rid caller st = .ok ((), st')) :
    RecordsFrame st st' := by
  unfold SystemState.linkReply at h
  cases hR : st.getReply? rid with
  | none => simp [hR] at h
  | some r =>
    simp only [hR] at h
    split at h
    · exact storeReply hInv ((SystemState.getReply?_eq_some_iff st rid r).mp hR) h
    · simp at h

theorem linkCallerReply {caller : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    RecordsFrame st st' := by
  unfold SystemState.linkCallerReply at h
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at h
  | ok p1 =>
    obtain ⟨⟨⟩, st1⟩ := p1
    simp only [hLink] at h
    have F1 := linkReply hInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at h
    | some tcb =>
      simp only [hT] at h
      split at h
      · exact F1.trans (storeObject F1.invExt h
          (by rw [(SystemState.getTcb?_eq_some_iff st1 caller tcb).mp hT]; rfl))
      · simp at h

theorem recordReplyStasher (st : SystemState) (code : UInt64) (recv : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : RecordsFrame st (st.recordReplyStasher code recv) := by
  rcases SystemState.recordReplyStasher_eq_or st code recv with h | ⟨_, _, _, hR, hS⟩
  · rw [h]; exact refl hInv
  · exact storeReply hInv hR hS

end RecordsFrame

end SeLe4n.Kernel
