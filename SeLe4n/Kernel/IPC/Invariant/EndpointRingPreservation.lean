-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.CancelAllReachability
import SeLe4n.Kernel.IPC.Invariant.Structural.DualQueueMembership
import SeLe4n.Kernel.IPC.CrossCore.EndpointSendInvariant
import SeLe4n.Kernel.IPC.CrossCore.EndpointCall
import SeLe4n.Kernel.IPC.DualQueue.Core
import SeLe4n.Kernel.IPC.WaitRing.Commute
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyRecvInvariant
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyInvariant
import SeLe4n.Kernel.IPC.Invariant.UnheldContextPop
import SeLe4n.Kernel.IPC.WaitRing.StoreWaits
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Ipc

/-! # The endpoint rings across a block and a rendezvous

An endpoint's waiters wait on one ring (`waitRingsConsistent`).  A send, call
or receive that blocks joins it (`endpointQueueEnqueue`, then the waiter's
state written blocked); a rendezvous takes its first waiter
(`endpointQueuePopHead`, then the waiter's state written ready).  Each is one
ring step, `waitRingsConsistent_of_ringInsert` or
`waitRingsConsistent_of_ringRemove`, once the state write is moved across the
link writes it commutes with (`WaitRing.insertLinks_mapValueAt`). -/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The rings read the store by key**: two stores holding the same object at
every key hold the same rings. -/
theorem waitRingsConsistent_of_getElem_eq {st st' : SystemState}
    (hInv : waitRingsConsistent st) (h : ∀ k : SeLe4n.ObjId, st'.objects[k]? = st.objects[k]?) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_ringFrame hInv
    (fun k obj hO hH => ⟨obj, (h k) ▸ hO, hH, rfl⟩)
    (fun k obj _ _ hO _ _ hF => ⟨obj, by rw [h k]; exact hO, hF⟩)
    (fun tid ty _ hT _ => ⟨ty, by rw [h]; exact hT, rfl, .refl ty⟩)
    (fun tid tx _ hT _ => ⟨tx, by rw [← h]; exact hT, rfl⟩)
    (fun tid tx hT hNB hNQ => .inr ⟨tx, by rw [← h]; exact hT, hNB, hNQ, rfl, rfl⟩)
    (fun tid tx _ hT hB => hInv.unqueued (by rw [← h]; exact hT) hB)

/-- The object rewrite a TCB write applies: `f` at a TCB, nothing elsewhere. -/
def tcbObjectMap (f : TCB → TCB) : KernelObject → KernelObject
  | .tcb t => .tcb (f t)
  | o => o

/-- A thread's IPC state and message written are blind to the ring: neither
field is one the ring reads, and both commute with the link writes. -/
theorem tcbObjectMap_ipcStateAndMessage_ringBlind (ipc : ThreadIpcState)
    (msg : Option IpcMessage) :
    WaitRing.RingBlind (tcbObjectMap fun tcb => TCB.setIpcState { tcb with pendingMessage := msg } ipc)
      (fun tcb => TCB.setIpcState { tcb with pendingMessage := msg } ipc) := by
  refine ⟨fun _ => rfl, fun o ho t h => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  cases o <;> simp_all [tcbObjectMap]

/-- **A block joins the endpoint's ring** (seL4 MCS's `tcbEPAppend` of an
ordered queue): the enqueue links `w` in behind every waiter of its priority or
higher, and the state write that follows marks it waiting on the endpoint on
the enqueue's side.  The write commutes with the link writes, so the pair is
the park-then-link step `waitRingsConsistent_of_ringInsert` takes. -/
theorem waitRingsConsistent_of_endpointEnqueueBlock {st st1 st2 : SystemState}
    {e : SeLe4n.ObjId} {side : Bool} {w : SeLe4n.ThreadId} {ipc : ThreadIpcState}
    {msg : Option IpcMessage}
    (hC : waitRingsConsistent st) (hInv : st.objects.invExt) (hKeys : tcbCodesFit st)
    (hU : ∀ x, st.objects[w.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hEnq : endpointQueueEnqueue e side w st = .ok st1)
    (hS : storeTcbIpcStateAndMessage st1 w ipc msg = .ok st2)
    (hW : ipc.ringWait? = some e)
    (hFit : ∀ ep : Endpoint, ep.receiversWait = side → ipc.ringHolderFits (.endpoint ep)) :
    waitRingsConsistent st2 := by
  unfold endpointQueueEnqueue SystemState.getObject? at hEnq
  cases hE : st.objects[e]? with
  | none => rw [hE] at hEnq; cases hEnq
  | some o =>
    rw [hE] at hEnq
    cases o with
    | endpoint ep =>
      dsimp only at hEnq
      cases hL : lookupTcb st w with
      | none => rw [hL] at hEnq; cases hEnq
      | some tcb =>
        rw [hL] at hEnq
        dsimp only at hEnq
        split at hEnq
        · cases hEnq
        rename_i hReady
        split at hEnq
        · cases hEnq
        rename_i hSide
        generalize hEp' :
          ({ waitHeadCode := WaitRing.headAfterInsert st.objects ep.waitHeadCode w.word, receiversWait := side } : Endpoint)
            = ep' at hEnq
        cases hSt : storeObject e (.endpoint ep') st with
        | error err => rw [hSt] at hEnq; cases hEnq
        | ok p =>
          obtain ⟨⟨⟩, stE⟩ := p
          rw [hSt] at hEnq
          cases hEnq
          have hW0 := lookupTcb_some_objects st w tcb hL
          have hw0 : w.word ≠ 0 := fun e0 =>
            lookupTcb_some_link_ne hL (by cases w; cases e0; rfl)
          have hWNB : tcb.ipcState.ringWait? = none := by
            rw [Decidable.of_not_not hReady]; rfl
          have hInvE := storeObject_preserves_objects_invExt st stE e _ hInv hSt
          have hEE : stE.objects[e]? = some (.endpoint ep') :=
            storeObject_objects_eq st stE e _ hInv hSt
          have hEO : ∀ x, x ≠ e → stE.objects[x]? = st.objects[x]? := fun x hx =>
            storeObject_objects_ne st stE e x _ hx hInv hSt
          have hwe : w.toObjId ≠ e := fun h => by rw [h, hE] at hW0; cases hW0
          have hInv1 := (WaitRing.LinkRewrite.insertLinks stE.objects ep.waitHeadCode w.word
            (WaitRing.insertPoint stE.objects ep.waitHeadCode w.word)).1 hInvE
          unfold storeTcbIpcStateAndMessage at hS
          obtain ⟨t1, -, hT1a, hT1b, hO2⟩ := modifyTcb_objects hInv1 hS
          have hB := tcbObjectMap_ipcStateAndMessage_ringBlind ipc msg
          generalize hF : tcbObjectMap (fun tcb => TCB.setIpcState { tcb with pendingMessage := msg } ipc)
            = F at hB
          let stP : SystemState := { stE with objects := stE.objects.mapValueAt w.toObjId F }
          have hPt : ∀ k : SeLe4n.ObjId, st2.objects[k]? =
              (WaitRing.insertLinks stP.objects ep.waitHeadCode w.word
                (WaitRing.insertPoint stP.objects ep.waitHeadCode w.word))[k]? := by
            intro k
            show _ = (WaitRing.insertLinks (stE.objects.mapValueAt w.toObjId F) ep.waitHeadCode w.word
              (WaitRing.insertPoint (stE.objects.mapValueAt w.toObjId F) ep.waitHeadCode w.word))[k]?
            rw [WaitRing.insertPoint_mapValueAt hB, WaitRing.insertLinks_mapValueAt hB,
              ObjectStore.getElem?_mapValueAt]
            by_cases hk : k = w.toObjId
            · subst hk
              rw [ite_eq_left (beq_self_eq_true _), hT1b]
              change _ = (linkNtfnWaiter stE w ep.waitHeadCode).objects[w.toObjId]?.map F
              rw [hT1a, ← hF]; rfl
            · rw [hO2 k hk, ite_eq_right (fun h => hk (beq_iff_eq.mp h).symm)]; rfl
          have hPN : stP.objects[e]? = some (.endpoint ep') := by
            show (stE.objects.mapValueAt w.toObjId F)[e]? = _
            rw [ObjectStore.getElem?_mapValueAt, ite_eq_right (fun h => hwe (beq_iff_eq.mp h)), hEE]
          let oL := WaitRing.insertLinks stP.objects ep.waitHeadCode w.word
            (WaitRing.insertPoint stP.objects ep.waitHeadCode w.word)
          have hC' : waitRingsConsistent { st2 with objects := oL } := by
            refine waitRingsConsistent_of_ringInsert (obj := .endpoint ep) (obj' := .endpoint ep')
              (stP := stP) hC hE trivial hW0 hw0 (hKeys _ _ hW0) hWNB hPN trivial (by rw [← hEp']; rfl) ?_ ?_ ?_ ?_ rfl
            · intro k ty hk hwk
              obtain ⟨obj, hO, hFt⟩ := hC.holder (tid := ⟨k.word⟩) hk hwk
              rw [hE] at hO; cases hO
              by_cases h0 : ep.waitHeadCode = 0
              · obtain ⟨q, hq⟩ := hC.epRing hE
                have hm := hq.mem_of_waits (tid := ⟨k.word⟩) hk hwk
                rw [hq.eq_nil_of_zero h0] at hm; cases hm
              · have hs : ep.receiversWait = side :=
                  Decidable.byContradiction fun hne => hSide ⟨h0, hne⟩
                rw [← hEp']
                revert hFt; cases ty.ipcState <;> simp [ThreadIpcState.ringHolderFits, hs]
            · refine ⟨TCB.setIpcState { tcb with pendingMessage := msg } ipc, ?_, ?_, ?_, ?_, ?_⟩
              · show (stE.objects.mapValueAt w.toObjId F)[w.toObjId]? = _
                rw [ObjectStore.getElem?_mapValueAt, ite_eq_left (beq_self_eq_true _), hEO _ hwe,
                  hW0, ← hF]; rfl
              · rw [TCB.ipcState_setIpcState]; exact hW
              · rw [TCB.ipcState_setIpcState]; exact hFit ep' (by rw [← hEp'])
              · rfl
              · exact (hU _ hW0 : Concurrency.numCores ≤ tcb.runCoreCode)
            · intro x hx hxw
              show ((stE.objects.mapValueAt w.toObjId F)[x]?).map _ = _
              rw [ObjectStore.getElem?_mapValueAt, ite_eq_right (fun h => hxw (beq_iff_eq.mp h).symm),
                hEO x hx]
            · intro x hx hxw tx ty h1 h2
              change (stE.objects.mapValueAt w.toObjId F)[x]? = _ at h1
              rw [ObjectStore.getElem?_mapValueAt, ite_eq_right (fun h => hxw (beq_iff_eq.mp h).symm),
                hEO x hx, h2] at h1
              cases h1; exact .refl _
          exact waitRingsConsistent_of_getElem_eq hC' hPt
    | _ => cases hEnq

/-- **A rendezvous takes the endpoint's first waiter**: the pop closes the ring
over it and clears its links (`storePopHead`), and the write that follows
leaves it waiting on nothing with its links as the pop left them — one ring
removal (`waitRingsConsistent_endpointRemoveEnded`). -/
theorem waitRingsConsistent_of_endpointPopWrite {st s st2 : SystemState}
    {e : SeLe4n.ObjId} {side : Bool} {r : SeLe4n.ThreadId} {ht : TCB} {f : TCB → TCB}
    (hC : waitRingsConsistent st) (hInv : st.objects.invExt)
    (hPop : endpointQueuePopHead e side st = .ok (r, ht, s))
    (hf : ∀ x, (f x).ipcState.ringWait? = none ∧ (f x).waitPrevCode = x.waitPrevCode ∧
      (f x).waitNextCode = x.waitNextCode)
    (hM : modifyTcb s r f = .ok st2) :
    waitRingsConsistent st2 := by
  obtain ⟨hT, hs⟩ := popHead_ok_eq hPop
  have hTo := (SystemState.getTcb?_eq_some_iff st r ht).mp hT
  cases hO : st.getObject? e with
  | none => unfold endpointQueuePopHead at hPop; rw [hO] at hPop; cases hPop
  | some o =>
    cases o with
    | endpoint ep =>
      have hEo : st.objects[e]? = some (.endpoint ep) := hO
      have hH := popHead_ok_head hO hPop
      obtain ⟨hne, hCode⟩ : ep.waitHeadCode ≠ 0 ∧ ep.waitHeadCode = r.word := by
        have hW : ep.waitHead = some r := by
          unfold Endpoint.headOf Endpoint.recvHead Endpoint.sendHead at hH
          split at hH <;> split at hH <;> first | exact hH | cases hH
        unfold Endpoint.waitHead SeLe4n.ThreadId.ofLinkCode at hW
        split at hW
        · cases hW
        · rename_i h0; cases hW; exact ⟨h0, rfl⟩
      obtain ⟨q, hq⟩ := hC.epRing hEo
      have hW : ht.ipcState.ringWait? = some e := by
        have hm : r.word ∈ q := hCode ▸ hq.word_mem hne
        obtain ⟨t', hT', hB'⟩ := (hq.2 r.word).mp hm
        rw [show WaitRing.keyOf r.word = r.toObjId from rfl, hTo] at hT'
        cases hT'; exact hB'
      have hPopEq : storePopHead st e r = storeQueueRemoveWords st e r ep.waitHeadCode
          (WaitRing.removeHead st.objects ep.waitHeadCode r.word) := by
        unfold storePopHead detachNtfnHead storeQueueRemoveWords; rw [hCode]
      have hI1 : (storeQueueRemoveWords st e r ep.waitHeadCode
          (WaitRing.removeHead st.objects ep.waitHeadCode r.word)).objects.invExt := by
        unfold storeQueueRemoveWords
        exact (WaitRing.LinkRewrite.removeLinks _ _ _).1 (modifyObject_preserves_objects_invExt hInv)
      have hN2 := waitRingsConsistent_endpointRemoveEnded f hInv hC hEo hTo hW hf
      rw [hs, hPopEq] at hM
      generalize storeQueueRemoveWords st e r ep.waitHeadCode
        (WaitRing.removeHead st.objects ep.waitHeadCode r.word) = s1 at hI1 hN2 hM
      obtain ⟨t1, -, hT1a, hT1b, hO2⟩ := modifyTcb_objects hI1 hM
      refine waitRingsConsistent_of_getElem_eq hN2 fun k => ?_
      by_cases hk : k = r.toObjId
      · subst hk; rw [hT1b, updateTcb_objects_self_of_tcb f hI1 hT1a]
      · rw [hO2 k hk, SystemState.updateTcb_objects_ne _ _ _ k (Ne.symm hk) hI1]
    | _ => unfold endpointQueuePopHead at hPop; rw [hO] at hPop; cases hPop

/-- Two threads agreeing off their run-queue fields, one a run write of the
other, agree on everything a ring reads of them (WS-WQ WQ3.3: the run queue
shares the wait pair). -/
theorem ringStep_of_withoutRunLinks_eq {t t' : TCB} (e : t'.withoutRunLinks = t.withoutRunLinks)
    (hS : t'.RunPairStep t) :
    ringStateAgree t'.ipcState t.ipcState ∧ t'.RingLinksStep t ∧ t'.priority = t.priority :=
  ⟨.of_eq (TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState e),
    .of_runPairStep hS (TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadPrevWord e)
      (TCB.proj_eq_of_withoutRunLinks_eq TCB.runLeadNextWord e),
    TCB.proj_eq_of_withoutRunLinks_eq TCB.priority e⟩

/-- A run-link write keeps every thread's IPC state, so a thread waiting on no
ring before it waits on none after it. -/
theorem offRing_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) {k : SeLe4n.ObjId}
    (hk : ∀ t, st.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none) :
    ∀ t, st'.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none := by
  intro tx hx
  obtain ⟨t, ht, eT⟩ := h.get_tcb' hx
  rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState eT]; exact hk t ht

/-- A run-link write stores threads only at keys that held threads. -/
theorem tcbCodesFit_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) (hK : tcbCodesFit st) : tcbCodesFit st' := by
  intro k tx hx
  obtain ⟨t, ht, -⟩ := h.get_tcb' hx
  exact hK k t ht

/-- A step that writes only scheduler links — run-queue fields and context
release fields — as a run write keeps the rings: a release field is read by
none, and a run write leaves a waiter's pair. -/
theorem waitRingsConsistent_of_objectsAgreeOffSchedulerLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffSchedulerLinks st) (hS : st'.objectsRunStep st)
    (hInv : waitRingsConsistent st) :
    waitRingsConsistent st' := by
  refine waitRingsConsistent_of_ringStepFrame hInv ?_ ?_ ?_ ?_
  · intro k obj' hO' hH'
    rcases h.pointwise k with e | ⟨t, t', -, ht', -⟩ | ⟨sc, sc', -, hs', -⟩
    · exact e ▸ hO'
    · rw [ht'] at hO'; cases hO'; simp [KernelObject.isRingHolder] at hH'
    · rw [hs'] at hO'; cases hO'; simp [KernelObject.isRingHolder] at hH'
  · intro k obj hO hH
    rcases h.pointwise k with e | ⟨t, t', ht, -, -⟩ | ⟨sc, sc', hs, -, -⟩
    · exact e ▸ hO
    · rw [ht] at hO; cases hO; simp [KernelObject.isRingHolder] at hH
    · rw [hs] at hO; cases hO; simp [KernelObject.isRingHolder] at hH
  · intro k ty hT
    rcases h.pointwise k with e | ⟨t, t', ht, ht', eT⟩ | ⟨sc, sc', hs, -, -⟩
    · exact ⟨ty, e ▸ hT, .refl _, .refl ty, rfl⟩
    · rw [ht] at hT; cases hT; exact ⟨t', ht', ringStep_of_withoutRunLinks_eq eT (hS k t' _ ht' ht)⟩
    · rw [hs] at hT; cases hT
  · intro k tx hT
    rcases h.pointwise k with e | ⟨t, t', ht, ht', eT⟩ | ⟨sc, sc', -, hs', -⟩
    · exact ⟨tx, e ▸ hT, .refl _, .refl tx⟩
    · rw [ht'] at hT; cases hT
      obtain ⟨hI, hL, -⟩ := ringStep_of_withoutRunLinks_eq eT (hS k _ t ht' ht)
      exact ⟨t, ht, hI, hL⟩
    · rw [hs'] at hT; cases hT

/-- WS-WQ WQ3.3: **the wake of a thread made ready keeps the rings**, from a state
whose boot core's run queue is refined: the insert writes the woken thread and
its queue neighbours, which wait on no ring. -/
theorem waitRingsConsistent_ensureRunnable_of_ready {s : SystemState} {r : SeLe4n.ThreadId}
    (hC : waitRingsConsistent s) (hR : s.runQueueRefinedOnCore Concurrency.bootCoreId)
    (hRdy : ∀ x, s.objects[r.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    waitRingsConsistent (ensureRunnable s r) :=
  waitRingsConsistent_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks s r)
    (ensureRunnable_objectsRunStep hR fun x hx => .inr (hRdy x hx)) hC

/-- WS-WQ WQ3.3: **the boot core's dequeue keeps the rings**, from a state whose
boot core's run queue is refined. -/
theorem waitRingsConsistent_removeRunnable {s : SystemState} (t : SeLe4n.ThreadId)
    (hC : waitRingsConsistent s) (hR : s.runQueueRefinedOnCore Concurrency.bootCoreId) :
    waitRingsConsistent (removeRunnable s t) :=
  waitRingsConsistent_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks s t)
    (removeRunnable_objectsRunStep t hR) hC

/-- WS-WQ WQ3.3: **descheduling a thread that waits on a ring keeps the rings**:
the ring invariant places it on no run queue, so the dequeue writes nothing. -/
theorem waitRingsConsistent_removeRunnable_of_waiting {s : SystemState} {t : SeLe4n.ThreadId}
    {oid : SeLe4n.ObjId} (hC : waitRingsConsistent s)
    (hW : ∀ x, s.getTcb? t = some x → x.ipcState.ringWait? = some oid) :
    waitRingsConsistent (removeRunnable s t) :=
  waitRingsConsistent_of_objects_eq (removeRunnable_objects_of_unqueued fun x hx =>
    hC.unqueued ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx) (hW x hx)) hC

/-- WS-WQ WQ3.3: …and so does descheduling it from any core. -/
theorem waitRingsConsistent_removeRunnableOnCore_of_waiting {s : SystemState} {t : SeLe4n.ThreadId}
    {oid : SeLe4n.ObjId} (c : Concurrency.CoreId) (hC : waitRingsConsistent s)
    (hW : ∀ x, s.getTcb? t = some x → x.ipcState.ringWait? = some oid) :
    waitRingsConsistent (removeRunnableOnCore s t c) :=
  waitRingsConsistent_of_objects_eq (runDescheduleOnCore_objects_of_unqueued c fun x hx =>
    hC.unqueued ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx) (hW x hx)) hC

/-- A blocked sender's capability recorded keeps the rings: a run write that
keeps every pair. -/
theorem waitRingsConsistent_recordSendCap {s : SystemState} (t : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge) (grant grantReply : Bool) (hC : waitRingsConsistent s) :
    waitRingsConsistent (recordSendCap s t badge grant grantReply) :=
  waitRingsConsistent_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _)
    (recordSendCap_objectsRunStep _ _ _ _ _) hC

/-- The receive-completing store leaves its thread ready. -/
theorem storeTcbReceiveComplete_ready {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {m : Option IpcMessage} (hInv : st.objects.invExt)
    (h : storeTcbReceiveComplete st tid m = .ok st') :
    ∀ x, st'.objects[tid.toObjId]? = some (.tcb x) → x.ipcState = .ready := by
  intro x hx
  unfold storeTcbReceiveComplete at h
  obtain ⟨t0, -, -, hT1, -⟩ := modifyTcb_objects hInv h
  rw [hT1] at hx; cases hx; exact TCB.ipcState_setIpcState _ _

/-- The receive-completing store leaves the thread waiting on nothing and its
ring links where they were. -/
theorem receiveComplete_ringFacts (msg : Option IpcMessage) (x : TCB) :
    (TCB.setIpcState { x with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready).ipcState.ringWait? = none ∧
    (TCB.setIpcState { x with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready).waitPrevCode = x.waitPrevCode ∧
    (TCB.setIpcState { x with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready).waitNextCode = x.waitNextCode := by
  refine ⟨?_, rfl, rfl⟩
  rw [TCB.ipcState_setIpcState]; rfl

/-- **WS-WQ WQ2.1: a send keeps the wait rings.**  Meeting a waiting receiver
pops it off the endpoint's ring and leaves it ready; finding none parks the
sender on the ring by priority, on the send side. -/
theorem endpointSendDual_preserves_waitRingsConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st) (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[sender.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    waitRingsConsistent st' := by
  unfold endpointSendDual at hStep
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at hStep; cases hStep
  | some o =>
    rw [hO] at hStep
    cases o with
    | endpoint ep =>
      simp only at hStep
      cases hR : ep.recvHead with
      | some _ =>
        rw [hR] at hStep
        cases hT : st.getTcb? sender with
        | none => rw [hT] at hStep; cases hStep
        | some _ =>
          rw [hT] at hStep
          cases hPop : endpointQueuePopHead endpointId true st with
          | error => rw [hPop] at hStep; cases hStep
          | ok r =>
            obtain ⟨receiver, t0, s1⟩ := r
            rw [hPop] at hStep; simp only at hStep
            cases hS : storeTcbReceiveComplete s1 receiver
                (some (sendPayloadMessage st sender payload)) with
            | error => rw [hS] at hStep; cases hStep
            | ok s2 =>
              rw [hS] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
              subst hStep
              have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
              exact waitRingsConsistent_ensureRunnable_of_ready
                (waitRingsConsistent_of_endpointPopWrite hRings hObjInv hPop
                  (receiveComplete_ringFacts _) hS)
                ((((endpointQueuePopHead_runQueueStage hPop hRings).trans
                  (storeTcbReceiveComplete_runQueueStage hS)).1.links hObjInv hRQ).2 _)
                (storeTcbReceiveComplete_ready hI1 hS)
      | none =>
        rw [hR] at hStep
        cases hE : endpointQueueEnqueue endpointId false sender st with
        | error => rw [hE] at hStep; cases hStep
        | ok s1 =>
          rw [hE] at hStep; simp only at hStep
          cases hS : storeTcbIpcStateAndMessage s1 sender (.blockedOnSend endpointId) none with
          | error => rw [hS] at hStep; cases hStep
          | ok s2 =>
            rw [hS] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
            subst hStep
            have hI1 := endpointQueueEnqueue_preserves_objects_invExt _ _ _ _ _ hObjInv hE
            exact waitRingsConsistent_recordSendCap _ _ _ _
              (waitRingsConsistent_removeRunnable _
                (waitRingsConsistent_of_endpointEnqueueBlock hRings hObjInv hKeys hU hE hS rfl
                  fun _ h => h)
                (storeTcbIpcStateAndMessage_runQueueRefinedOnCore hI1 hS
                  (((endpointQueueEnqueue_runQueueStage hE hRings hU).1.links hObjInv hRQ).2 _)))
    | _ => cases hStep

namespace NtfnFrame

/-- One thread rewritten in its slot, keeping what the rings read of it. -/
theorem ofTcbWrite {st st' : SystemState} {tid : SeLe4n.ThreadId} {t0 t1 : TCB}
    (hT0 : st.objects[tid.toObjId]? = some (.tcb t0))
    (hT1 : st'.objects[tid.toObjId]? = some (.tcb t1))
    (hO : ∀ x, x ≠ tid.toObjId → st'.objects[x]? = st.objects[x]?)
    (hK : tcbNtfnFieldsKept t1 t0) : NtfnFrame st st' := by
  refine ⟨fun j o hH => ?_, fun j ty hy => ?_, fun j tx hx => ?_⟩
  · by_cases e : j = tid.toObjId
    · subst e; rw [hT1, hT0]; exact some_iff_of_not_ringHolder (fun h => h) (fun h => h) hH
    · rw [hO j e]
  · by_cases e : j = tid.toObjId
    · subst e; rw [hT0] at hy; cases hy; exact ⟨t1, hT1, hK⟩
    · exact ⟨ty, by rw [hO j e]; exact hy, .refl ty⟩
  · by_cases e : j = tid.toObjId
    · subst e; rw [hT1] at hx; cases hx; exact ⟨t0, hT0, hK⟩
    · exact ⟨tx, by rw [← hO j e]; exact hx, .refl tx⟩

/-- A thread updated by a function keeping what the rings read of it. -/
theorem updateTcbKeeping {st : SystemState} {tid : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (hK : ∀ x, tcbNtfnFieldsKept (f x) x) :
    NtfnFrame st (st.updateTcb tid f) := by
  cases hG : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hG]; exact .refl st
  | some x =>
    have hT := (SystemState.getTcb?_eq_some_iff st tid x).mp hG
    exact ofTcbWrite hT (updateTcb_objects_self_of_tcb f hInv hT)
      (fun k hk => SystemState.updateTcb_objects_ne _ _ _ k (Ne.symm hk) hInv) (hK x)

/-- An IPC state and message written at a thread waiting on no ring, to a
state that waits on none. -/
theorem storeIpcOffRing {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {ipc : ThreadIpcState} {msg : Option IpcMessage} (hInv : st.objects.invExt)
    (hS : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (hPre : ∀ t, st.objects[tid.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hIpc : ipc.ringWait? = none) : NtfnFrame st st' := by
  unfold storeTcbIpcStateAndMessage at hS
  obtain ⟨t0, -, hT0, hT1, hO⟩ := modifyTcb_objects hInv hS
  refine ofTcbWrite hT0 hT1 hO ⟨.inr ⟨?_, hPre t0 hT0⟩, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩
  rw [TCB.ipcState_setIpcState]; exact hIpc

/-- The pre-receive donation cleanup: a pop frame. -/
theorem cleanupPreReceiveDonationChecked {st st' : SystemState} {r : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (h : cleanupPreReceiveDonationChecked st r = .ok st') :
    NtfnFrame st st' := by
  rw [← cleanupPreReceiveDonationChecked_ok_eq_cleanup st st' r h]
  exact cleanupPreReceiveDonation_elimFrame hInv (.refl st) fun _ hF => .of_donationPopFrame hF

/-- The record of a reply's stasher: one reply rewritten, or nothing. -/
theorem recordReplyStasher (st : SystemState) (code : UInt64) (recv : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : NtfnFrame st (st.recordReplyStasher code recv) := by
  rcases SystemState.recordReplyStasher_eq_or st code recv with h | ⟨_, _, _, hR, hS⟩
  · rw [h]; exact .refl st
  · exact storeReplyOver hInv hR hS

/-- The link of a caller to its reply: the reply rewritten, the caller's reply
link set. -/
theorem linkCallerReply {st st' : SystemState} {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    (hInv : st.objects.invExt) (h : SystemState.linkCallerReply c rid st = .ok ((), st')) :
    NtfnFrame st st' := by
  unfold SystemState.linkCallerReply at h
  cases hL : SystemState.linkReply rid c st with
  | error e => rw [hL] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hL] at h
    have f1 : NtfnFrame st st1 ∧ st1.objects.invExt := by
      unfold SystemState.linkReply at hL
      cases hR : st.getReply? rid with
      | none => rw [hR] at hL; cases hL
      | some r =>
        rw [hR] at hL; simp only at hL
        split at hL
        · exact ⟨storeReplyOver hInv ((SystemState.getReply?_eq_some_iff _ _ _).mp hR) hL,
            storeObject_preserves_objects_invExt _ _ _ _ hInv hL⟩
        · cases hL
    simp only at h
    cases hT : st1.getTcb? c with
    | none => rw [hT] at h; cases h
    | some tcb =>
      rw [hT] at h; simp only at h
      split at h
      · exact f1.1.trans (storeTcbOver f1.2 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) h
          ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)
      · cases h

/-- A thread waiting on no ring before a frame waits on none after it. -/
theorem offRing {st st' : SystemState} (h : NtfnFrame st st') {k : SeLe4n.ObjId}
    (hk : ∀ t, st.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none) :
    ∀ t, st'.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none := by
  intro tx hx
  obtain ⟨ty, hy, hR, -⟩ := h.bwd k tx hx
  rcases hR with e | ⟨e, -⟩
  · rw [e]; exact hk ty hy
  · exact e

end NtfnFrame

/-- A thread waiting on no ring before a pop waits on none after it: the pop
rewrites the endpoint and ring links alone. -/
theorem offRing_of_endpointPopHead {st s : SystemState} {e : SeLe4n.ObjId} {side : Bool}
    {r : SeLe4n.ThreadId} {ht : TCB} (hInv : st.objects.invExt)
    (hPop : endpointQueuePopHead e side st = .ok (r, ht, s)) {k : SeLe4n.ObjId}
    (hk : ∀ t, st.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none) :
    ∀ t, s.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none := by
  obtain ⟨-, hs⟩ := popHead_ok_eq hPop
  subst hs
  intro t hT
  have hM : ∀ t', (st.modifyObject e (popEndpoint
      (WaitRing.removeHead st.objects r.word r.word))).objects[k]? = some (.tcb t') →
      t'.ipcState.ringWait? = none := by
    intro t' hT'
    rw [modifyObject_objects_getElem hInv] at hT'
    split at hT'
    · next he =>
      subst he
      cases hG : st.objects[e]? with
      | none => rw [hG] at hT'; cases hT'
      | some o =>
        rw [hG] at hT'
        cases o <;> simp [popEndpoint] at hT'
        subst hT'; exact hk _ hG
    · exact hk t' hT'
  unfold storePopHead detachNtfnHead at hT
  rcases (WaitRing.LinkRewrite.removeLinks _ r.word r.word).2.2 k with e1 | ⟨t0, t1, h0, h1, hr⟩
  · exact hM t (e1 ▸ hT)
  · have : t1 = t := by
      have h1' : (WaitRing.removeLinks (st.modifyObject e (popEndpoint
          (WaitRing.removeHead st.objects r.word r.word))).objects r.word r.word)[k]? =
          some (.tcb t) := hT
      rw [h1] at h1'; cases h1'; rfl
    subst this
    obtain ⟨_, _, _, _, rfl⟩ := hr
    exact hM t0 h0

/-- A thread waiting on no ring stays so through an IPC-state store that
leaves the written thread waiting on none. -/
theorem offRing_of_storeIpc {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {ipc : ThreadIpcState} {msg : Option IpcMessage} (hInv : st.objects.invExt)
    (hS : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') (hIpc : ipc.ringWait? = none)
    {k : SeLe4n.ObjId}
    (hk : ∀ t, st.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none) :
    ∀ t, st'.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none := by
  unfold storeTcbIpcStateAndMessage at hS
  obtain ⟨t0, -, -, hT1, hO⟩ := modifyTcb_objects hInv hS
  intro t hT
  by_cases e : k = tid.toObjId
  · subst e; rw [hT1] at hT; cases hT; rw [TCB.ipcState_setIpcState]; exact hIpc
  · exact hk t (by rw [← hO k e]; exact hT)

/-- A thread's IPC write stores the thread at its own key, so every stored
thread's code still fits. -/
theorem tcbCodesFit_of_storeIpc {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {ipc : ThreadIpcState} {msg : Option IpcMessage} (hInv : st.objects.invExt)
    (hS : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') (hK : tcbCodesFit st) :
    tcbCodesFit st' := by
  unfold storeTcbIpcStateAndMessage at hS
  obtain ⟨t0, -, h0, -, hO⟩ := modifyTcb_objects hInv hS
  intro k t hT
  by_cases e : k = tid.toObjId
  · subst e; exact hK _ t0 h0
  · exact hK k t (by rw [← hO k e]; exact hT)

/-- A rendezvous pop followed by the popped thread's IPC state written to one
that waits on no ring. -/
theorem waitRingsConsistent_of_endpointPopStore {st s st2 : SystemState}
    {e : SeLe4n.ObjId} {side : Bool} {r : SeLe4n.ThreadId} {ht : TCB}
    {ipc : ThreadIpcState} {msg : Option IpcMessage}
    (hC : waitRingsConsistent st) (hInv : st.objects.invExt)
    (hPop : endpointQueuePopHead e side st = .ok (r, ht, s))
    (hS : storeTcbIpcStateAndMessage s r ipc msg = .ok st2) (hIpc : ipc.ringWait? = none) :
    waitRingsConsistent st2 :=
  waitRingsConsistent_of_endpointPopWrite hC hInv hPop
    (f := fun tcb => TCB.setIpcState { tcb with pendingMessage := msg } ipc)
    (fun _ => ⟨by rw [TCB.ipcState_setIpcState]; exact hIpc, rfl, rfl⟩) hS

/-- **WS-WQ WQ2.1: a receive keeps the wait rings.**  Meeting a waiting sender
pops it off the endpoint's ring and leaves it waiting on none — ready, or
blocked on the reply — and the running receiver, which waits on no ring, takes
the message; finding none parks the receiver on the ring by priority, on the
receive side, after the donation cleanup, which rewrites bindings and replies
alone. -/
theorem endpointReceiveDual_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (receiver senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (st st' : SystemState)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hRecvOff : ∀ t, st.objects[receiver.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[receiver.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    waitRingsConsistent st' := by
  unfold endpointReceiveDual at hStep
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at hStep; simp at hStep
  | some o =>
    rw [hO] at hStep
    cases o with
    | endpoint ep =>
      simp only at hStep
      cases hSH : ep.sendHead with
      | some _ =>
        rw [hSH] at hStep
        cases hPop : endpointQueuePopHead endpointId false st with
        | error => rw [hPop] at hStep; simp at hStep
        | ok r =>
          obtain ⟨sender, sTcb, s1⟩ := r
          rw [hPop] at hStep; simp only at hStep
          have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
          have hOff1 := offRing_of_endpointPopHead hObjInv hPop hRecvOff
          split at hStep
          · rw [ite_eq_left rfl] at hStep
            by_cases hGr : ((sTcb.ipcCanGrant || sTcb.ipcCanGrantReply) && replyId.isSome) = true
            · rw [ite_eq_left hGr] at hStep
              cases hS2 : storeTcbIpcStateAndMessage s1 sender (.blockedOnReply endpointId) none with
              | error => rw [hS2] at hStep; simp at hStep
              | ok s2 =>
                rw [hS2] at hStep; simp only at hStep
                have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
                have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
                have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
                cases replyId with
                | none => cases hStep
                | some rid =>
                  simp only at hStep
                  cases hL : SystemState.linkCallerReply sender rid s2 with
                  | error => rw [hL] at hStep; simp at hStep
                  | ok p =>
                    obtain ⟨⟨⟩, s3⟩ := p
                    rw [hL] at hStep; simp only at hStep
                    have F3 := NtfnFrame.linkCallerReply hI2 hL
                    have hI3 := _root_.SeLe4n.Model.linkCallerReply_preserves_objects_invExt
                      _ _ _ _ hI2 hL
                    cases hS4 : storeTcbIpcStateAndMessage s3 receiver .ready
                        (some (blockedSenderMessage s1 sender sTcb)) with
                    | error => rw [hS4] at hStep; simp at hStep
                    | ok s4 =>
                      rw [hS4] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                      obtain ⟨-, rfl⟩ := hStep
                      exact ((F3.trans (NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl)).parts
                        hC2).1
            · rw [ite_eq_right hGr] at hStep
              cases hS2 : storeTcbIpcStateAndMessage s1 sender .ready none with
              | error => rw [hS2] at hStep; simp at hStep
              | ok s2 =>
                rw [hS2] at hStep; simp only at hStep
                have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
                have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
                have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
                have F3 := NtfnFrame.updateTcbKeeping (tid := sender) (f := TCB.inactiveAfterCall true)
                  hI2 (fun x => by unfold TCB.inactiveAfterCall; exact ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)
                have hI3 := SystemState.updateTcb_preserves_objects_invExt s2 sender
                  (TCB.inactiveAfterCall true) hI2
                cases hS4 : storeTcbIpcStateAndMessage (s2.updateTcb sender (TCB.inactiveAfterCall true))
                    receiver .ready (some (blockedSenderMessage s1 sender sTcb)) with
                | error => rw [hS4] at hStep; simp at hStep
                | ok s4 =>
                  rw [hS4] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨-, rfl⟩ := hStep
                  exact ((F3.trans (NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl)).parts
                    hC2).1
          · rw [ite_eq_right Bool.false_ne_true] at hStep
            cases hS2 : storeTcbIpcStateAndMessage s1 sender .ready none with
            | error => rw [hS2] at hStep; simp at hStep
            | ok s2 =>
              rw [hS2] at hStep; simp only at hStep
              have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
              have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
              have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
              have F3 := NtfnFrame.of_agreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks s2 sender)
                (ensureRunnable_objectsRunStep
                  ((((endpointQueuePopHead_runQueueStage hPop hRings).trans
                    (storeTcbIpcStateAndMessage_runQueueStage hS2 rfl)).1.links hObjInv hRQ).2 _)
                  fun x hx => .inr (storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ hI1 hS2 x hx))
              have hI3 : (ensureRunnable s2 sender).objects.invExt :=
                ensureRunnable_objects_invExt s2 sender hI2
              cases hS4 : storeTcbIpcStateAndMessage (ensureRunnable s2 sender)
                  receiver .ready (some (blockedSenderMessage s1 sender sTcb)) with
              | error => rw [hS4] at hStep; simp at hStep
              | ok s4 =>
                rw [hS4] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨-, rfl⟩ := hStep
                exact ((F3.trans (NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl)).parts
                  hC2).1
      | none =>
        rw [hSH] at hStep
        cases hCl : cleanupPreReceiveDonationChecked st receiver with
        | error => rw [hCl] at hStep; simp at hStep
        | ok sC =>
          rw [hCl] at hStep; simp only at hStep
          have FC := NtfnFrame.cleanupPreReceiveDonationChecked hObjInv hCl
          have hIC : sC.objects.invExt := by
            rw [← cleanupPreReceiveDonationChecked_ok_eq_cleanup st sC receiver hCl]
            exact cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hCC := (FC.parts hRings).1
          cases hE : endpointQueueEnqueue endpointId true receiver sC with
          | error => rw [hE] at hStep; simp at hStep
          | ok s1 =>
            rw [hE] at hStep; simp only at hStep
            have hI1 := endpointQueueEnqueue_preserves_objects_invExt _ _ _ _ _ hIC hE
            cases hS : storeTcbIpcStateAndMessage s1 receiver (.blockedOnReceive endpointId) none with
            | error => rw [hS] at hStep; simp at hStep
            | ok s2 =>
              rw [hS] at hStep; simp only at hStep
              have hC2 := waitRingsConsistent_of_endpointEnqueueBlock hCC hIC
                (FC.tcbCodesFit hKeys) (fun x hx => by
                  obtain ⟨y, hy, e⟩ := cleanupPreReceiveDonationChecked_tcb_back hObjInv hCl _ x hx
                  rw [e]; exact hU y hy) hE hS rfl fun _ h => h
              have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS
              cases hG : s2.getTcb? receiver with
              | none =>
                rw [hG] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨-, rfl⟩ := hStep
                exact waitRingsConsistent_removeRunnable_of_waiting (oid := endpointId) hC2
                  fun x hx => by rw [hG] at hx; cases hx
              | some rTcb =>
                rw [hG] at hStep; simp only at hStep
                split at hStep
                · cases hSt : storeObject receiver.toObjId
                      (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId })
                      (s2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                  | error => rw [hSt] at hStep; simp at hStep
                  | ok p =>
                    obtain ⟨⟨⟩, sS⟩ := p
                    rw [hSt] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                    obtain ⟨-, rfl⟩ := hStep
                    have FR := NtfnFrame.recordReplyStasher s2 (SeLe4n.ReplyId.linkCode replyId)
                      receiver hI2
                    have hIR := SystemState.recordReplyStasher_objects_invExt s2
                      (SeLe4n.ReplyId.linkCode replyId) receiver hI2
                    have hTR : (s2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId)
                        receiver).objects[receiver.toObjId]? = some (.tcb rTcb) := by
                      rw [← SystemState.getTcb?_eq_some_iff,
                        SystemState.recordReplyStasher_getTcb? _ _ _ hI2]
                      exact hG
                    have hRI : rTcb.ipcState = .blockedOnReceive endpointId :=
                      storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ hI1 hS rTcb
                        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hG)
                    refine waitRingsConsistent_removeRunnable_of_waiting (oid := endpointId)
                      ((FR.trans (NtfnFrame.storeTcbOver hIR hTR hSt
                        ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)).parts hC2).1
                      fun x hx => ?_
                    rw [SystemState.getTcb?_eq_some_iff,
                      storeObject_objects_eq _ _ _ _ hIR hSt] at hx
                    cases hx; rw [hRI]; rfl
                · cases hStep
    | _ => cases hStep

/-- The server-first link: the caller linked to the server's stashed reply,
the server's stash cleared. -/
theorem NtfnFrame.linkServerStashedReply {st st' : SystemState} {c srv : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : SystemState.linkServerStashedReply c srv st = .ok ((), st')) : NtfnFrame st st' := by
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
      have F1 := NtfnFrame.linkCallerReply hInv hLink
      have hI1 := _root_.SeLe4n.Model.linkCallerReply_preserves_objects_invExt _ _ _ _ hInv hLink
      cases hT : st1.getTcb? srv with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact F1
      | some sTcb =>
        simp only [hT] at h
        exact F1.trans (NtfnFrame.storeTcbOver hI1 ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) h
          ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)

/-- **WS-WQ WQ2.1: a call keeps the wait rings.**  Meeting a waiting receiver
pops it off the endpoint's ring and leaves it ready, and the running caller,
which waits on no ring, is left blocked on the reply or inactive — neither a
ring state; finding none parks the caller on the ring by priority, on the send
side. -/
theorem endpointCall_preserves_waitRingsConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload) (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hCallerOff : ∀ t, st.objects[caller.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    waitRingsConsistent st' := by
  unfold endpointCall at hStep
  cases hO : st.getObject? endpointId with
  | none => rw [hO] at hStep; simp at hStep
  | some o =>
    rw [hO] at hStep
    cases o with
    | endpoint ep =>
      simp only at hStep
      cases hR : ep.recvHead with
      | some r =>
        rw [hR] at hStep; simp only at hStep
        split at hStep
        · cases hPop : endpointQueuePopHead endpointId true st with
          | error => rw [hPop] at hStep; simp at hStep
          | ok x =>
            obtain ⟨receiver, t0, s1⟩ := x
            rw [hPop] at hStep; simp only at hStep
            have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
            have hOff1 := offRing_of_endpointPopHead hObjInv hPop hCallerOff
            cases hS2 : storeTcbIpcStateAndMessage s1 receiver .ready
                (some (sendPayloadMessage st caller payload)) with
            | error => rw [hS2] at hStep; simp at hStep
            | ok s2 =>
              rw [hS2] at hStep; simp only at hStep
              have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
              have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
              have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
              have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
                (storeTcbIpcStateAndMessage_runQueueStage hS2 rfl)).1.links hObjInv hRQ).2
              have F3 := NtfnFrame.of_agreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks s2 receiver)
                (ensureRunnable_objectsRunStep (R2 _)
                  fun x hx => .inr (storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ hI1 hS2 x hx))
              have R3 := ensureRunnable_runQueueRefined receiver R2
              have hI3 := ensureRunnable_objects_invExt s2 receiver hI2
              cases hS4 : storeTcbIpcStateAndMessage (ensureRunnable s2 receiver) caller
                  (.blockedOnReply endpointId) none with
              | error => rw [hS4] at hStep; simp at hStep
              | ok s4 =>
                rw [hS4] at hStep; simp only at hStep
                have F4 := NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl
                have hI4 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI3 hS4
                cases hL : SystemState.linkServerStashedReply caller receiver s4 with
                | error => rw [hL] at hStep; simp at hStep
                | ok p =>
                  obtain ⟨⟨⟩, s5⟩ := p
                  rw [hL] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
                  subst hStep
                  have R5 := ((linkServerStashedReply_runQueueStage hL).1.links hI4
                    fun c => storeTcbIpcStateAndMessage_runQueueRefinedOnCore hI3 hS4 (R3 c)).2
                  exact waitRingsConsistent_removeRunnable _
                    (((F3.trans F4).trans (NtfnFrame.linkServerStashedReply hI4 hL)).parts hC2).1
                    (R5 _)
        · cases hPop : endpointQueuePopHead endpointId true st with
          | error => rw [hPop] at hStep; simp at hStep
          | ok x =>
            obtain ⟨receiver, t0, s1⟩ := x
            rw [hPop] at hStep; simp only at hStep
            have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
            cases hS2 : storeTcbReceiveComplete s1 receiver
                (some (sendPayloadMessage st caller payload)) with
            | error => rw [hS2] at hStep; simp at hStep
            | ok s2 =>
              rw [hS2] at hStep; simp only at hStep
              have hC2 := waitRingsConsistent_of_endpointPopWrite hRings hObjInv hPop
                (receiveComplete_ringFacts _) hS2
              have hI2 : s2.objects.invExt := modifyTcb_preserves_objects_invExt hI1 (by unfold storeTcbReceiveComplete at hS2; exact hS2)
              cases hLk : lookupTcb st caller with
              | none => rw [hLk] at hStep; simp at hStep
              | some _ =>
                rw [hLk] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
                subst hStep
                have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
                  (storeTcbReceiveComplete_runQueueStage hS2)).1.links hObjInv hRQ).2
                have hC3 : waitRingsConsistent (removeRunnable (ensureRunnable s2 receiver) caller) :=
                  waitRingsConsistent_removeRunnable _
                    (waitRingsConsistent_ensureRunnable_of_ready hC2 (R2 _)
                      (storeTcbReceiveComplete_ready hI1 hS2))
                    (ensureRunnable_runQueueRefined receiver R2 _)
                have hI3 := removeRunnable_objects_invExt _ caller
                  (ensureRunnable_objects_invExt s2 receiver hI2)
                exact ((NtfnFrame.updateTcbKeeping (tid := caller)
                  (f := TCB.inactiveAfterCall payload.rewindsCaller) hI3
                  (fun x => by unfold TCB.inactiveAfterCall; exact ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)).parts
                  hC3).1
      | none =>
        rw [hR] at hStep
        cases hE : endpointQueueEnqueue endpointId false caller st with
        | error => rw [hE] at hStep; simp at hStep
        | ok s1 =>
          rw [hE] at hStep; simp only at hStep
          cases hS : storeTcbIpcStateAndMessage s1 caller (.blockedOnCall endpointId) none with
          | error => rw [hS] at hStep; simp at hStep
          | ok s2 =>
            rw [hS] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
            subst hStep
            have hI1 := endpointQueueEnqueue_preserves_objects_invExt _ _ _ _ _ hObjInv hE
            exact waitRingsConsistent_recordSendCap _ _ _ _
              (waitRingsConsistent_removeRunnable_of_waiting (oid := endpointId)
                (waitRingsConsistent_of_endpointEnqueueBlock hRings hObjInv hKeys hU hE hS rfl
                  fun _ h => h)
                fun x hx => by
                  rw [storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ hI1 hS x
                    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)]; rfl)
    | _ => simp at hStep

/-- A thread waiting on no ring before a reply waits on none after it: the
reply makes its target ready from blocked-on-reply, neither a ring state, and
writes no other thread's IPC state. -/
theorem offRing_of_endpointReply {st st' : SystemState} {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) {k : SeLe4n.ObjId}
    (hk : ∀ t, st.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none) :
    ∀ t, st'.objects[k]? = some (.tcb t) → t.ipcState.ringWait? = none := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId' =>
      simp only [hIpc] at hStep
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hO1 := offRing_of_storeIpc hObjInv hStore rfl hk
        have hO2 := offRing_of_objectsAgreeOffRunLinks
          (ensureRunnable_objectsAgreeOffRunLinks st1 target) hO1
        have hI2 : (ensureRunnable st1 target).objects.invExt :=
          ensureRunnable_objects_invExt _ _
            (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hObjInv hStore)
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact hO2
        | some rid =>
          simp only [hRO] at hStep
          intro t hT
          obtain ⟨ty, hy, hI, -⟩ :=
            (removeCallerReplyFrame_tcb_ntfnLinks _ _ target rid hI2 hStep).2 k t hT
          rw [hI]; exact hO2 ty hy

/-- A reply stores threads only at keys that held threads, so every stored
thread's code still fits. -/
theorem tcbCodesFit_of_endpointReply {st st' : SystemState} {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) (hK : tcbCodesFit st) :
    tcbCodesFit st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId' =>
      simp only [hIpc] at hStep
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hK2 := tcbCodesFit_of_objectsAgreeOffRunLinks
          (ensureRunnable_objectsAgreeOffRunLinks st1 target)
          (tcbCodesFit_of_storeIpc hObjInv hStore hK)
        have hI2 : (ensureRunnable st1 target).objects.invExt :=
          ensureRunnable_objects_invExt _ _
            (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hObjInv hStore)
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact hK2
        | some rid =>
          simp only [hRO] at hStep
          intro k t hT
          obtain ⟨ty, hy, -, -⟩ :=
            (removeCallerReplyFrame_tcb_ntfnLinks _ _ target rid hI2 hStep).2 k t hT
          exact hK2 k ty hy

/-- WS-WQ WQ3.3: **the reply keeps every core's run queue refined**: its
store moves no link, its wake is the proven enqueue, and its reply-frame
removal writes a reply and the caller's reply link. -/
theorem endpointReply_runQueueRefined {st st' : SystemState} {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} (hObjInv : st.objects.invExt) (hRQ : st.runQueueRefined)
    (hStep : endpointReply replier target msg st = .ok ((), st')) : st'.runQueueRefined := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId' =>
      simp only [hIpc] at hStep
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have R2 := ensureRunnable_runQueueRefined target
          fun c => storeTcbIpcStateAndMessage_runQueueRefinedOnCore hObjInv hStore (hRQ c)
        have hI2 : (ensureRunnable st1 target).objects.invExt :=
          ensureRunnable_objects_invExt _ _
            (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hObjInv hStore)
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact R2
        | some rid =>
          simp only [hRO] at hStep
          exact ((removeCallerReplyFrame_runQueueStage hStep).1.links hI2 R2).2

/-- WS-WQ WQ3.3: **a thread on no run queue before a reply is on none after
it**, unless it is the thread the reply wakes: the store and the reply-frame
removal move no run core, and the wake moves only the woken thread's. -/
theorem endpointReply_keeps_unqueued {st st' : SystemState} {replier target u : SeLe4n.ThreadId}
    {msg : IpcMessage} (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) (hne : u ≠ target)
    (hU : ∀ x, st.objects[u.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    ∀ x, st'.objects[u.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode := by
  have hk : u.toObjId ≠ target.toObjId := fun e => hne (SeLe4n.ThreadId.toObjId_injective _ _ e)
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId' =>
      simp only [hIpc] at hStep
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hU2 : ∀ x, (ensureRunnable st1 target).objects[u.toObjId]? = some (.tcb x) →
            Concurrency.numCores ≤ x.runCoreCode := by
          intro x hx
          have e := ensureRunnable_runCoreCode_ne st1 target u hne
          rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hx] at e
          unfold storeTcbIpcStateAndMessage at hStore
          obtain ⟨-, -, -, -, hO⟩ := modifyTcb_objects hObjInv hStore
          cases hy : st1.getTcb? u with
          | none => rw [hy] at e; cases e
          | some y =>
            rw [hy] at e
            simp only [Option.map_some, Option.some.injEq] at e
            rw [SystemState.getTcb?_eq_some_iff, hO _ hk] at hy
            rw [e]; exact hU y hy
        have hI2 : (ensureRunnable st1 target).objects.invExt :=
          ensureRunnable_objects_invExt _ _
            (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hObjInv hStore)
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact hU2
        | some rid =>
          simp only [hRO] at hStep
          intro x hx
          obtain ⟨y, hy, -, -, -, e⟩ :=
            (removeCallerReplyFrame_tcb_ntfnLinks _ _ target rid hI2 hStep).2 _ x hx
          rw [e]; exact hU2 y hy

/-- **WS-WQ WQ2.1: a reply-receive keeps the wait rings**: the reply leg
(`endpointReply_preserves_waitRingsConsistent`), then the receive, whose
receiver still waits on no ring. -/
theorem endpointReplyRecv_preserves_waitRingsConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hRecvOff : ∀ t, st.objects[receiver.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[receiver.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hNe : receiver ≠ replyTarget)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    waitRingsConsistent st' := by
  rw [endpointReplyRecv_eq_reply_then_receive] at hStep
  cases hR : endpointReply receiver replyTarget msg st with
  | error => rw [hR] at hStep; simp at hStep
  | ok p =>
    obtain ⟨⟨⟩, s3⟩ := p
    rw [hR] at hStep; simp only at hStep
    cases hRv : endpointReceiveDual endpointId receiver replyId s3 with
    | error => rw [hRv] at hStep; simp at hStep
    | ok q =>
      obtain ⟨snd, s4⟩ := q
      rw [hRv] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      subst hStep
      exact endpointReceiveDual_preserves_waitRingsConsistent endpointId receiver snd replyId s3 _
        (endpointReply_preserves_waitRingsConsistent _ _ _ _ _ hRings hObjInv (hRQ _) hR)
        (endpointReply_preserves_objects_invExt _ _ _ _ _ hObjInv hR)
        (tcbCodesFit_of_endpointReply hObjInv hR hKeys)
        (offRing_of_endpointReply hObjInv hR hRecvOff)
        (endpointReply_runQueueRefined hObjInv hRQ hR)
        (endpointReply_keeps_unqueued hObjInv hR hNe hU) hRv

/-- A capability transfer rewrites CNodes alone, and a thread's slot links at
most: every ring holder and every thread's ring fields are kept. -/
theorem NtfnFrame.receiveTransferCaps
    {req : Option (Capability × Array SeLe4n.CPtr)} {endpointId : Option SeLe4n.ObjId}
    {target? : Option (TCB × Option CSpaceAddr)} {st st' : SystemState}
    {summary : CapTransferSummary} (hObjInv : st.objects.invExt)
    (h : receiveTransferCaps req endpointId target? st = .ok (summary, st')) :
    NtfnFrame st st' := by
  have hC := fun oid => receiveTransferCaps_object_cases oid hObjInv h
  have kept : ∀ {t t' : TCB}, t'.withoutLinks = t.withoutLinks → tcbNtfnFieldsKept t' t := by
    intro t t' e
    have hI : t'.ipcState = t.ipcState := by have := congrArg TCB.ipcState e; exact this
    have hP : t'.ringLinks = t.ringLinks := by have := congrArg TCB.ringLinks e; exact this
    have hN : t'.priority = t.priority := by have := congrArg TCB.priority e; exact this
    have hB : t'.timeoutBudget = t.timeoutBudget := by
      have := congrArg TCB.timeoutBudget e; exact this
    have hC : t'.runCoreCode = t.runCoreCode := by have := congrArg TCB.runCoreCode e; exact this
    exact ⟨.of_eq hI, .of_ringLinks hP hC, hN, hB⟩
  refine ⟨fun k o hH => ?_, fun k ty hy => ?_, fun k tx hx => ?_⟩
  · rcases hC k with (e | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩) | ⟨-, -, -, ⟨cn, h1⟩, cn', h2⟩
    · rw [e]
    all_goals
      rw [h1, h2]; constructor <;> intro hE <;> cases hE <;>
        simp [KernelObject.isRingHolder] at hH
  · rcases hC k with (e | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, eT⟩) | ⟨-, -, -, ⟨cn, h1⟩, cn', h2⟩
    · exact ⟨ty, by rw [e]; exact hy, .refl ty⟩
    · rw [h1] at hy; cases hy
    · rw [h1] at hy; cases hy; exact ⟨t', h2, kept eT⟩
    · rw [h1] at hy; cases hy
  · rcases hC k with (e | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, eT⟩) | ⟨-, -, -, ⟨cn, h1⟩, cn', h2⟩
    · exact ⟨tx, by rw [← e]; exact hx, .refl tx⟩
    · rw [h2] at hx; cases hx
    · rw [h2] at hx; cases hx; exact ⟨t, h1, kept eT⟩
    · rw [h2] at hx; cases hx

/-- **WS-WQ WQ2.1**: the capability-transferring send keeps the wait rings. -/
theorem endpointSendDualWithCaps_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st) (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[sender.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hStep : endpointSendDualWithCaps endpointId sender payload st = .ok (summary, st')) :
    waitRingsConsistent st' := by
  unfold endpointSendDualWithCaps at hStep
  cases hS : endpointSendDual endpointId sender payload st with
  | error => rw [hS] at hStep; simp at hStep
  | ok p =>
    obtain ⟨⟨⟩, s1⟩ := p
    rw [hS] at hStep; simp only at hStep
    have hC1 := endpointSendDual_preserves_waitRingsConsistent _ _ _ _ _ hRings hObjInv hKeys hRQ hU hS
    have hI1 := endpointSendDual_preserves_objects_invExt _ _ _ _ _ hObjInv hS
    split at hStep
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.2]; exact hC1
    · split at hStep
      · exact ((NtfnFrame.receiveTransferCaps hI1 hStep).parts hC1).1
      · cases hStep

/-- **WS-WQ WQ2.1**: the capability-transferring call keeps the wait rings. -/
theorem endpointCallWithCaps_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hCallerOff : ∀ t, st.objects[caller.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hStep : endpointCallWithCaps endpointId caller payload st = .ok (summary, st')) :
    waitRingsConsistent st' := by
  unfold endpointCallWithCaps at hStep
  cases hS : endpointCall endpointId caller payload st with
  | error => rw [hS] at hStep; simp at hStep
  | ok p =>
    obtain ⟨⟨⟩, s1⟩ := p
    rw [hS] at hStep; simp only at hStep
    have hC1 := endpointCall_preserves_waitRingsConsistent _ _ _ _ _ hRings hObjInv hKeys hCallerOff hRQ hU hS
    have hI1 := endpointCall_preserves_objects_invExt _ _ _ _ _ hObjInv hS
    split at hStep
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.2]; exact hC1
    · split at hStep
      · exact ((NtfnFrame.receiveTransferCaps hI1 hStep).parts hC1).1
      · cases hStep

/-- **WS-WQ WQ2.1**: the capability-transferring receive keeps the wait rings. -/
theorem endpointReceiveDualWithCaps_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hRecvOff : ∀ t, st.objects[receiver.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[receiver.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st =
      .ok ((senderId, summary), st')) :
    waitRingsConsistent st' := by
  unfold endpointReceiveDualWithCaps at hStep
  cases hS : endpointReceiveDual endpointId receiver replyId st with
  | error => rw [hS] at hStep; simp at hStep
  | ok p =>
    obtain ⟨snd, s1⟩ := p
    rw [hS] at hStep; simp only at hStep
    have hC1 := endpointReceiveDual_preserves_waitRingsConsistent _ _ _ _ _ _ hRings hObjInv hKeys
      hRecvOff hRQ hU hS
    have hI1 := endpointReceiveDual_preserves_objects_invExt _ _ _ _ _ _ hObjInv hS
    split at hStep
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.2]; exact hC1
    · cases hT : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
          (receiverCapTarget? st receiver) s1 with
      | error => rw [hT] at hStep; simp at hStep
      | ok q =>
        obtain ⟨sm, s2⟩ := q
        rw [hT] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
        rw [← hStep.2]
        exact ((NtfnFrame.receiveTransferCaps hI1 hT).parts hC1).1

/-- WS-WQ WQ3.3: **the wake of a ready thread is a run write**, from a state
whose run queues are refined. -/
theorem wakeThread_objectsRunStep_of_ready {s : SystemState} {r : SeLe4n.ThreadId}
    (ec : Concurrency.CoreId) (hR : s.runQueueRefined)
    (hRdy : ∀ x, s.objects[r.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    (wakeThread s r ec).1.objectsRunStep s := by
  rw [wakeThread_state_eq_enqueue]
  cases hT : s.getTcb? r with
  | some tcb =>
    exact enqueueRunnableOnCore_objectsRunStep_of_ready _ _ r tcb hT
      (hRdy tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)) (hR _)
  | none =>
    unfold enqueueRunnableOnCore
    rw [SystemState.getTcbWitnessed?_eq_none hT]
    exact .refl _

/-- WS-WQ WQ3.3: the wake of a ready thread keeps the rings. -/
theorem waitRingsConsistent_wakeThread_of_ready {s : SystemState} {r : SeLe4n.ThreadId}
    (ec : Concurrency.CoreId) (hC : waitRingsConsistent s) (hInv : s.objects.invExt)
    (hR : s.runQueueRefined)
    (hRdy : ∀ x, s.objects[r.toObjId]? = some (.tcb x) → x.ipcState = .ready) :
    waitRingsConsistent (wakeThread s r ec).1 := by
  cases hT : s.getTcb? r with
  | some tcb =>
    exact waitRingsConsistent_of_objectsAgreeOffRunLinks
      (wakeThread_objectsAgreeOffRunLinks_of_ready s r ec tcb hT
        (hRdy tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)) hInv)
      (wakeThread_objectsRunStep_of_ready ec hR hRdy) hC
  | none =>
    rw [wakeThread_state_eq_enqueue]
    unfold enqueueRunnableOnCore
    rw [SystemState.getTcbWitnessed?_eq_none hT]
    exact hC

/-- WS-WQ WQ3.3: core `c`'s dequeue keeps the rings, from a state whose run
queue on `c` is refined. -/
theorem waitRingsConsistent_removeRunnableOnCore {s : SystemState} (t : SeLe4n.ThreadId)
    (c : Concurrency.CoreId) (hC : waitRingsConsistent s) (hR : s.runQueueRefinedOnCore c) :
    waitRingsConsistent (removeRunnableOnCore s t c) :=
  waitRingsConsistent_of_objectsAgreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)
    (SystemState.runDescheduleOnCore_objectsRunStep t hR) hC

/-- WS-WQ WQ3.3: the wake keeps every core's run queue refined. -/
theorem wakeThread_runQueueRefined {s : SystemState} {r : SeLe4n.ThreadId}
    (ec : Concurrency.CoreId) (hInv : s.objects.invExt) (hR : s.runQueueRefined) :
    (wakeThread s r ec).1.runQueueRefined := by
  rw [wakeThread_state_eq_enqueue]; exact enqueueRunnableOnCore_runQueueRefined _ _ hInv hR

/-- A wake of a thread just made ready writes its run-queue links alone. -/
theorem NtfnFrame.wakeReady {st st' : SystemState} {r : SeLe4n.ThreadId}
    {ipc : ThreadIpcState} {msg : Option IpcMessage} (ec : Concurrency.CoreId) (hInv : st.objects.invExt)
    (hS : storeTcbIpcStateAndMessage st r ipc msg = .ok st') (hReady : ipc = .ready)
    (hR : st'.runQueueRefined) :
    NtfnFrame st' (wakeThread st' r ec).1 := by
  have hI' := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hInv hS
  unfold storeTcbIpcStateAndMessage at hS
  obtain ⟨t0, -, -, hT1, -⟩ := modifyTcb_objects hInv hS
  exact .of_agreeOffRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st' r ec _
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT1)
    (by rw [TCB.ipcState_setIpcState, hReady]) hI')
    (wakeThread_objectsRunStep_of_ready ec hR fun x hx => by
      rw [hT1] at hx; cases hx; rw [TCB.ipcState_setIpcState, hReady])

/-- **WS-WQ WQ2.1**: the per-core send keeps the wait rings, arm by arm as the
reference send (`endpointSendDual_preserves_waitRingsConsistent`): the
receiver's wake and the sender's deschedule are run writes on refined queues. -/
theorem endpointSendDualOnCore_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st) (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[sender.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    waitRingsConsistent (endpointSendDualOnCore endpointId sender payload executingCore st).1 := by
  unfold endpointSendDualOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hRings
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hE : endpointQueueEnqueue endpointId false sender st with
      | error => exact hRings
      | ok s1 =>
        simp only
        cases hS : storeTcbIpcStateAndMessage s1 sender (.blockedOnSend endpointId) none with
        | error => exact hRings
        | ok s2 =>
          simp only
          have hI1 := endpointQueueEnqueue_preserves_objects_invExt _ _ _ _ _ hObjInv hE
          exact waitRingsConsistent_recordSendCap _ _ _ _
            (waitRingsConsistent_removeRunnableOnCore _ _
              (waitRingsConsistent_of_endpointEnqueueBlock hRings hObjInv hKeys hU hE hS rfl
                fun _ h => h)
              (storeTcbIpcStateAndMessage_runQueueRefinedOnCore hI1 hS
                (((endpointQueueEnqueue_runQueueStage hE hRings hU).1.links hObjInv hRQ).2 _)))
    | some rHd =>
      simp only
      cases hT : st.getTcb? sender with
      | none => exact hRings
      | some _ =>
        simp only
        cases hPop : endpointQueuePopHead endpointId true st with
        | error => exact hRings
        | ok x =>
          obtain ⟨receiver, t0, s1⟩ := x
          simp only
          cases hS2 : storeTcbReceiveComplete s1 receiver
              (some (sendPayloadMessage st sender payload)) with
          | error => exact hRings
          | ok s2 =>
            simp only
            have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
            have hI2 : s2.objects.invExt := modifyTcb_preserves_objects_invExt hI1
              (by unfold storeTcbReceiveComplete at hS2; exact hS2)
            exact waitRingsConsistent_wakeThread_of_ready executingCore
              (waitRingsConsistent_of_endpointPopWrite hRings hObjInv hPop
                (receiveComplete_ringFacts _) hS2) hI2
              (((endpointQueuePopHead_runQueueStage hPop hRings).trans
                (storeTcbReceiveComplete_runQueueStage hS2)).1.links hObjInv hRQ).2
              (storeTcbReceiveComplete_ready hI1 hS2)

/-- The migrated pre-receive cleanup stores threads only at keys that held
threads. -/
theorem tcbCodesFit_of_cleanupPreReceiveDonationMigrated {st st' : SystemState}
    {receiver : SeLe4n.ThreadId} (hObjInv : st.objects.invExt)
    (h : cleanupPreReceiveDonationMigrated st receiver = .ok st') (hK : tcbCodesFit st) :
    tcbCodesFit st' := by
  obtain ⟨stClean, hC, rfl⟩ := cleanupPreReceiveDonationMigrated_ok_decompose h
  have hK1 := (NtfnFrame.cleanupPreReceiveDonationChecked hObjInv hC).tcbCodesFit hK
  intro k x hx
  exact hK1 k x ((preReceiveReturnMigration_tcbsAlike st _ receiver k x).mpr hx)

/-- **WS-WQ WQ2.1**: the per-core receive keeps the wait rings, arm by arm as
the reference receive (`endpointReceiveDual_preserves_waitRingsConsistent`). -/
theorem endpointReceiveDualOnCore_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (executingCore : Concurrency.CoreId) (st : SystemState)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hRecvOff : ∀ t, st.objects[receiver.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[receiver.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    waitRingsConsistent
      (endpointReceiveDualOnCore endpointId receiver replyId executingCore st).1 := by
  unfold endpointReceiveDualOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hRings
  | some ep =>
    simp only
    cases hSH : ep.sendHead with
    | some _ =>
      simp only
      cases hPop : endpointQueuePopHead endpointId false st with
      | error => exact hRings
      | ok r =>
        obtain ⟨sender, sTcb, s1⟩ := r
        simp only
        have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
        have hOff1 := offRing_of_endpointPopHead hObjInv hPop hRecvOff
        split
        · simp only [↓reduceIte]
          split
          · split
            · exact hRings
            · cases hS2 : storeTcbIpcStateAndMessage s1 sender (.blockedOnReply endpointId) none with
              | error => exact hRings
              | ok s2 =>
                simp only
                have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
                have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
                have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
                cases replyId with
                | none => exact hRings
                | some rid =>
                  simp only
                  cases hL : SystemState.linkCallerReply sender rid s2 with
                  | error => exact hRings
                  | ok p =>
                    obtain ⟨⟨⟩, s3⟩ := p
                    simp only
                    have F3 := NtfnFrame.linkCallerReply hI2 hL
                    have hI3 := _root_.SeLe4n.Model.linkCallerReply_preserves_objects_invExt
                      _ _ _ _ hI2 hL
                    split
                    · rename_i s4 hS4
                      exact ((F3.trans (NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl)).parts
                        hC2).1
                    · exact hRings
          · cases hS2 : storeTcbIpcStateAndMessage s1 sender .ready none with
            | error => exact hRings
            | ok s2 =>
              simp only
              have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
              have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
              have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
              have F3 := NtfnFrame.updateTcbKeeping (tid := sender) (f := TCB.inactiveAfterCall true)
                hI2 (fun x => by unfold TCB.inactiveAfterCall; exact ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)
              have hI3 := SystemState.updateTcb_preserves_objects_invExt s2 sender
                (TCB.inactiveAfterCall true) hI2
              split
              · rename_i s4 hS4
                exact ((F3.trans (NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl)).parts
                  hC2).1
              · exact hRings
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hS2 : storeTcbIpcStateAndMessage s1 sender .ready none with
          | error => exact hRings
          | ok s2 =>
            simp only
            have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
            have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
            have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
            have F3 := NtfnFrame.wakeReady executingCore hI1 hS2 rfl
              ((((endpointQueuePopHead_runQueueStage hPop hRings).trans
                (storeTcbIpcStateAndMessage_runQueueStage hS2 rfl)).1.links hObjInv hRQ).2)
            have hI3 := wakeThread_preserves_objects_invExt s2 sender executingCore hI2
            split
            · rename_i s4 hS4
              exact ((F3.trans (NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl)).parts
                hC2).1
            · exact hRings
    | none =>
      simp only
      cases hCl : cleanupPreReceiveDonationMigrated st receiver with
      | error => exact hRings
      | ok sC =>
        simp only
        have hIC : sC.objects.invExt :=
          cleanupPreReceiveDonationMigrated_preserves_objects_invExt _ _ _ hObjInv hCl
        have hCC := cleanupPreReceiveDonationMigrated_waitRingsConsistent hObjInv hRings hCl
        cases hE : endpointQueueEnqueue endpointId true receiver sC with
        | error => exact hRings
        | ok s1 =>
          simp only
          have hI1 := endpointQueueEnqueue_preserves_objects_invExt _ _ _ _ _ hIC hE
          cases hS : storeTcbIpcStateAndMessage s1 receiver (.blockedOnReceive endpointId) none with
          | error => exact hRings
          | ok s2 =>
            simp only
            have hC2 := waitRingsConsistent_of_endpointEnqueueBlock hCC hIC
              (tcbCodesFit_of_cleanupPreReceiveDonationMigrated hObjInv hCl hKeys) (fun x hx => by
                obtain ⟨y, hy, e⟩ := cleanupPreReceiveDonationMigrated_tcb_back hObjInv hCl _ x hx
                rw [e]; exact hU y hy) hE hS rfl fun _ h => h
            have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS
            have hRI : ∀ x, s2.getTcb? receiver = some x →
                x.ipcState.ringWait? = some endpointId := fun x hx => by
              rw [storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ hI1 hS x
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)]; rfl
            cases hG : s2.getTcb? receiver with
            | none =>
              simp only
              exact waitRingsConsistent_removeRunnableOnCore_of_waiting (oid := endpointId) _ hC2
                fun x hx => by rw [hG] at hx; cases hx
            | some rTcb =>
              simp only
              split
              · cases hSt : storeObject receiver.toObjId
                    (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId })
                    (s2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error => exact hRings
                | ok p =>
                  obtain ⟨⟨⟩, sS⟩ := p
                  simp only
                  have FR := NtfnFrame.recordReplyStasher s2 (SeLe4n.ReplyId.linkCode replyId)
                    receiver hI2
                  have hIR := SystemState.recordReplyStasher_objects_invExt s2
                    (SeLe4n.ReplyId.linkCode replyId) receiver hI2
                  have hTR : (s2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId)
                      receiver).objects[receiver.toObjId]? = some (.tcb rTcb) := by
                    rw [← SystemState.getTcb?_eq_some_iff,
                      SystemState.recordReplyStasher_getTcb? _ _ _ hI2]
                    exact hG
                  refine waitRingsConsistent_removeRunnableOnCore_of_waiting (oid := endpointId) _
                    ((FR.trans (NtfnFrame.storeTcbOver hIR hTR hSt
                      ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)).parts hC2).1
                    fun x hx => ?_
                  rw [SystemState.getTcb?_eq_some_iff,
                    storeObject_objects_eq _ _ _ _ hIR hSt] at hx
                  cases hx; exact hRI rTcb hG
              · exact hRings

/-- **WS-WQ WQ2.1: the per-core call keeps the wait rings**, arm by arm as the
reference call (`endpointCall_preserves_waitRingsConsistent`), with the
receiver's wake and the caller's deschedule writing run-queue links alone. -/
theorem endpointCallOnCore_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hCallerOff : ∀ t, st.objects[caller.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none)
    (hRQ : st.runQueueRefined)
    (hU : ∀ x, st.objects[caller.toObjId]? = some (.tcb x) → Concurrency.numCores ≤ x.runCoreCode) :
    waitRingsConsistent (endpointCallOnCore endpointId caller payload executingCore st).1 := by
  unfold endpointCallOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact hRings
  | some ep =>
    simp only
    cases hHead : ep.recvHead with
    | none =>
      simp only
      cases hE : endpointQueueEnqueue endpointId false caller st with
      | error => exact hRings
      | ok s1 =>
        simp only
        cases hS : storeTcbIpcStateAndMessage s1 caller (.blockedOnCall endpointId) none with
        | error => exact hRings
        | ok s2 =>
          simp only
          have hI1 := endpointQueueEnqueue_preserves_objects_invExt _ _ _ _ _ hObjInv hE
          exact waitRingsConsistent_recordSendCap _ _ _ _
            (waitRingsConsistent_removeRunnableOnCore_of_waiting (oid := endpointId) _
              (waitRingsConsistent_of_endpointEnqueueBlock hRings hObjInv hKeys hU hE hS rfl
                fun _ h => h)
              fun x hx => by
                rw [storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ hI1 hS x
                  ((SystemState.getTcb?_eq_some_iff _ _ _).mp hx)]; rfl)
    | some rHd =>
      simp only
      split
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error => exact hRings
        | ok x =>
          obtain ⟨receiver, t0, s1⟩ := x
          simp only
          have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
          have hOff1 := offRing_of_endpointPopHead hObjInv hPop hCallerOff
          cases hS2 : storeTcbIpcStateAndMessage s1 receiver .ready
              (some (sendPayloadMessage st caller payload)) with
          | error => exact hRings
          | ok s2 =>
            simp only
            have hC2 := waitRingsConsistent_of_endpointPopStore hRings hObjInv hPop hS2 rfl
            have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS2
            have hOff2 := offRing_of_storeIpc hI1 hS2 rfl hOff1
            have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
              (storeTcbIpcStateAndMessage_runQueueStage hS2 rfl)).1.links hObjInv hRQ).2
            have F3 := NtfnFrame.wakeReady executingCore hI1 hS2 rfl R2
            have hI3 := wakeThread_preserves_objects_invExt s2 receiver executingCore hI2
            have R3 := wakeThread_runQueueRefined (r := receiver) executingCore hI2 R2
            cases hS4 : storeTcbIpcStateAndMessage (wakeThread s2 receiver executingCore).1 caller
                (.blockedOnReply endpointId) none with
            | error => exact hRings
            | ok s4 =>
              simp only
              have F4 := NtfnFrame.storeIpcOffRing hI3 hS4 (F3.offRing hOff2) rfl
              have hI4 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI3 hS4
              cases hL : SystemState.linkServerStashedReply caller receiver s4 with
              | error => exact hRings
              | ok p =>
                obtain ⟨⟨⟩, s5⟩ := p
                simp only
                have R5 := ((linkServerStashedReply_runQueueStage hL).1.links hI4
                  fun c => storeTcbIpcStateAndMessage_runQueueRefinedOnCore hI3 hS4 (R3 c)).2
                exact waitRingsConsistent_removeRunnableOnCore _ _
                  (((F3.trans F4).trans (NtfnFrame.linkServerStashedReply hI4 hL)).parts hC2).1
                  (R5 _)
      · cases hPop : endpointQueuePopHead endpointId true st with
        | error => exact hRings
        | ok x =>
          obtain ⟨receiver, t0, s1⟩ := x
          simp only
          have hI1 := endpointQueuePopHead_preserves_objects_invExt _ _ _ _ _ _ hObjInv hPop
          cases hS2 : storeTcbReceiveComplete s1 receiver
              (some (sendPayloadMessage st caller payload)) with
          | error => exact hRings
          | ok s2 =>
            simp only
            have hC2 := waitRingsConsistent_of_endpointPopWrite hRings hObjInv hPop
              (receiveComplete_ringFacts _) hS2
            have hS2' := hS2
            unfold storeTcbReceiveComplete at hS2'
            have hI2 : s2.objects.invExt := modifyTcb_preserves_objects_invExt hI1 hS2'
            obtain ⟨t1, -, -, hT1, -⟩ := modifyTcb_objects hI1 hS2'
            cases hLk : lookupTcb st caller with
            | none => exact hRings
            | some _ =>
              simp only
              have R2 := (((endpointQueuePopHead_runQueueStage hPop hRings).trans
                (storeTcbReceiveComplete_runQueueStage hS2)).1.links hObjInv hRQ).2
              have hC3 : waitRingsConsistent
                  (removeRunnableOnCore (wakeThread s2 receiver executingCore).1 caller
                    executingCore) :=
                waitRingsConsistent_removeRunnableOnCore _ _
                  (waitRingsConsistent_wakeThread_of_ready executingCore hC2 hI2 R2
                    fun x hx => by rw [hT1] at hx; cases hx; exact TCB.ipcState_setIpcState _ _)
                  (wakeThread_runQueueRefined executingCore hI2 R2 _)
              have hI3 := removeRunnableOnCore_objects_invExt _ caller executingCore
                (wakeThread_preserves_objects_invExt s2 receiver executingCore hI2)
              exact ((NtfnFrame.updateTcbKeeping (tid := caller)
                (f := TCB.inactiveAfterCall payload.rewindsCaller) hI3
                (fun x => by unfold TCB.inactiveAfterCall; exact ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)).parts
                hC3).1

/-! ## The reply step of a reply-receive

The reply leg, the donation pop, the reply's capability transfer and the
caller's answer each write scheduling-context bindings, replies, a thread's
saved frame or run-queue links, and none of what a ring reads: each is a
`NtfnFrame`, so the rings the receive leg reads are the rings of the entry. -/

/-- A step that keeps the object store is a frame. -/
theorem NtfnFrame.ofObjectsEq {st st' : SystemState} (h : st'.objects = st.objects) :
    NtfnFrame st st' :=
  .of_reach (.of_objects_eq h)

/-- **WS-WQ WQ2.1**: the per-core reply keeps the wait rings, arm by arm as the
reference reply (`endpointReply_preserves_waitRingsConsistent`): the target's
store leaves it ready, its wake is a run write on refined queues, and the
reply-frame removal keeps every ring. -/
theorem endpointReplyOnCore_preserves_waitRingsConsistent
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage) (executingCore : Concurrency.CoreId)
    (st : SystemState) (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hRQ : st.runQueueRefined) :
    waitRingsConsistent (endpointReplyOnCore replier target msg executingCore st).1 := by
  unfold endpointReplyOnCore
  split
  · exact hRings
  cases hLookup : lookupTcb st target with
  | none => exact hRings
  | some tcb =>
    simp only
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup]
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => exact hRings
    | blockedOnReply e =>
      simp only
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error => exact hRings
      | ok st1 =>
        simp only
        have hC1 := storeTcbIpcStateAndMessage_preserves_waitRingsConsistent
          st st1 target .ready (some msg) hRings hObjInv hStore
          (fun t hT => by
            rw [lookupTcb_some_objects st target tcb hLookup] at hT; cases hT
            rw [hIpc]; rfl) rfl
        have hI1 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hObjInv hStore
        have hMid := waitRingsConsistent_wakeThread_of_ready executingCore hC1 hI1
          (fun c => storeTcbIpcStateAndMessage_runQueueRefinedOnCore hObjInv hStore (hRQ c))
          (storeTcbIpcStateAndMessage_ipcState_eq _ _ _ _ _ hObjInv hStore)
        cases hRO : tcb.replyObject with
        | none => exact hRings
        | some rid =>
          simp only
          split
          · rename_i st2 hRm
            exact removeCallerReplyFrame_preserves_waitRingsConsistent _ _ target rid hMid
              (wakeThread_preserves_objects_invExt _ _ _ hI1) hRm
          · exact hRings

/-- The pop of a context no thread holds: a context, replies and the
recipient's binding. -/
theorem NtfnFrame.ofReturnUnheld {st st' : SystemState} {s : SeLe4n.SchedContextId}
    {c : SeLe4n.ThreadId} {n : Option SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (hPop : returnUnheldSchedContext st s c n = .ok st') : NtfnFrame st st' := by
  obtain ⟨tF, tB⟩ := returnUnheldSchedContext_tcb_rewrite hInv hPop
  exact ⟨fun k o hH => returnUnheldSchedContext_holder_iff hInv hPop k o hH,
    fun k ty hy => let ⟨tx, hx, hR⟩ := tF k ty hy; ⟨tx, hx, .of_bindingRewrite hR⟩,
    fun k tx hx => let ⟨ty, hy, hR⟩ := tB k tx hx; ⟨ty, hy, .of_bindingRewrite hR⟩⟩

/-- The sever: a context and replies, no thread. -/
theorem NtfnFrame.ofSeverUnheld {st st' : SystemState} {s : SeLe4n.SchedContextId}
    {n : Option SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (hPop : severUnheldSchedContext st s n = .ok st') : NtfnFrame st st' := by
  obtain ⟨-, -, -, -, -, -, tBwd, tFwd, -, -⟩ := severUnheldSchedContext_objects hInv hPop
  exact ⟨fun k o hH => severUnheldSchedContext_holder_iff hInv hPop k o hH,
    fun k ty hy => ⟨ty, tFwd k ty hy, .refl ty⟩, fun k tx hx => ⟨tx, tBwd k tx hx, .refl tx⟩⟩

/-- The settle of a returned context: release fields and queues alone. -/
theorem NtfnFrame.ofSettle (st : SystemState) (c : Concurrency.CoreId) (s : SeLe4n.SchedContextId) :
    NtfnFrame st (SchedContextOps.settleReturnedContext st c s) :=
  .of_reach (.of_agreeOffReleaseLinks (SchedContextOps.settleReturnedContext_agree st c s))

/-- The pop at a head no thread holds, and its settle. -/
theorem NtfnFrame.ofPopUnheld {st st' : SystemState} {rid : SeLe4n.ReplyId}
    {target : SeLe4n.ThreadId} {home : Concurrency.CoreId} (hInv : st.objects.invExt)
    (h : popUnheldReplyHead st rid target home = .ok st') : NtfnFrame st st' := by
  rcases popUnheldReplyHead_objects_frame h with ⟨-, rfl⟩ | ⟨_, _, _, -, -, hP, rfl⟩ |
      ⟨_, _, -, -, hS⟩
  · exact .refl _
  · exact (ofReturnUnheld hInv hP).trans (ofSettle _ _ _)
  · exact ofSeverUnheld hInv hS

/-- The held pop, its outer caller resolved: a pop frame. -/
theorem NtfnFrame.ofKeepResolved {st st' : SystemState} {holder : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} (hInv : st.objects.invExt)
    (h : keepDonatedSchedContextResolved st holder scId = .ok st') : NtfnFrame st st' := by
  obtain ⟨_, -, hK⟩ := keepDonatedSchedContextResolved_ok_decompose h
  exact .of_donationPopFrame (keepDonatedSchedContext_donationPopFrame hInv hK)

/-- The donation return, its outer caller resolved: a pop frame. -/
theorem NtfnFrame.ofReturnResolved {st st' : SystemState} {holder : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {target : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : returnDonatedSchedContextResolved st holder scId target = .ok st') : NtfnFrame st st' := by
  obtain ⟨_, -, hR⟩ := returnDonatedSchedContextResolved_ok_decompose h
  exact .of_donationPopFrame (returnDonatedSchedContext_donationPopFrame hInv hR)

/-- A delivered frame staged in a thread's saved registers. -/
theorem NtfnFrame.ofDeliveredFrame (S : SystemState) (p : SeLe4n.ThreadId)
    (fr : Architecture.SyscallReturnFrame) (ws : List Architecture.PhysicalWrite) (hInv : S.objects.invExt) :
    NtfnFrame S (Architecture.recordPhysicalWrites (Architecture.writeDeliveredFrameToTcb S p fr) ws) :=
  (updateTcbKeeping (tid := p) (f := (·.withDeliveredFrame fr)) hInv
    (fun _ => ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)).trans (ofObjectsEq rfl)

/-- **The reply-receive's donation pop** (seL4-MCS's `reply_pop`): a pop frame,
with the returned context settled, or the pop at an unheld head. -/
theorem NtfnFrame.ofReplyRecvPop {rid : SeLe4n.ReplyId} {target : SeLe4n.ThreadId}
    {st st' : SystemState} {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)}
    (hInv : st.objects.invExt) (h : replyRecvPopDonation rid target st = .ok (r, st')) :
    NtfnFrame st st' := by
  unfold replyRecvPopDonation at h
  split at h
  case h_2 =>
    split at h
    · cases h
    · rename_i hPop; cases h; exact ofPopUnheld hInv hPop
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | (cases h; exact .refl _)
    | (cases h; done)
    | (cases h; exact ofKeepResolved hInv (by assumption))
    | (cases h; exact (ofReturnResolved hInv (by assumption)).trans (ofSettle _ _ _))

/-- **The caller's answer** (seL4's `doReplyTransfer` tail): the staged frame and
the restart rewrite the caller's saved registers; the abandon deschedules it and
marks it inactive.  None moves a ring field. -/
theorem NtfnFrame.ofAnswerCaller (answer : Option Architecture.FaultReplyOutcome)
    (S : SystemState) (p : SeLe4n.ThreadId) (capInfo : Nat) (hInv : S.objects.invExt)
    (hR : S.runQueueRefined) :
    NtfnFrame S (replyRecvAnswerCaller answer S p capInfo) := by
  cases answer with
  | none =>
    show NtfnFrame S (Architecture.stageDeliveredMessage S p capInfo)
    unfold Architecture.stageDeliveredMessage
    split
    · split
      · split
        · exact NtfnFrame.ofDeliveredFrame _ _ _ _ hInv
        · exact .refl _
      · exact .refl _
    · exact .refl _
  | some o =>
    cases o with
    | restart frame =>
      exact NtfnFrame.updateTcbKeeping (tid := p) hInv (fun _ => ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩)
    | abandon =>
      show NtfnFrame S (faultAbandonOnCore S p (faultAbandonCore S p))
      unfold faultAbandonOnCore
      exact (NtfnFrame.of_agreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)
        (SystemState.runDescheduleOnCore_objectsRunStep p (hR _))).trans
        (NtfnFrame.updateTcbKeeping (tid := p)
          (removeRunnableOnCore_objects_invExt S p _ hInv) (fun _ => ⟨.refl _, ⟨.of_kept rfl rfl rfl, rfl, rfl⟩, rfl, rfl⟩))

/-- **WS-WQ WQ2.1: the receive leg of a reply-receive reads the rings of the
entry.**  The reply leg, the donation pop, the reply's capability transfer and the
caller's answer keep them; `replyRecvReceiveLegState` then hands over to
`receiveReturnSchedContext`, whose own preservation the caller applies. -/
theorem replyRecvAnswerState_waitRingsConsistent
    (answer : Option Architecture.FaultReplyOutcome) (pre : SystemState)
    (replier target : SeLe4n.ThreadId) (grant : Bool) (rid : SeLe4n.ReplyId)
    (st1 st1q st1p : SystemState) (r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (xs : CapTransferSummary) (hRings : waitRingsConsistent st1) (hObjInv : st1.objects.invExt)
    (hPop : replyRecvPopDonation rid target st1 = .ok (r, st1q))
    (hX : replyRecvReplyTransfer answer pre replier target grant st1q = .ok (xs, st1p))
    (hR : st1p.runQueueRefined) :
    waitRingsConsistent (replyRecvAnswerCaller answer st1p target xs.capInfo) ∧
      (replyRecvAnswerCaller answer st1p target xs.capInfo).objects.invExt := by
  have F1 := NtfnFrame.ofReplyRecvPop hObjInv hPop
  have hI1 := replyRecvPopDonation_preserves_objects_invExt rid target st1 st1q r hObjInv hPop
  have hX' := hX
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hX'
  have F2 := NtfnFrame.receiveTransferCaps hI1 hX'
  have hI2 := replyRecvReplyTransfer_objects_invExt hI1 hX
  exact ⟨(((F1.trans F2).trans (NtfnFrame.ofAnswerCaller answer st1p target xs.capInfo hI2 hR)).parts
      hRings).1,
    replyRecvAnswerCaller_preserves_objects_invExt answer st1p target xs.capInfo hI2⟩

/-- **WS-WQ WQ2.1: endpoint bounded wait.**  A thread waiting on an endpoint is
in the endpoint's ring `q₀`; over any history of that ring in which it waits —
each block, cancel, priority change and rendezvous one step
(`WaitRing.waits_insertLinks`, `WaitRing.waits_removeLinks`,
`WaitRing.waits_popHead`) — the waiters served before it are at most those
ahead of it in `q₀` plus the arrivals of strictly higher priority since. -/
theorem endpoint_waits_served_within {st : SystemState} {e : SeLe4n.ObjId} {ep : Endpoint}
    {t : SeLe4n.ThreadId} {tcb : TCB} (hC : waitRingsConsistent st)
    (hE : st.objects[e]? = some (.endpoint ep)) (hT : st.objects[t.toObjId]? = some (.tcb tcb))
    (hW : tcb.ipcState.ringWait? = some e) :
    ∃ q₀, waitRing st e ep.waitHeadCode q₀ ∧ t.word ∈ q₀ ∧
      ∀ {q : List WaitRing.Word} {pops arrivals : Nat},
        WaitRing.Waits (WaitRing.prioAt st.objects t.word) t.word q₀ q pops arrivals →
        pops ≤ WaitRing.pos t.word q₀ + arrivals := by
  obtain ⟨q, hq⟩ := hC.epRing hE
  have hm := hq.mem_of_waits hT hW
  exact ⟨q, hq, hm, fun h => WaitRing.waits_served_within h hm⟩

/-- **seL4-MCS `receiveIPC`'s return keeps the wait rings**: it writes a
thread's two binding words and a scheduling context, neither of which a ring
reads. -/
theorem receiveReturnSchedContext_preserves_waitRingsConsistent (blocks : Bool)
    (st : SystemState) (tid : SeLe4n.ThreadId) (hObjInv : st.objects.invExt)
    (hR : waitRingsConsistent st) :
    waitRingsConsistent (receiveReturnSchedContext blocks st tid) := by
  have key := receiveReturnSchedContext_objects blocks st tid hObjInv
  refine waitRingsConsistent_of_tcbLinkFrame hR (fun k obj hO hH => ?_) (fun k obj hO hH => ?_)
    (fun k ty hy => ?_) (fun k tx hx => ?_)
  · rcases key k with e | ⟨t, h1, h2⟩ | ⟨sc, sc', h1, h2⟩
    · rw [← e]; exact hO
    · rw [h2] at hO; cases hO; exact absurd hH id
    · rw [h2] at hO; cases hO; exact absurd hH id
  · rcases key k with e | ⟨t, h1, h2⟩ | ⟨sc, sc', h1, h2⟩
    · rw [e]; exact hO
    · rw [h1] at hO; cases hO; exact absurd hH id
    · rw [h1] at hO; cases hO; exact absurd hH id
  · rcases key k with e | ⟨t, h1, h2⟩ | ⟨sc, sc', h1, h2⟩
    · exact ⟨ty, by rw [e]; exact hy, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [h1] at hy; cases hy
      exact ⟨_, h2, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [h1] at hy; cases hy
  · rcases key k with e | ⟨t, h1, h2⟩ | ⟨sc, sc', h1, h2⟩
    · exact ⟨tx, by rw [← e]; exact hx, rfl, rfl, rfl, rfl⟩
    · rw [h2] at hx; cases hx
      exact ⟨t, h1, rfl, rfl, rfl, rfl⟩
    · rw [h2] at hx; cases hx

/-- WS-WQ WQ3.3: the endpoint dequeue is the in-place removal: the endpoint's
first-waiter word and the ring links commute (`popEndpoint_ringBlind`). -/
theorem removeFromBlockingEndpoint_eq_words {st : SystemState} {t : SeLe4n.ThreadId}
    {e : SeLe4n.ObjId} {ep : Endpoint} (hE : st.getEndpoint? e = some ep) :
    removeFromBlockingEndpoint st t e = storeQueueRemoveWords st e t ep.waitHeadCode
      (WaitRing.removeHead st.objects ep.waitHeadCode t.word) := by
  rw [removeFromBlockingEndpoint_eq_code]
  unfold removeFromBlockingEndpointCode removeEpWaiterWrites storeQueueRemoveWords
  rw [SystemState.getEndpointWitnessed?_eq_some hE]
  dsimp only
  rw [SystemState.modifyObject_eq_mapValueAt, SystemState.modifyObject_eq_mapValueAt]
  dsimp only
  rw [WaitRing.removeLinks_mapValueAt (popEndpoint_ringBlind _)]

/-- WS-WQ WQ3.3: **the IPC teardown keeps the rings**: a ring waiter leaves its
ring and is made `.ready` (one ring removal), and a reply-blocked caller, on no
ring, is restored through writes no ring reads (`NtfnFrame`). -/
theorem cancelIpcBlocking_preserves_waitRingsConsistent (st : SystemState)
    (c : SeLe4n.ThreadId) (tcb x : TCB) (hInv : st.objects.invExt)
    (hC : waitRingsConsistent st) (hNR : ¬ c.isReserved)
    (hT : st.getTcb? c = some x) (hX : tcb.ipcState.ringWait? = none ∨ x = tcb)
    (hIp : x.ipcState = tcb.ipcState) :
    waitRingsConsistent (Lifecycle.Suspend.cancelIpcBlocking st c tcb) := by
  have hTo := (SystemState.getTcb?_eq_some_iff st c x).mp hT
  have hEnd : ∀ e, tcb.ipcState.ringWait? = some e →
      (tcb.ipcState = .blockedOnSend e ∨ tcb.ipcState = .blockedOnReceive e ∨
        tcb.ipcState = .blockedOnCall e) →
      waitRingsConsistent (Lifecycle.Suspend.cancelIpcBlocking st c tcb) := by
    intro e hW hB
    have hWx : x.ipcState.ringWait? = some e := by rw [hIp]; exact hW
    obtain ⟨obj, hO, hF⟩ := hC.holder hTo hWx
    have hEo : ∃ ep, st.objects[e]? = some (.endpoint ep) := by
      rw [hIp] at hF
      rcases hB with h | h | h <;> rw [h] at hF <;> cases obj <;>
        first | exact ⟨_, hO⟩ | exact absurd hF (by simp [ThreadIpcState.ringHolderFits])
    obtain ⟨ep, hEo⟩ := hEo
    rw [cancelIpcBlocking_endpoint_arm_eq st c tcb e hB,
      removeFromBlockingEndpoint_eq_words ((SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hEo)]
    unfold Lifecycle.Suspend.restoreToReadyStaging
    simp only [↓reduceIte]
    exact waitRingsConsistent_endpointRemoveEnded (fun y => y.restoredToRestart) hInv hC hEo hTo
      hWx fun y => ⟨by simp [TCB.restoredToRestart, ThreadIpcState.ringWait?],
        by simp [TCB.restoredToRestart, TCB.waitPrevCode],
        by simp [TCB.restoredToRestart, TCB.waitNextCode]⟩
  cases hB : tcb.ipcState with
  | ready => unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]; exact hC
  | blockedOnSend e => exact hEnd e (by rw [hB]; rfl) (.inl hB)
  | blockedOnReceive e => exact hEnd e (by rw [hB]; rfl) (.inr (.inl hB))
  | blockedOnCall e => exact hEnd e (by rw [hB]; rfl) (.inr (.inr hB))
  | blockedOnNotification n =>
    have hx : x = tcb := hX.resolve_left (by rw [hB]; simp [ThreadIpcState.ringWait?])
    subst hx
    obtain ⟨obj, hO, hF⟩ := hC.holder hTo (by rw [hB]; rfl)
    rw [hB] at hF
    cases obj with
    | notification ntfn =>
    have hN := (SystemState.getNotification?_eq_some_iff _ _ _).mpr hO
    rw [cancelIpcBlocking_notification_inPlace hN hT hB]
    exact storeNotificationBlockedCancelled_preserves_waitRingsConsistent hInv hC hO hTo hB
    | _ => exact absurd hF (by simp [ThreadIpcState.ringHolderFits])
  | blockedOnReply ep =>
    have hW0 : x.ipcState.ringWait? = none := by rw [hIp, hB]; rfl
    rw [cancelIpcBlocking_replyArm_unfold st c tcb hB]
    have n0 := NtfnFrame.returnDonationToCancelledCaller st c tcb hInv
    have hI0 := Lifecycle.Suspend.returnDonationToCancelledCaller_preserves_objects_invExt
      st c tcb hInv
    generalize Lifecycle.Suspend.returnDonationToCancelledCaller st c tcb = R at n0 hI0
    have n1 := NtfnFrame.cutThreadReplyFrameOut R tcb hI0
    have hI1 := cutThreadReplyFrameOut_preserves_objects_invExt R tcb hI0
    generalize cutThreadReplyFrameOut R tcb = s1 at n1 hI1
    obtain ⟨tx, hx, hk⟩ := (n0.trans n1).fwd _ x hTo
    have hL1 : lookupTcb s1 c = some tx := lookupTcb_of_objects_of_not_reserved _ c tx hx hNR
    have n2 := NtfnFrame.restoreToReadyStaging s1 c true tx hI1 hL1 (by rw [hk.1.ringWait?, hW0])
    have n3 := NtfnFrame.consumeReplyLink (Lifecycle.Suspend.restoreToReadyStaging s1 c true) c tcb
      (Lifecycle.Suspend.restoreToReadyStaging_invExt _ c true hI1)
    exact (((n0.trans n1).trans n2).trans n3).parts hC |>.1

-- ============================================================================
-- WS-WQ WQ3.3: the reply transfer and the after-reply stop keep the rings
-- ============================================================================

/-- WS-WQ WQ3.3: a donated context returned, settled, and its server
descheduled where it is placed. -/
theorem NtfnFrame.ofReturnSettleDeschedule {st s1 : SystemState}
    {holder target server : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    (ownerHome : Concurrency.CoreId) (keep : Bool)
    (c : Concurrency.CoreId) (hInv : st.objects.invExt) (hRf : st.runQueueRefined)
    (hRet : returnDonatedSchedContextResolved st holder scId target = .ok s1) :
    NtfnFrame st (descheduleReturnedHolder keep c
      (SchedContextOps.settleReturnedContext s1 ownerHome scId) server) := by
  have S := SchedContextOps.settleReturnedContext_runQueueStage (c := ownerHome)
    (returnDonatedSchedContextResolved_runQueueFrameStage hRet)
    (fun S hs hI hS _ => returnDonatedSchedContextResolved_wellFormed hI hRet hs hS)
  exact ((NtfnFrame.ofReturnResolved hInv hRet).trans (NtfnFrame.ofSettle s1 ownerHome scId)).trans
    (descheduleReturnedHolder_induct (fun a b => a.runQueueRefined → NtfnFrame a b) keep c _ server
      (fun _ => .refl _) (fun hR => .of_reach (ReachFieldFrame.descheduleAtPlacement _ _ hR))
      (S.1.links hInv hRf).2)

/-- WS-WQ WQ3.3: **the donated context's return keeps what the rings read**: a
pop at an unheld head, a context kept by its holder, or a context returned,
settled and its server descheduled where it is placed — a run write, which
reads the run queues (`hRf`). -/
theorem NtfnFrame.ofApplyReplyDonationOnCore {st st' : SystemState} {rid : SeLe4n.ReplyId}
    {targetV : SeLe4n.ValidThreadId} {ownerHome : Concurrency.CoreId} {keep : Bool}
    {c : Concurrency.CoreId} (hInv : st.objects.invExt) (hRf : st.runQueueRefined)
    (h : applyReplyDonationOnCore st rid targetV ownerHome keep c = .ok st') :
    NtfnFrame st st' := by
  unfold applyReplyDonationOnCore at h
  dsimp only at h
  split at h
  · exact NtfnFrame.ofPopUnheld hInv h
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | exact NtfnFrame.ofKeepResolved hInv h
    | (cases h; exact .refl _)
    | (cases h; done)
    | (cases h
       exact NtfnFrame.ofReturnSettleDeschedule _ _ _ hInv hRf (by assumption))

/-- WS-WQ WQ3.3: the cross-core reply dispatch keeps the rings: the reply leg
(`endpointReplyOnCore_preserves_waitRingsConsistent`), then the donation's
return. -/
theorem endpointReplyCrossCoreDispatch_preserves_waitRingsConsistent
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage) (c : Concurrency.CoreId)
    (st : SystemState) (hInv : st.objects.invExt) (hRf : st.runQueueRefined)
    (hBlk : blockedCurrentNowhere st) (hC : waitRingsConsistent st) (keep : Bool := false) :
    waitRingsConsistent (endpointReplyCrossCoreDispatch replier target msg c st keep).1 := by
  have hR1 := endpointReplyOnCore_preserves_waitRingsConsistent replier target msg c st hC hInv hRf
  have hE := endpointReplyOnCore_runQueueStage replier target msg c st hBlk
  unfold endpointReplyCrossCoreDispatch
  generalize endpointReplyOnCore replier target msg c st = p at hE hR1 ⊢
  obtain ⟨st1, r⟩ := p
  dsimp only at hE hR1
  obtain ⟨hI1, hRf1⟩ := hE.1.links hInv hRf
  cases r <;> dsimp only
  · exact hC
  repeat' (first | split | dsimp only)
  all_goals first
    | exact hC
    | exact hR1
    | exact ((NtfnFrame.ofApplyReplyDonationOnCore hI1 hRf1 (by assumption)).parts hR1).1

/-- ...and so does its checked spelling. -/
theorem endpointReplyCrossCoreDispatchChecked_preserves_waitRingsConsistent
    (ctx : LabelingContext) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (c : Concurrency.CoreId) (st : SystemState) (hInv : st.objects.invExt)
    (hRf : st.runQueueRefined) (hBlk : blockedCurrentNowhere st) (hC : waitRingsConsistent st)
    (keep : Bool := false) :
    waitRingsConsistent (endpointReplyCrossCoreDispatchChecked ctx replier target msg c st keep).1 := by
  unfold endpointReplyCrossCoreDispatchChecked
  split
  · exact endpointReplyCrossCoreDispatch_preserves_waitRingsConsistent _ _ _ _ _ hInv hRf hBlk hC keep
  · exact hC

/-- WS-WQ WQ3.3: the fault reply keeps the rings: the reply chain, then the
decoded outcome (`NtfnFrame.ofAnswerCaller`). -/
theorem faultReplyOnCore_preserves_waitRingsConsistent (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : Concurrency.CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hC : waitRingsConsistent st) (keep : Bool := false) :
    waitRingsConsistent (faultReplyOnCore replier faulted mi regs c st keep).1 := by
  have hBlk := blockedCurrentNowhere_of_currentDequeuedUnique hD
  have hR1 := endpointReplyCrossCoreDispatch_preserves_waitRingsConsistent replier faulted
    IpcMessage.empty c st hInv hRf hBlk hC keep
  have hE := endpointReplyCrossCoreDispatch_runQueueStage replier faulted IpcMessage.empty c st
    hBlk keep
  obtain ⟨hI1, hRf1⟩ := hE.1.links hInv hRf
  unfold faultReplyOnCore
  split
  · exact hC
  split
  · exact hC
  dsimp only
  split
  · exact hC
  · rename_i stR sgi hR
    rw [hR] at hR1 hI1 hRf1
    exact ((NtfnFrame.ofAnswerCaller (some _) stR faulted 0 hI1 hRf1).parts hR1).1

/-- WS-WQ WQ3.3: **the checked reply transfer keeps the rings**, on both of its
branches: the fault reply, or the reply dispatch, the capability transfer and
the staged frame. -/
theorem replyTransferOnCoreChecked_preserves_waitRingsConsistent {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId}
    {st st' : SystemState} {keep : Bool} (hInv : st.objects.invExt) (hRf : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hC : waitRingsConsistent st)
    (h : replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep
      = .ok ((), st')) :
    waitRingsConsistent st' := by
  have hBlk := blockedCurrentNowhere_of_currentDequeuedUnique hD
  have hF := faultReplyOnCore_preserves_waitRingsConsistent replier callerTid mi regs c st hInv hRf
    hD hC keep
  have hE := endpointReplyCrossCoreDispatchChecked_preserves_waitRingsConsistent ctx replier
    callerTid msg c st hInv hRf hBlk hC keep
  have hES := endpointReplyCrossCoreDispatchChecked_runQueueStage ctx replier callerTid msg c st
    hBlk keep
  obtain ⟨hI1, hRf1⟩ := hES.1.links hInv hRf
  unfold replyTransferOnCoreChecked at h
  split at h
  · cases hr : faultReplyOnCore replier callerTid mi regs c st keep with
    | mk s res =>
      rw [hr] at h hF
      cases res with
      | error _ => cases h
      | ok _ => cases h; exact hF
  · cases hr : endpointReplyCrossCoreDispatchChecked ctx replier callerTid msg c st keep with
    | mk s res =>
      rw [hr] at h hE hI1 hRf1
      cases res with
      | error _ => cases h
      | ok _ =>
        simp only [] at h hE hI1 hRf1
        cases hX : replyTransferCaps st replier callerTid grant s with
        | error _ => rw [hX] at h; cases h
        | ok p =>
          obtain ⟨summary, sX⟩ := p
          rw [hX] at h
          cases h
          have F2 := NtfnFrame.receiveTransferCaps hI1 hX
          have S2 := receiveTransferCaps_runQueueStage hX
          obtain ⟨hI2, hRf2⟩ := S2.1.links hI1 hRf1
          exact ((F2.trans (NtfnFrame.ofAnswerCaller none sX callerTid summary.capInfo hI2
            hRf2)).parts hE).1

/-- WS-WQ WQ3.3: the nothing-received tail keeps the rings: the returned
context's holder descheduled where it is placed, or kept current. -/
theorem replyRecvNothingReceived_preserves_waitRingsConsistent (c : Concurrency.CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (s : SystemState)
    (hRf : s.runQueueRefined) (hC : waitRingsConsistent s) :
    waitRingsConsistent (replyRecvNothingReceived c ret? s) := by
  unfold replyRecvNothingReceived
  cases ret? with
  | none => exact hC
  | some p =>
    obtain ⟨_, holder⟩ := p
    exact ((descheduleKeepingCurrentOnCore_induct (fun a b => a.runQueueRefined → NtfnFrame a b)
      s holder c (fun _ => .refl _)
      (fun hR => .of_reach (ReachFieldFrame.descheduleAtPlacement _ _ hR)) hRf).parts hC).1

end SeLe4n.Kernel
