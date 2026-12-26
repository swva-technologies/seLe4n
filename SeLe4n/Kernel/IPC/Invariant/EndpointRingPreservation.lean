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
    (fun tid tx hT hNB => .inr ⟨tx, by rw [← h]; exact hT, hNB, rfl, rfl⟩)

/-- The object rewrite a TCB write applies: `f` at a TCB, nothing elsewhere. -/
noncomputable def tcbObjectMap (f : TCB → TCB) : KernelObject → KernelObject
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
              (stP := stP) hC hE trivial hW0 hw0 (hKeys _ _ hW0) hWNB hPN trivial (by rw [← hEp']; rfl) ?_ ?_ ?_ rfl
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
            · refine ⟨TCB.setIpcState { tcb with pendingMessage := msg } ipc, ?_, ?_, ?_, ?_⟩
              · show (stE.objects.mapValueAt w.toObjId F)[w.toObjId]? = _
                rw [ObjectStore.getElem?_mapValueAt, ite_eq_left (beq_self_eq_true _), hEO _ hwe,
                  hW0, ← hF]; rfl
              · rw [TCB.ipcState_setIpcState]; exact hW
              · rw [TCB.ipcState_setIpcState]; exact hFit ep' (by rw [← hEp'])
              · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · intro x hx hxw
              show ((stE.objects.mapValueAt w.toObjId F)[x]?).map _ = _
              rw [ObjectStore.getElem?_mapValueAt, ite_eq_right (fun h => hxw (beq_iff_eq.mp h).symm),
                hEO x hx]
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

/-- Two threads agreeing off their run-queue fields agree on everything a ring
reads of them. -/
theorem ringFields_of_withoutRunLinks_eq {t t' : TCB} (e : t'.withoutRunLinks = t.withoutRunLinks) :
    t'.ipcState = t.ipcState ∧ WaitRing.SameRingFields t' t :=
  ⟨TCB.proj_eq_of_withoutRunLinks_eq (·.ipcState) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.waitNextCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.waitPrevCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.runLeadNextCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.runLeadPrevCode) e,
    TCB.proj_eq_of_withoutRunLinks_eq (·.priority) e⟩

/-- A step that writes only scheduler links — run-queue fields and context
release fields — keeps the rings: neither is read by one. -/
theorem waitRingsConsistent_of_objectsAgreeOffSchedulerLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffSchedulerLinks st) (hInv : waitRingsConsistent st) :
    waitRingsConsistent st' := by
  refine waitRingsConsistent_of_ringFrame hInv ?_ ?_ ?_ ?_ ?_
  · intro k obj' hO' hH'
    rcases h.pointwise k with e | ⟨t, t', -, ht', -⟩ | ⟨sc, sc', -, hs', -⟩
    · exact ⟨obj', e ▸ hO', hH', rfl⟩
    · rw [ht'] at hO'; cases hO'; simp [KernelObject.isRingHolder] at hH'
    · rw [hs'] at hO'; cases hO'; simp [KernelObject.isRingHolder] at hH'
  · intro k obj tid tcb hO _ _ hF
    have hH := ThreadIpcState.isRingHolder_of_fits hF
    rcases h.pointwise k with e | ⟨t, t', ht, -, -⟩ | ⟨sc, sc', hs, -, -⟩
    · exact ⟨obj, e ▸ hO, hF⟩
    · rw [ht] at hO; cases hO; simp [KernelObject.isRingHolder] at hH
    · rw [hs] at hO; cases hO; simp [KernelObject.isRingHolder] at hH
  · intro tid ty oid hT _
    rcases h.pointwise tid.toObjId with e | ⟨t, t', ht, ht', eT⟩ | ⟨sc, sc', hs, -, -⟩
    · exact ⟨ty, e ▸ hT, rfl, WaitRing.SameRingFields.refl ty⟩
    · rw [ht] at hT; cases hT; exact ⟨t', ht', ringFields_of_withoutRunLinks_eq eT⟩
    · rw [hs] at hT; cases hT
  · intro tid tx oid hT _
    rcases h.pointwise tid.toObjId with e | ⟨t, t', ht, ht', eT⟩ | ⟨sc, sc', -, hs', -⟩
    · exact ⟨tx, e ▸ hT, rfl⟩
    · rw [ht'] at hT; cases hT; exact ⟨t, ht, (ringFields_of_withoutRunLinks_eq eT.symm).1⟩
    · rw [hs'] at hT; cases hT
  · intro tid tx hT hNB
    rcases h.pointwise tid.toObjId with e | ⟨t, t', ht, ht', eT⟩ | ⟨sc, sc', -, hs', -⟩
    · exact .inr ⟨tx, e ▸ hT, hNB, rfl, rfl⟩
    · rw [ht'] at hT; cases hT
      obtain ⟨hI, hS⟩ := ringFields_of_withoutRunLinks_eq eT
      exact .inr ⟨t, ht, by rw [← hI]; exact hNB, hS.2.1, hS.1⟩
    · rw [hs'] at hT; cases hT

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
    (hKeys : tcbCodesFit st)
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
              exact waitRingsConsistent_of_objectsAgreeOffRunLinks
                (ensureRunnable_objectsAgreeOffRunLinks _ _)
                (waitRingsConsistent_of_endpointPopWrite hRings hObjInv hPop
                  (receiveComplete_ringFacts _) hS)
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
            exact waitRingsConsistent_of_objectsAgreeOffRunLinks
              (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _)
              (waitRingsConsistent_of_objectsAgreeOffRunLinks
                (removeRunnable_objectsAgreeOffRunLinks _ _)
                (waitRingsConsistent_of_endpointEnqueueBlock hRings hObjInv hKeys hE hS rfl
                  fun _ h => h))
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
  refine ofTcbWrite hT0 hT1 hO ⟨.inr ⟨?_, hPre t0 hT0⟩, rfl, rfl, rfl⟩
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
          ⟨.refl _, rfl, rfl, rfl⟩)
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
                  hI2 (fun x => by unfold TCB.inactiveAfterCall; exact ⟨.refl _, rfl, rfl, rfl⟩)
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
                (FC.tcbCodesFit hKeys) hE hS rfl fun _ h => h
              have hI2 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hI1 hS
              cases hG : s2.getTcb? receiver with
              | none =>
                rw [hG] at hStep; simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨-, rfl⟩ := hStep
                exact waitRingsConsistent_of_objectsAgreeOffRunLinks
                  (removeRunnable_objectsAgreeOffRunLinks _ _) hC2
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
                    exact waitRingsConsistent_of_objectsAgreeOffRunLinks
                      (removeRunnable_objectsAgreeOffRunLinks _ _)
                      ((FR.trans (NtfnFrame.storeTcbOver hIR hTR hSt
                        ⟨.refl _, rfl, rfl, rfl⟩)).parts hC2).1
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
          ⟨.refl _, rfl, rfl, rfl⟩)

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
              have F3 := NtfnFrame.of_agreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks s2 receiver)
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
                  exact waitRingsConsistent_of_objectsAgreeOffRunLinks
                    (removeRunnable_objectsAgreeOffRunLinks _ _)
                    (((F3.trans F4).trans (NtfnFrame.linkServerStashedReply hI4 hL)).parts hC2).1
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
                have hC3 : waitRingsConsistent (removeRunnable (ensureRunnable s2 receiver) caller) :=
                  waitRingsConsistent_of_objectsAgreeOffRunLinks
                    (removeRunnable_objectsAgreeOffRunLinks _ _)
                    (waitRingsConsistent_of_objectsAgreeOffRunLinks
                      (ensureRunnable_objectsAgreeOffRunLinks _ _) hC2)
                have hI3 := removeRunnable_objects_invExt _ caller
                  (ensureRunnable_objects_invExt s2 receiver hI2)
                exact ((NtfnFrame.updateTcbKeeping (tid := caller)
                  (f := TCB.inactiveAfterCall payload.rewindsCaller) hI3
                  (fun x => by unfold TCB.inactiveAfterCall; exact ⟨.refl _, rfl, rfl, rfl⟩)).parts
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
            exact waitRingsConsistent_of_objectsAgreeOffRunLinks
              (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _)
              (waitRingsConsistent_of_objectsAgreeOffRunLinks
                (removeRunnable_objectsAgreeOffRunLinks _ _)
                (waitRingsConsistent_of_endpointEnqueueBlock hRings hObjInv hKeys hE hS rfl
                  fun _ h => h))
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
        have hO2 := (NtfnFrame.of_agreeOffRunLinks
          (ensureRunnable_objectsAgreeOffRunLinks st1 target)).offRing hO1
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
        have hK2 := (NtfnFrame.of_agreeOffRunLinks
          (ensureRunnable_objectsAgreeOffRunLinks st1 target)).tcbCodesFit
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
        (endpointReply_preserves_waitRingsConsistent _ _ _ _ _ hRings hObjInv hR)
        (endpointReply_preserves_objects_invExt _ _ _ _ _ hObjInv hR)
        (tcbCodesFit_of_endpointReply hObjInv hR hKeys)
        (offRing_of_endpointReply hObjInv hR hRecvOff) hRv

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
    exact ⟨.of_eq hI, hP, hN, hB⟩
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
    (hKeys : tcbCodesFit st)
    (hStep : endpointSendDualWithCaps endpointId sender payload st = .ok (summary, st')) :
    waitRingsConsistent st' := by
  unfold endpointSendDualWithCaps at hStep
  cases hS : endpointSendDual endpointId sender payload st with
  | error => rw [hS] at hStep; simp at hStep
  | ok p =>
    obtain ⟨⟨⟩, s1⟩ := p
    rw [hS] at hStep; simp only at hStep
    have hC1 := endpointSendDual_preserves_waitRingsConsistent _ _ _ _ _ hRings hObjInv hKeys hS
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
    (hStep : endpointCallWithCaps endpointId caller payload st = .ok (summary, st')) :
    waitRingsConsistent st' := by
  unfold endpointCallWithCaps at hStep
  cases hS : endpointCall endpointId caller payload st with
  | error => rw [hS] at hStep; simp at hStep
  | ok p =>
    obtain ⟨⟨⟩, s1⟩ := p
    rw [hS] at hStep; simp only at hStep
    have hC1 := endpointCall_preserves_waitRingsConsistent _ _ _ _ _ hRings hObjInv hKeys hCallerOff hS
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
      hRecvOff hS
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

/-- **WS-WQ WQ2.1**: the per-core send keeps the wait rings — it agrees with
the reference send off the scheduler links (`endpointSendDualOnCore_post_agrees`),
which no ring reads. -/
theorem endpointSendDualOnCore_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st) :
    waitRingsConsistent (endpointSendDualOnCore endpointId sender payload executingCore st).1 := by
  rcases endpointSendDualOnCore_post_agrees endpointId sender payload executingCore st hObjInv with
    hPre | ⟨r1, hStep1, hAgree⟩
  · rw [hPre]; exact hRings
  · exact waitRingsConsistent_of_objectsAgreeOffSchedulerLinks hAgree.objects
      (endpointSendDual_preserves_waitRingsConsistent st r1 _ _ _ hRings hObjInv hKeys hStep1)

/-- **WS-WQ WQ2.1**: the per-core receive keeps the wait rings, by the same
agreement (`endpointReceiveDualOnCore_post_agrees`). -/
theorem endpointReceiveDualOnCore_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (executingCore : Concurrency.CoreId) (st : SystemState)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hRecvOff : ∀ t, st.objects[receiver.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none) :
    waitRingsConsistent
      (endpointReceiveDualOnCore endpointId receiver replyId executingCore st).1 := by
  rcases endpointReceiveDualOnCore_post_agrees endpointId receiver replyId executingCore st
    hObjInv with hPre | ⟨snd, r1, hStep1, hAgree⟩
  · rw [hPre]; exact hRings
  · exact waitRingsConsistent_of_objectsAgreeOffSchedulerLinks hAgree.objects
      (endpointReceiveDual_preserves_waitRingsConsistent _ _ _ _ st r1 hRings hObjInv hKeys hRecvOff hStep1)

/-- A wake of a thread just made ready writes its run-queue links alone. -/
theorem NtfnFrame.wakeReady {st st' : SystemState} {r : SeLe4n.ThreadId}
    {ipc : ThreadIpcState} {msg : Option IpcMessage} (ec : Concurrency.CoreId) (hInv : st.objects.invExt)
    (hS : storeTcbIpcStateAndMessage st r ipc msg = .ok st') (hReady : ipc = .ready) :
    NtfnFrame st' (wakeThread st' r ec).1 := by
  have hI' := storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ hInv hS
  unfold storeTcbIpcStateAndMessage at hS
  obtain ⟨t0, -, -, hT1, -⟩ := modifyTcb_objects hInv hS
  exact .of_agreeOffRunLinks (wakeThread_objectsAgreeOffRunLinks_of_ready st' r ec _
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT1)
    (by rw [TCB.ipcState_setIpcState, hReady]) hI')

/-- **WS-WQ WQ2.1: the per-core call keeps the wait rings**, arm by arm as the
reference call (`endpointCall_preserves_waitRingsConsistent`), with the
receiver's wake and the caller's deschedule writing run-queue links alone. -/
theorem endpointCallOnCore_preserves_waitRingsConsistent
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hKeys : tcbCodesFit st)
    (hCallerOff : ∀ t, st.objects[caller.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = none) :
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
          exact waitRingsConsistent_of_objectsAgreeOffRunLinks
            (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _)
            (waitRingsConsistent_of_objectsAgreeOffRunLinks
              (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)
              (waitRingsConsistent_of_endpointEnqueueBlock hRings hObjInv hKeys hE hS rfl
                fun _ h => h))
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
            have F3 := NtfnFrame.wakeReady executingCore hI1 hS2 rfl
            have hI3 := wakeThread_preserves_objects_invExt s2 receiver executingCore hI2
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
                exact waitRingsConsistent_of_objectsAgreeOffRunLinks
                  (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)
                  (((F3.trans F4).trans (NtfnFrame.linkServerStashedReply hI4 hL)).parts hC2).1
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
              have hW : (wakeThread s2 receiver executingCore).1.objectsAgreeOffRunLinks s2 :=
                wakeThread_objectsAgreeOffRunLinks_of_ready s2 receiver executingCore _
                  ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT1)
                  (by rw [TCB.ipcState_setIpcState]) hI2
              have hC3 : waitRingsConsistent
                  (removeRunnableOnCore (wakeThread s2 receiver executingCore).1 caller
                    executingCore) :=
                waitRingsConsistent_of_objectsAgreeOffRunLinks
                  (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)
                  (waitRingsConsistent_of_objectsAgreeOffRunLinks hW hC2)
              have hI3 := removeRunnableOnCore_objects_invExt _ caller executingCore
                (wakeThread_preserves_objects_invExt s2 receiver executingCore hI2)
              exact ((NtfnFrame.updateTcbKeeping (tid := caller)
                (f := TCB.inactiveAfterCall payload.rewindsCaller) hI3
                (fun x => by unfold TCB.inactiveAfterCall; exact ⟨.refl _, rfl, rfl, rfl⟩)).parts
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

/-- **WS-WQ WQ2.1**: the per-core reply keeps the wait rings — it agrees with
the reference reply off the scheduler links (`endpointReplyOnCore_post_agrees`). -/
theorem endpointReplyOnCore_preserves_waitRingsConsistent
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage) (executingCore : Concurrency.CoreId)
    (st : SystemState) (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt) :
    waitRingsConsistent (endpointReplyOnCore replier target msg executingCore st).1 := by
  rcases endpointReplyOnCore_post_agrees replier target msg executingCore st hObjInv with
    hPre | ⟨r1, hStep1, hAgree⟩
  · rw [hPre]; exact hRings
  · exact waitRingsConsistent_of_objectsAgreeOffSchedulerLinks hAgree.objects
      (endpointReply_preserves_waitRingsConsistent st r1 _ _ _ hRings hObjInv hStep1)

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
    (fun _ => ⟨.refl _, rfl, rfl, rfl⟩)).trans (ofObjectsEq rfl)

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
    (S : SystemState) (p : SeLe4n.ThreadId) (capInfo : Nat) (hInv : S.objects.invExt) :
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
      exact NtfnFrame.updateTcbKeeping (tid := p) hInv (fun _ => ⟨.refl _, rfl, rfl, rfl⟩)
    | abandon =>
      show NtfnFrame S (faultAbandonOnCore S p (faultAbandonCore S p))
      unfold faultAbandonOnCore
      exact (NtfnFrame.of_agreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _)).trans
        (NtfnFrame.updateTcbKeeping (tid := p)
          (removeRunnableOnCore_objects_invExt S p _ hInv) (fun _ => ⟨.refl _, rfl, rfl, rfl⟩))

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
    (hX : replyRecvReplyTransfer answer pre replier target grant st1q = .ok (xs, st1p)) :
    waitRingsConsistent (replyRecvAnswerCaller answer st1p target xs.capInfo) ∧
      (replyRecvAnswerCaller answer st1p target xs.capInfo).objects.invExt := by
  have F1 := NtfnFrame.ofReplyRecvPop hObjInv hPop
  have hI1 := replyRecvPopDonation_preserves_objects_invExt rid target st1 st1q r hObjInv hPop
  have hX' := hX
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hX'
  have F2 := NtfnFrame.receiveTransferCaps hI1 hX'
  have hI2 := replyRecvReplyTransfer_objects_invExt hI1 hX
  exact ⟨(((F1.trans F2).trans (NtfnFrame.ofAnswerCaller answer st1p target xs.capInfo hI2)).parts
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

end SeLe4n.Kernel
