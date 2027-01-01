-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.SuspendResumeNonInterference

/-!
# The receive arm, stated over its operation

The projection of the checked `.receive` arm's operation (WS-SX SX52): seL4-MCS
`receiveIPC` with the busy reply's holder cancelled first
(`receiveResolvedArm_afterBusyReplyCancel_preserves_projection`), at a hidden receiver the
endpoint admitted.  The receive gate is two-way, so the endpoint and the bound
notification carry the receiver's label and are hidden with it.

* **The cancel** (`cancelRecvBusyReply`): the holder is one the receiver flows
  to, so hidden; its IPC teardown and inheritance revert are the suspend's.
* **A completed bound notification** (`completeSignalArm`): the checked wait,
  the badge register, and the lend or return of the notification's context,
  which carries the notification's label under equal binding labels.
* **A non-blocking miss**: the receiver's return frame.
* **The rendezvous**: seL4-MCS's return of the receiver's lent context, the
  per-core receive leg (the no-sender cleanup, the pop or block, the reply
  link) with its capability transfer, the call donation and inheritance walk,
  and the staged message.

What the leg writes beyond the receiver and the endpoint (the send queue's head
and successor, the receive queue's tail, and the transfer's CNodes) is read at
the state the leg runs from (`receiveLegHidden`); the transfer writes CNodes
with no flow gate of their own, the hidden-target kind the authority policy
derives (D81).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section ReceiveProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The receive's loan return is invisible** at a hidden receiver whose
context and owner the binding labels hide: every field the return or the keep
writes is a hidden thread's or a hidden context's, or one the projection strips
(the reply-stack pop, at every depth). -/
theorem cleanupPreReceiveDonation_preserves_projection {st : SystemState}
    {receiver : SeLe4n.ThreadId} (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer receiver = false)
    (hObjInv : st.objects.invExt)
    (hIdxComplete : objectIndexSetComplete st)
    (hBind : bindingLabelsEqual ctx st) :
    projectState ctx observer (cleanupPreReceiveDonation st receiver) =
      projectState ctx observer st := by
  have hReceiverObjHigh := hValid.coherenceImpliesObjectHigh observer receiver hReceiverHigh
  have hLoan := receiveLoanReturnHidden_of_bindingLabelsEqual hBind hReceiverHigh
  unfold cleanupPreReceiveDonation
  cases hLookup : lookupTcb st receiver with
  | none => simp
  | some recvTcb =>
    simp only
    cases hB : recvTcb.schedContextBinding with
    | unbound => rfl
    | bound _ => rfl
    | donated scId originalOwner =>
      simp only
      cases hReturn : popHeldReplyHead st receiver scId originalOwner with
      | error _ => rfl
      | ok st' =>
        exact popHeldReplyHead_liftPops
          (P := fun s => projectState ctx observer s = projectState ctx observer st)
          hReturn
          (fun n s hPop => returnDonatedSchedContext_preserves_projection ctx observer
            st s receiver scId originalOwner hObjInv n hPop hIdxComplete
            (.inl hReceiverObjHigh)
            ((hLoan recvTcb scId originalOwner hLookup hB).imp id
              (fun hOT => ⟨hOT, hValid.coherenceImpliesObjectHigh observer _ hOT,
                hReceiverHigh⟩)))
          (fun n s hK => keepDonatedSchedContext_preserves_projection ctx observer
            st s receiver scId n hObjInv hK hIdxComplete
            (.inl hReceiverObjHigh))

/-- **The migrated loan return is invisible**: the return
(`cleanupPreReceiveDonation_preserves_projection`), then the move of the
returned context's replenishment to its owner's core, a release edit of that
context, which the binding labels hide with the receiver. -/
theorem cleanupPreReceiveDonationMigrated_preserves_projection {st st' : SystemState}
    {receiver : SeLe4n.ThreadId} (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer receiver = false)
    (hObjInv : st.objects.invExt)
    (hIdxComplete : objectIndexSetComplete st)
    (hBind : bindingLabelsEqual ctx st)
    (hStep : cleanupPreReceiveDonationMigrated st receiver = .ok st') :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨stClean, hC, rfl⟩ := cleanupPreReceiveDonationMigrated_ok_decompose hStep
  obtain rfl := (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hC).symm
  have hP := cleanupPreReceiveDonation_preserves_projection (ctx := ctx) (observer := observer)
    hValid hReceiverHigh hObjInv hIdxComplete hBind
  unfold preReceiveReturnMigration
  cases hD : preReceiveDonation? st receiver with
  | none => exact hP
  | some p =>
    obtain ⟨scId, owner⟩ := p
    dsimp only
    have hS : objectObservable ctx observer scId.toObjId = false := by
      unfold preReceiveDonation? at hD
      cases hLk : lookupTcb st receiver with
      | none => rw [hLk] at hD; cases hD
      | some tcb =>
        rw [hLk] at hD
        dsimp only at hD
        cases hB : tcb.schedContextBinding with
        | unbound => rw [hB] at hD; cases hD
        | bound _ => rw [hB] at hD; cases hD
        | donated s o =>
          rw [hB] at hD
          cases hD
          exact hBind.threadContextHidden (lookupTcb_some_objects _ _ _ hLk)
            (TCB.scBindingScCode_linkIs_of_donated hB) hReceiverHigh
    exact (lowEquivalent_smp_of_releaseEdit
      (migrateSchedContextReplenishment_releaseOnlyWrite _ scId _ _)
      (releaseWriteAt.migrateSchedContextReplenishment _ scId _ _) hS bootCoreId).trans hP

/-- An endpoint a release-link edit leaves holds the endpoint it found: the
edit rewrites contexts' release fields alone. -/
theorem endpoint_back_of_agreeOffReleaseLinks {st st' : SystemState} {x : SeLe4n.ObjId}
    {ep : Endpoint} (h : st'.objectsAgreeOffReleaseLinks st)
    (hE : st'.objects[x]? = some (.endpoint ep)) : st.objects[x]? = some (.endpoint ep) := by
  have hx := h x
  rw [hE] at hx
  cases hS : st.objects[x]? with
  | none => rw [hS] at hx; cases hx
  | some o =>
    rw [hS] at hx
    cases o <;> simp [KernelObject.withoutRelease] at hx <;> first | (cases hx; done) | rw [hx]

/-- WS-WQ: a release-link edit rewrites contexts alone, so it keeps every ring
read. -/
theorem ringFieldsAgree_of_agreeOffReleaseLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffReleaseLinks st) :
    WaitRing.RingFieldsAgree st.objects st'.objects :=
  ringFieldsAgree_of_tcbFwdBack
    (fun k t hk => by
      have hx := h k
      rw [hk] at hx
      cases e : st'.objects[k]? with
      | none => rw [e] at hx; cases hx
      | some o =>
        rw [e] at hx
        cases o <;> simp [KernelObject.withoutRelease] at hx
        subst hx
        exact ⟨_, rfl, WaitRing.RingFieldsKept.refl _⟩)
    (fun k t' hk => by
      have hx := h k
      rw [hk] at hx
      cases e : st.objects[k]? with
      | none => rw [e] at hx; cases hx
      | some o =>
        rw [e] at hx
        cases o <;> simp [KernelObject.withoutRelease] at hx
        subst hx
        exact ⟨_, rfl⟩)

/-- **The per-core receive (`endpointReceiveOnCore`) is invisible** at a
hidden endpoint and a hidden receiver, the first waiting sender and the ring
neighbours its pop relinks hidden, and the neighbours the receiver joins beside: on a rendezvous, the pop, the
sender's state (its reply link on a `Call`), the sender's wake on its home core
and the receiver's message, each a write of a hidden thread or of the hidden
endpoint; on a block, the loan return
(`cleanupPreReceiveDonationMigrated_preserves_projection`), the enqueue, the
receiver's state, its reply stash and its removal from the run queue. -/
theorem endpointReceiveOnCore_preserves_projection {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {replyId : Option SeLe4n.ReplyId} {executingCore : CoreId}
    {st st' : SystemState} {r : SeLe4n.ThreadId × Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hEndpointHigh : objectObservable ctx observer endpointId = false)
    (hReceiverHigh : threadObservable ctx observer receiver = false)
    (hSendQueueHeadHigh : ∀ ep sender, st.objects[endpointId]? = some (.endpoint ep) →
        ep.sendHead = some sender → threadObservable ctx observer sender = false)
    (hSendRingHigh : ∀ ep sender senderTcb t,
        st.objects[endpointId]? = some (.endpoint ep) →
        ep.sendHead = some sender →
        st.objects[sender.toObjId]? = some (.tcb senderTcb) →
        senderTcb.ringNeighbours.Names t →
        objectObservable ctx observer t.toObjId = false)
    (hRecvJoinHigh : ∀ t, (endpointJoinNeighbours st endpointId receiver).Names t →
        objectObservable ctx observer t.toObjId = false)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hIdxComplete : objectIndexSetComplete st)
    (hBind : bindingLabelsEqual ctx st)
    (hStep : endpointReceiveOnCore endpointId receiver replyId executingCore st =
      (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hReceiverObjHigh := hValid.coherenceImpliesObjectHigh observer receiver hReceiverHigh
  unfold endpointReceiveOnCore at hStep
  cases hEp : st.getEndpoint? endpointId with
  | none =>
    rw [hEp] at hStep
    dsimp only at hStep
    split at hStep <;> cases hStep
  | some ep =>
    rw [hEp] at hStep
    dsimp only at hStep
    have hObj : st.objects[endpointId]? = some (.endpoint ep) :=
      (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
    cases hSendHead : ep.sendHead with
    | some _ =>
      simp only [hSendHead] at hStep
      cases hPop : endpointQueuePopHead endpointId false st with
      | error e => rw [hPop] at hStep; cases hStep
      | ok triple =>
        obtain ⟨sender, senderTcb, st1⟩ := triple
        rw [hPop] at hStep
        dsimp only at hStep
        have hHeadEq : ep.sendHead = some sender := by
          simpa [Endpoint.headOf] using
            endpointQueuePopHead_returns_head endpointId false st ep sender st1 hObj hPop
        have hSenderHigh := hSendQueueHeadHigh ep sender hObj hHeadEq
        have hSenderObjHigh := hValid.coherenceImpliesObjectHigh observer sender hSenderHigh
        have hPreTcb := endpointQueuePopHead_returns_pre_tcb endpointId false st ep
            sender senderTcb st1 hObj hPop
        have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId false
            st st1 sender senderTcb hObjInv hPop
        have hProjPop := endpointQueuePopHead_preserves_projection ctx observer
            endpointId false st st1 sender senderTcb hEndpointHigh hSenderObjHigh
            (fun t hN => hSendRingHigh ep sender senderTcb t hObj hHeadEq hPreTcb hN)
            hObjInv hPop
        split at hStep
        · by_cases hLk :
              ((senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome) = true
          · rw [ite_eq_left hLk] at hStep
            by_cases hAlias : (sender == receiver) = true
            · rw [ite_eq_left hAlias] at hStep; cases hStep
            rw [ite_eq_right hAlias] at hStep
            cases hIpc : storeTcbIpcStateAndMessage st1 sender
                (.blockedOnReply endpointId) none with
            | error e => rw [hIpc] at hStep; cases hStep
            | ok st2 =>
              rw [hIpc] at hStep
              dsimp only at hStep
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2
                  sender _ _ hObjInv1 hIpc
              have hProjIpc := storeTcbIpcStateAndMessage_preserves_projection ctx observer
                  st1 st2 sender _ _ hSenderObjHigh hObjInv1 hIpc
              cases replyId with
              | none => cases hStep
              | some rid =>
                dsimp only at hStep
                cases hLink : SystemState.linkCallerReply sender rid st2 with
                | error e => rw [hLink] at hStep; cases hStep
                | ok linkPair =>
                  obtain ⟨⟨⟩, stLinked⟩ := linkPair
                  rw [hLink] at hStep
                  dsimp only at hStep
                  have hProjLink := linkCallerReply_preserves_projection ctx observer
                      st2 stLinked sender rid hSenderObjHigh hObjInv2 hLink
                  have hObjInvLink := linkCallerReply_preserves_objects_invExt
                      st2 stLinked sender rid hObjInv2 hLink
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready
                      (some (blockedSenderMessage st1 sender senderTcb)) with
                  | error e => rw [hPend] at hStep; cases hStep
                  | ok st3 =>
                    rw [hPend] at hStep
                    cases hStep
                    rw [storeTcbIpcStateAndMessage_preserves_projection ctx observer stLinked _
                        receiver .ready _ hReceiverObjHigh hObjInvLink hPend,
                        hProjLink, hProjIpc, hProjPop]
          · rw [ite_eq_right hLk] at hStep
            cases hIpc : storeTcbIpcStateAndMessage st1 sender .ready none with
            | error e => rw [hIpc] at hStep; cases hStep
            | ok st2 =>
              rw [hIpc] at hStep
              dsimp only at hStep
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2
                  sender _ _ hObjInv1 hIpc
              have hProjIpc := storeTcbIpcStateAndMessage_preserves_projection ctx observer
                  st1 st2 sender _ _ hSenderObjHigh hObjInv1 hIpc
              have hProjEns := updateTcb_high_preserves_projection ctx observer st2 sender
                (TCB.inactiveAfterCall true) hSenderObjHigh hObjInv2
              have hObjInvEns := SystemState.updateTcb_preserves_objects_invExt st2 sender
                (TCB.inactiveAfterCall true) hObjInv2
              cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb sender
                  (TCB.inactiveAfterCall true)) receiver .ready
                  (some (blockedSenderMessage st1 sender senderTcb)) with
              | error e => rw [hPend] at hStep; cases hStep
              | ok st3 =>
                rw [hPend] at hStep
                cases hStep
                rw [storeTcbIpcStateAndMessage_preserves_projection ctx observer
                    _ _ receiver .ready _ hReceiverObjHigh hObjInvEns hPend, hProjEns, hProjIpc,
                    hProjPop]
        · cases hIpc : storeTcbIpcStateAndMessage st1 sender .ready none with
          | error e => rw [hIpc] at hStep; cases hStep
          | ok st2 =>
            rw [hIpc] at hStep
            dsimp only at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2
                sender _ _ hObjInv1 hIpc
            have hProjIpc := storeTcbIpcStateAndMessage_preserves_projection ctx observer
                st1 st2 sender _ _ hSenderObjHigh hObjInv1 hIpc
            have hProjWake := wakeThread_preserves_projection ctx observer st2 sender
              executingCore hSenderHigh hSenderObjHigh hObjInv2
            have hObjInvW := wakeThread_preserves_objects_invExt st2 sender executingCore hObjInv2
            cases hPend : storeTcbIpcStateAndMessage (wakeThread st2 sender executingCore).1
                receiver .ready (some (blockedSenderMessage st1 sender senderTcb)) with
            | error e => rw [hPend] at hStep; cases hStep
            | ok st3 =>
              rw [hPend] at hStep
              cases hStep
              rw [storeTcbIpcStateAndMessage_preserves_projection ctx observer
                  _ _ receiver .ready _ hReceiverObjHigh hObjInvW hPend, hProjWake, hProjIpc,
                  hProjPop]
    | none =>
      simp only [hSendHead] at hStep
      cases hClean : cleanupPreReceiveDonationMigrated st receiver with
      | error e => rw [hClean] at hStep; cases hStep
      | ok stClean =>
        rw [hClean] at hStep
        dsimp only at hStep
        have hProjClean := cleanupPreReceiveDonationMigrated_preserves_projection
          (ctx := ctx) (observer := observer) hValid hReceiverHigh hObjInv hIdxComplete
          hBind hClean
        have hObjInvClean := cleanupPreReceiveDonationMigrated_preserves_objects_invExt st stClean
          receiver hObjInv hClean
        have hBack : ∀ ep', stClean.objects[endpointId]? = some (.endpoint ep') →
            st.objects[endpointId]? = some (.endpoint ep') := by
          intro ep' hE
          obtain ⟨s0, hC, rfl⟩ := cleanupPreReceiveDonationMigrated_ok_decompose hClean
          obtain rfl := (cleanupPreReceiveDonationChecked_ok_eq_cleanup st s0 receiver hC).symm
          exact cleanupPreReceiveDonation_endpoint_backward st receiver hObjInv endpointId ep'
            (endpoint_back_of_agreeOffReleaseLinks (preReceiveReturnMigration_agree _ _ _) hE)
        have hAClean : WaitRing.RingFieldsAgree st.objects stClean.objects := by
          obtain ⟨s0, hC, rfl⟩ := cleanupPreReceiveDonationMigrated_ok_decompose hClean
          obtain rfl := (cleanupPreReceiveDonationChecked_ok_eq_cleanup st s0 receiver hC).symm
          exact (ringFieldsAgree_cleanupPreReceiveDonation receiver hObjInv).trans
            (ringFieldsAgree_of_agreeOffReleaseLinks (preReceiveReturnMigration_agree _ _ _))
        cases hEnq : endpointQueueEnqueue endpointId true receiver stClean with
        | error e => rw [hEnq] at hStep; cases hStep
        | ok st1 =>
          rw [hEnq] at hStep
          dsimp only at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId true
              receiver stClean st1 hObjInvClean hEnq
          have hProjEnq := endpointQueueEnqueue_preserves_projection ctx observer
              endpointId true receiver stClean st1 hEndpointHigh hReceiverObjHigh
              (fun t hN => hRecvJoinHigh t (endpointJoinNeighbours_names_of_back hAClean hBack hRings hN))
              hObjInvClean hEnq
          cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId)
              none with
          | error e => rw [hIpc] at hStep; cases hStep
          | ok st2 =>
            rw [hIpc] at hStep
            dsimp only at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2
              receiver _ _ hObjInv1 hIpc
            have hProjTail : projectState ctx observer st2 = projectState ctx observer st := by
              rw [storeTcbIpcStateAndMessage_preserves_projection ctx observer st1 st2 receiver _ _
                  hReceiverObjHigh hObjInv1 hIpc, hProjEnq, hProjClean]
            cases hGetTcb : st2.getTcb? receiver with
            | none =>
              rw [hGetTcb] at hStep
              cases hStep
              rw [removeRunnableOnCore_preserves_projection ctx observer st2 receiver
                executingCore hReceiverHigh, hProjTail]
            | some rTcb =>
              rw [hGetTcb] at hStep
              dsimp only at hStep
              split at hStep
              · cases hStash : storeObject receiver.toObjId
                    (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId })
                    (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => rw [hStash] at hStep; cases hStep
                | ok stashPair =>
                  obtain ⟨⟨⟩, stStashed⟩ := stashPair
                  rw [hStash] at hStep
                  cases hStep
                  rw [removeRunnableOnCore_preserves_projection ctx observer stStashed receiver
                      executingCore hReceiverHigh,
                    storeObject_preserves_projection ctx observer _ stStashed receiver.toObjId _
                      hReceiverObjHigh
                      (SystemState.recordReplyStasher_objects_invExt _ _ _ hObjInv2) hStash,
                    recordReplyStasher_preserves_projection ctx observer st2 _ receiver hObjInv2,
                    hProjTail]
              · cases hStep

/-- **An install of a transferred capability is invisible** when the receive
slot's CNode and the source slot's CNode are hidden: the insert, a store of the
receive slot's CNode; the derivation edge, links the projection does not show;
and an untyped source set full, a store of the source slot's CNode. -/
theorem ipcTransferSingleCap_preserves_projection {cap : Capability} {srcNode : SlotRef}
    {dst : CSpaceAddr} {st st' : SystemState}
    (hSrcHigh : objectObservable ctx observer srcNode.cnode = false)
    (hDstHigh : objectObservable ctx observer dst.cnode = false)
    (hObjInv : st.objects.invExt)
    (hStep : ipcTransferSingleCap cap srcNode dst st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨_, stIns, -, -, -, hInsert, rfl⟩ := ipcTransferSingleCap_ok_cases hStep
  have hInvIns := cspaceInsertSlot_preserves_objects_invExt st stIns dst _ hObjInv hInsert
  rw [untypedSourceSetFull_preserves_projection ctx observer _ srcNode cap hSrcHigh
      ((SystemState.cdtAddChild_agreeObjects hInvIns srcNode dst .ipcTransfer).2),
    projectState_cdtAddChild ctx observer _ _ _ _ hInvIns]
  obtain ⟨_, -, -, -, hStore⟩ := cspaceInsertSlot_ok_decompose st stIns dst _ hInsert
  exact storeObject_preserves_projection ctx observer st stIns dst.cnode _ hDstHigh hObjInv hStore

/-- **What a capability transfer writes, hidden**: the receive slot's CNode,
and the CNode of every slot the sender's request resolves to in the state the
transfer runs on. -/
def capTransferHidden (ctx : LabelingContext) (observer : IfObserver)
    (req : Option (Capability × Array SeLe4n.CPtr)) (target? : Option (TCB × Option CSpaceAddr))
    (s : SystemState) : Prop :=
  (∀ rtcb dst, target? = some (rtcb, some dst) → objectObservable ctx observer dst.cnode = false) ∧
  (∀ root addrs, req = some (root, addrs) → ∀ tc ∈ resolveExtraCaps root addrs true s,
    objectObservable ctx observer tc.srcSlot.cnode = false)

/-- **The rendezvous capability transfer (`receiveTransferCaps`) is invisible**
when what it writes is hidden (`capTransferHidden`): each badge it unwraps is a
physical-write record, and each install is
`ipcTransferSingleCap_preserves_projection`. -/
theorem receiveTransferCaps_preserves_projection
    {req : Option (Capability × Array SeLe4n.CPtr)} {endpointId : Option SeLe4n.ObjId}
    {target? : Option (TCB × Option CSpaceAddr)} {st st' : SystemState}
    {summary : CapTransferSummary}
    (h : capTransferHidden ctx observer req target? st) (hObjInv : st.objects.invExt)
    (hStep : receiveTransferCaps req endpointId target? st = .ok (summary, st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold receiveTransferCaps at hStep
  cases hReq : req with
  | none => rw [hReq] at hStep; cases hStep; rfl
  | some r =>
    obtain ⟨root, addrs⟩ := r
    rw [hReq] at hStep
    dsimp only at hStep
    by_cases hE : (resolveExtraCaps root addrs true st).isEmpty = true
    · rw [ite_eq_left hE] at hStep; cases hStep; rfl
    · rw [ite_eq_right hE] at hStep
      cases hT : target? with
      | none => rw [hT] at hStep; cases hStep; rfl
      | some t =>
        obtain ⟨rtcb, slot?⟩ := t
        rw [hT] at hStep
        dsimp only at hStep
        have hR := ipcUnwrapCaps_rel
          (fun a b => b.objects.invExt →
            a.objects.invExt ∧ projectState ctx observer a = projectState ctx observer b)
          (fun s hI => ⟨hI, rfl⟩)
          (fun _ _ _ h1 h2 hI =>
            let r := h2 hI
            let r' := h1 r.1
            ⟨r'.1, r'.2.trans r.2⟩)
          (fun s i b hI => ⟨by rw [recordUnwrappedBadge_objects]; exact hI, by
            unfold recordUnwrappedBadge
            split <;> rfl⟩)
          (fun dst s s' tc hS ⟨i, hi⟩ hI0 hI => ⟨ipcTransferSingleCap_preserves_objects_invExt
              _ _ _ _ _ hI hI0,
            ipcTransferSingleCap_preserves_projection
              (h.2 root addrs hReq tc (Array.mem_of_getElem? hi))
              (h.1 rtcb dst (by rw [hT, hS])) hI hI0⟩)
          hStep
        exact (hR hObjInv).2

/-- **The live receive with its capabilities (`endpointReceiveWithCapsOnCore`)
is invisible**: the per-core receive
(`endpointReceiveOnCore_preserves_projection`), then, on a rendezvous, the
transfer of the dequeued sender's capabilities
(`receiveTransferCaps_preserves_projection`), whose sources are read on the
state the receive leaves, which keeps every CNode's slots
(`endpointReceiveOnCore_cnodeSlotsKept`). -/
theorem endpointReceiveWithCapsOnCore_preserves_projection {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {replyId : Option SeLe4n.ReplyId} {executingCore : CoreId}
    {st st' : SystemState}
    {r : SeLe4n.ThreadId × CapTransferSummary × Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hEndpointHigh : objectObservable ctx observer endpointId = false)
    (hReceiverHigh : threadObservable ctx observer receiver = false)
    (hSendQueueHeadHigh : ∀ ep sender, st.objects[endpointId]? = some (.endpoint ep) →
        ep.sendHead = some sender → threadObservable ctx observer sender = false)
    (hSendRingHigh : ∀ ep sender senderTcb t,
        st.objects[endpointId]? = some (.endpoint ep) →
        ep.sendHead = some sender →
        st.objects[sender.toObjId]? = some (.tcb senderTcb) →
        senderTcb.ringNeighbours.Names t →
        objectObservable ctx observer t.toObjId = false)
    (hRecvJoinHigh : ∀ t, (endpointJoinNeighbours st endpointId receiver).Names t →
        objectObservable ctx observer t.toObjId = false)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
        (receiveCapRequest st endpointId) (receiverCapTarget? st receiver) s)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hIdxComplete : objectIndexSetComplete st)
    (hBind : bindingLabelsEqual ctx st)
    (hStep : endpointReceiveWithCapsOnCore endpointId receiver replyId executingCore st =
      (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hKept := endpointReceiveOnCore_cnodeSlotsKept (endpointId := endpointId)
    (receiver := receiver) (replyId := replyId) (executingCore := executingCore) hObjInv
  have hI1 := endpointReceiveOnCore_preserves_objects_invExt endpointId receiver replyId
    executingCore st hObjInv
  unfold endpointReceiveWithCapsOnCore at hStep
  cases hLeg : endpointReceiveOnCore endpointId receiver replyId executingCore st with
  | mk st1 res =>
    rw [hLeg] at hStep hKept hI1
    dsimp only at hStep hKept hI1
    cases res with
    | error e => cases hStep
    | ok p =>
      obtain ⟨senderId, sgi⟩ := p
      have hP1 := endpointReceiveOnCore_preserves_projection (ctx := ctx) (observer := observer)
        hValid hEndpointHigh hReceiverHigh hSendQueueHeadHigh hSendRingHigh
        hRecvJoinHigh hObjInv hRings hIdxComplete hBind hLeg
      dsimp only at hStep
      split at hStep
      · cases hStep; exact hP1
      · cases hT : receiveTransferCaps (receiveCapRequest st endpointId) (some endpointId)
            (receiverCapTarget? st receiver) st1 with
        | error e => rw [hT] at hStep; cases hStep
        | ok q =>
          obtain ⟨summary, st2⟩ := q
          rw [hT] at hStep
          cases hStep
          exact (receiveTransferCaps_preserves_projection (hTransfer st1 hKept) hI1 hT).trans hP1

/-- **seL4-MCS's return of a context (`schedContextReturnPerform`) is
invisible** when the context and the thread are hidden: the context's thread
link and the thread's binding codes, each in its hidden slot, the reschedule
flags, which no view shows, and the purge, a release edit of the hidden
context. -/
theorem schedContextReturnPerform_preserves_projection {st : SystemState}
    {vS : SeLe4n.ValidObjId} {tid : SeLe4n.ThreadId}
    (hS : objectObservable ctx observer vS.val = false)
    (hT : objectObservable ctx observer tid.toObjId = false) (hInv : st.objects.invExt) :
    projectState ctx observer (schedContextReturnPerform st vS tid) =
      projectState ctx observer st := by
  unfold schedContextReturnPerform
  refine (purgeReplenishment_preserves_projection ctx observer _
    (SeLe4n.SchedContextId.ofObjId vS.val) hS).trans ?_
  unfold schedContextReturnLinks
  split
  · rfl
  · rename_i sc hSc _
    split
    · rfl
    · dsimp only
      rw [markKeyChangeFor_preserves_projection, markCandidacyGainFor_preserves_projection]
      have hAdm := SystemState.rewriteAdmissible_schedContext hSc { sc with boundThreadCode := 0 }
      have hI1 := SystemState.rewriteObject_preserves_objects_invExt st vS.val _ hAdm hInv
      have h1 := rewriteObject_lowEquivalent (ctx := ctx) (observer := observer) st vS.val _
        hAdm hInv hS bootCoreId
      have h2 := updateTcb_high_preserves_projection ctx observer _ tid
        (fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 }) hT hI1
      split <;> exact h2.trans h1

/-- **What seL4's return guard admits is hidden** under equal binding labels
at a hidden thread: the context it returns is the thread's own
(`schedContextReturnAdmitted`), which carries the thread's label. -/
theorem schedContextReturnAdmitted_hidden {st : SystemState} {vS : SeLe4n.ValidObjId}
    {vT : SeLe4n.ValidThreadId} (hBind : bindingLabelsEqual ctx st)
    (hT : threadObservable ctx observer vT.val = false)
    (hA : schedContextReturnAdmitted st vS vT = true) :
    objectObservable ctx observer vS.val = false := by
  unfold schedContextReturnAdmitted at hA
  cases hSc : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vS.val) with
  | none => rw [hSc] at hA; cases hA
  | some sc =>
    rw [hSc] at hA
    dsimp only at hA
    cases hTcb : st.getTcb? vT.val with
    | none => rw [hTcb] at hA; cases hA
    | some tcb =>
      rw [hTcb] at hA
      dsimp only at hA
      have hB : tcb.schedContextBinding.scId? = some (SeLe4n.SchedContextId.ofObjId vS.val) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hA; exact hA.2
      have hL := hBind.bound ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb) hB
      unfold objectObservable
      unfold threadObservable at hT
      rw [SeLe4n.SchedContextId.toObjId_ofObjId] at hL
      rw [← hL]
      exact hT

/-- **The receive's return (`receiveReturnSchedContext`) is invisible** at a
hidden receiver under equal binding labels. -/
theorem receiveReturnSchedContext_preserves_projection {blocks : Bool} {st : SystemState}
    {tid : SeLe4n.ThreadId} (hValid : LabelingContextValid ctx)
    (hT : threadObservable ctx observer tid = false) (hInv : st.objects.invExt)
    (hBind : bindingLabelsEqual ctx st) :
    projectState ctx observer (receiveReturnSchedContext blocks st tid) =
      projectState ctx observer st :=
  receiveReturnSchedContext_induct
    (fun a b => projectState ctx observer b = projectState ctx observer a)
    blocks st tid rfl fun vS vT hV hA => by
      subst hV
      exact schedContextReturnPerform_preserves_projection
        (schedContextReturnAdmitted_hidden hBind hT hA)
        (hValid.coherenceImpliesObjectHigh observer _ hT) hInv

/-- **The cross-core call donation (`applyCallDonationOnCore`) is invisible**
when the caller, the receiver and the context lent are hidden: the donation
(`applyCallDonation_preserves_projection`), then the move of the context's
replenishment to the donee's core, a release edit of the hidden context. -/
theorem applyCallDonationOnCore_preserves_projection {st st' : SystemState}
    {callerV receiverV : SeLe4n.ValidThreadId} {donorHome doneeHome : CoreId}
    (hCtx : ∀ s, callDonationSchedContext? st callerV.val receiverV.val = some s →
      objectObservable ctx observer s.toObjId = false)
    (hCaller : objectObservable ctx observer callerV.val.toObjId = false)
    (hReceiver : objectObservable ctx observer receiverV.val.toObjId = false)
    (hInv : st.objects.invExt)
    (h : applyCallDonationOnCore st callerV receiverV donorHome doneeHome = .ok st') :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨st1, hDon, hArm⟩ := applyCallDonationOnCore_ok_decompose st st' callerV receiverV
    donorHome doneeHome h
  have hP1 := applyCallDonation_preserves_projection ctx observer st callerV receiverV st1 hDon
    hInv hCtx hCaller hReceiver
  rcases hArm with ⟨-, rfl⟩ | ⟨scId, hSc, rfl⟩
  · exact hP1
  · exact (lowEquivalent_smp_of_releaseEdit
      (migrateSchedContextReplenishment_releaseOnlyWrite _ scId _ _)
      (releaseWriteAt.migrateSchedContextReplenishment _ scId _ _) (hCtx scId hSc)
      bootCoreId).trans hP1

/-- **The receive's rendezvous hand-off (`applyReceiveRendezvousDonation`) is
invisible** when the receiver and the thread it dequeued are hidden, with the
context a dequeued `Call` lends
(`applyCallDonationOnCore_preserves_projection`). -/
theorem applyReceiveRendezvousDonation_preserves_projection {st st' : SystemState}
    {receiver dequeued : SeLe4n.ThreadId}
    (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer receiver = false)
    (hDequeuedHigh : threadObservable ctx observer dequeued = false)
    (hCtx : ∀ s, callDonationSchedContext? st dequeued receiver = some s →
      objectObservable ctx observer s.toObjId = false)
    (hInv : st.objects.invExt)
    (h : applyReceiveRendezvousDonation st receiver dequeued = .ok st') :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold applyReceiveRendezvousDonation at h
  split at h
  · unfold applyRendezvousCallDonation at h
    split at h
    · rename_i dV rV hD hR
      have hDv : dV.val = dequeued := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hD
      have hRv : rV.val = receiver := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hR
      subst hDv hRv
      exact applyCallDonationOnCore_preserves_projection hCtx
        (hValid.coherenceImpliesObjectHigh observer _ hDequeuedHigh)
        (hValid.coherenceImpliesObjectHigh observer _ hReceiverHigh) hInv h
    · cases h
  · cases h; rfl

/-- **The per-core wait (`notificationWaitOnCore`) is invisible** at a hidden
notification and a hidden waiter, the notification's wait-queue tail hidden: a
consumed word is a store of the notification and the waiter's state; a block
appends the waiter, writes its state and links it behind the old tail, then
removes it from the executing core's run queue. -/
theorem notificationWaitOnCore_preserves_projection {n : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {c : CoreId} {st st' : SystemState}
    {r : Option SeLe4n.Badge} (hValid : LabelingContextValid ctx)
    (hNtfnHigh : objectObservable ctx observer n = false)
    (hWaiterHigh : threadObservable ctx observer waiter = false)
    (hRingHigh : ∀ t, (notificationWaitRing st n waiter).Names t →
      objectObservable ctx observer t.toObjId = false)
    (hObjInv : st.objects.invExt)
    (h : notificationWaitOnCore n waiter c st = (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hWaiterObjHigh := hValid.coherenceImpliesObjectHigh observer waiter hWaiterHigh
  cases r with
  | none =>
    obtain ⟨ntfn, tcb, stA, stB, hPre, hL, hS, hT, rfl⟩ :=
      notificationWaitOnCore_blocked_cases h
    have hPB : ntfn.pendingBadge = none := by
      have hN := (SystemState.getNotification?_eq_some_iff _ _ _).mpr hPre
      cases hB : ntfn.pendingBadge with
      | none => rfl
      | some b =>
        exfalso
        unfold notificationWaitOnCore at h
        rw [hN] at h
        dsimp only at h
        rw [hB] at h
        dsimp only at h
        repeat' split at h
        all_goals simp_all
    have hLkA : lookupTcb stA waiter = some tcb :=
      lookupTcb_preserved_by_storeObject_notification hL hPre hObjInv hS
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLkA] at hT
    have hInvA := storeObject_preserves_objects_invExt st stA n _ hObjInv hS
    have hA : WaitRing.LeadsAgree st.objects stB.objects :=
      (ringFieldsAgree_of_storeObject_nonTcb (fun _ e => by rw [hPre] at e; cases e)
        (fun _ e => by cases e) hObjInv hS).leads.trans
      (leadsAgree_of_modifyTcb (f := fun t => TCB.setIpcState { t with pendingMessage := none }
        (.blockedOnNotification n))
        (fun _ => ⟨rfl, rfl, rfl⟩) hInvA hT)
    have hLinkHigh := linkNtfnWaiter_preserves_projection_of_agree ctx observer hA
      (.of_prev fun x => (tcbWordAt_of_modifyTcb (f := fun t => TCB.setIpcState
          { t with pendingMessage := none } (.blockedOnNotification n)) (fun _ => rfl) hInvA hT x).trans
        (tcbWordAt_of_storeObject_nonTcb (fun _ e => by rw [hPre] at e; cases e)
          (fun _ e => by cases e) hObjInv hS _ x))
      hWaiterObjHigh hRingHigh
    rw [notificationWaitHeadCode_of_objects hPre hPB] at hLinkHigh
    rw [removeRunnableOnCore_preserves_projection ctx observer _ waiter c hWaiterHigh,
      hLinkHigh,
      storeTcbIpcStateAndMessage_preserves_projection ctx observer stA stB waiter _ _
        hWaiterObjHigh hInvA hT,
      storeObject_preserves_projection ctx observer st stA n _ hNtfnHigh hObjInv hS]
  | some badge =>
    unfold notificationWaitOnCore at h
    cases hN : st.getNotification? n with
    | none =>
      rw [hN] at h
      dsimp only at h
      split at h <;> cases h
    | some ntfn =>
      rw [hN] at h
      dsimp only at h
      cases hB : ntfn.pendingBadge with
      | none =>
        rw [hB] at h
        dsimp only at h
        repeat' split at h
        all_goals simp_all
      | some b =>
        rw [hB] at h
        dsimp only at h
        cases hS : storeObject n _ st with
        | error e => rw [hS] at h; cases h
        | ok v =>
          obtain ⟨⟨⟩, stA⟩ := v
          rw [hS] at h
          dsimp only at h
          have hInvA := storeObject_preserves_objects_invExt st stA n _ hObjInv hS
          cases hT : storeTcbIpcState stA waiter .ready with
          | error e => rw [hT] at h; cases h
          | ok stB =>
            rw [hT] at h
            cases h
            rw [storeTcbIpcState_preserves_projection ctx observer stA _ waiter _ hWaiterObjHigh
                hInvA hT,
              storeObject_preserves_projection ctx observer st stA n _ hNtfnHigh hObjInv hS]

/-- A wait the checked dispatch admitted ran at a notification carrying the
waiter's label, hidden with it. -/
theorem notificationWaitCrossCoreDispatchChecked_ntfnHidden {n : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {c : CoreId} {st st' : SystemState} {r : Option SeLe4n.Badge}
    (hWaiterHigh : threadObservable ctx observer waiter = false)
    (h : notificationWaitCrossCoreDispatchChecked ctx n waiter c st = (st', .ok r)) :
    objectObservable ctx observer n = false := by
  have hL := notificationWaitCrossCoreDispatchChecked_label_of_ok h
  unfold objectObservable
  unfold threadObservable at hWaiterHigh
  rw [← hL]
  exact hWaiterHigh

/-- **The checked wait is invisible** at a hidden waiter: the gate admits only a
notification carrying the waiter's label, and the admitted wait is
`notificationWaitOnCore_preserves_projection`. -/
theorem notificationWaitCrossCoreDispatchChecked_preserves_projection {n : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {c : CoreId} {st st' : SystemState}
    {r : Option SeLe4n.Badge} (hValid : LabelingContextValid ctx)
    (hWaiterHigh : threadObservable ctx observer waiter = false)
    (hRingHigh : ∀ t, (notificationWaitRing st n waiter).Names t →
      objectObservable ctx observer t.toObjId = false)
    (hObjInv : st.objects.invExt)
    (h : notificationWaitCrossCoreDispatchChecked ctx n waiter c st = (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hN := notificationWaitCrossCoreDispatchChecked_ntfnHidden hWaiterHigh h
  have hF := notificationWaitCrossCoreDispatchChecked_fst_of_ok ctx n waiter c st st' r h
  unfold notificationWaitCrossCoreDispatchChecked at h
  split at h
  · split at h
    · cases h
    · rw [h] at hF
      exact notificationWaitOnCore_preserves_projection hValid hN hWaiterHigh hRingHigh hObjInv h
  · cases h

/-- **`maybeReturnSchedContext` is invisible** at a hidden thread when the
notification's context is hidden: the return writes only that context and the
thread. -/
theorem maybeReturnSchedContext_preserves_projection_of_context {st : SystemState}
    {n : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    (hT : objectObservable ctx observer tid.toObjId = false)
    (hCtx : ∀ s, notificationContext? st n = some s → objectObservable ctx observer s.toObjId = false)
    (hInv : st.objects.invExt) :
    projectState ctx observer (maybeReturnSchedContext st n tid) =
      projectState ctx observer st := by
  rcases maybeReturnSchedContext_cases st n tid with e | ⟨vS, vT, hV, ⟨ntfn, s, hN, hSc, hEq⟩, -, e⟩
  · rw [e]
  · rw [e]
    refine schedContextReturnPerform_preserves_projection ?_ hT hInv
    rw [← hEq]
    exact hCtx s (by simp only [notificationContext?, hN, Option.bind_some, hSc])

/-- **The signal completion is invisible** at a hidden receiver: the checked
wait runs at a notification carrying the receiver's label; a consumed word
writes the receiver's return frame and lends the notification's context, which
carries the notification's label under equal binding labels; a blocked wait
returns that same context to its notification. -/
theorem completeSignalArm_preserves_projection {tid : SeLe4n.ThreadId}
    {n : SeLe4n.ObjId} {c : CoreId} {st st' : SystemState}
    (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hRingHigh : ∀ t, (notificationWaitRing st n tid).Names t →
      objectObservable ctx observer t.toObjId = false)
    (hObjInv : st.objects.invExt) (hBind : bindingLabelsEqual ctx st)
    (h : completeSignalArm ctx tid n c st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hTo := hValid.coherenceImpliesObjectHigh observer tid hReceiverHigh
  have hCtxHidden : ∀ s, notificationContext? st n = some s →
      ctx.objectLabelOf n = ctx.objectLabelOf s.toObjId :=
    fun s hS => hBind.notificationContext hS
  unfold completeSignalArm at h
  generalize hW : notificationWaitCrossCoreDispatchChecked ctx n tid c st = w at h
  obtain ⟨st1, r⟩ := w
  cases r with
  | error e => cases h
  | ok r =>
    have hN := notificationWaitCrossCoreDispatchChecked_ntfnHidden hReceiverHigh hW
    have hCtxS : ∀ s, notificationContext? st n = some s →
        objectObservable ctx observer s.toObjId = false := by
      intro s hS
      unfold objectObservable at hN ⊢
      rw [← hCtxHidden s hS]
      exact hN
    have hP1 := notificationWaitCrossCoreDispatchChecked_preserves_projection hValid
      hReceiverHigh hRingHigh hObjInv hW
    have hF := notificationWaitCrossCoreDispatchChecked_fst_of_ok ctx n tid c st st1 r hW
    have hWait : notificationWaitOnCore n tid c st = (st1, .ok r) := by
      unfold notificationWaitCrossCoreDispatchChecked at hW
      split at hW
      · split at hW
        · cases hW
        · exact hW
      · cases hW
    have hInv1 : st1.objects.invExt := by
      have := notificationWaitCrossCoreDispatch_preserves_objects_invExt n tid c st hObjInv
      unfold notificationWaitCrossCoreDispatch at this
      rw [hWait] at this; exact this
    cases r with
    | some badge =>
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      have hAg := completeSignalArm_donationPre_ntfnContexts hObjInv hWait
      have hInvD := completeSignalArm_donationPre_objects_invExt hObjInv hWait
      have hS' : ∀ s, notificationContext? (Architecture.writeReturnFrameToTcb st1 tid
          (Architecture.badgeReturnFrame st1 tid badge)) n = some s →
          objectObservable ctx observer s.toObjId = false := by
        intro s hS
        rw [notificationContext?_congr hAg] at hS
        exact hCtxS s hS
      exact (maybeDonateSchedContext_lowEquivalent _ n tid hInvD hReceiverHigh hTo hS'
        bootCoreId).trans
        ((writeReturnFrameToTcb_preserves_projection ctx observer st1 tid _ hTo hInv1).trans hP1)
    | none =>
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      have hAg := (notificationWaitOnCore_blocked_frames hObjInv hWait).2
      rw [maybeReturnSchedContext_preserves_projection_of_context hTo
        (fun s hS => hCtxS s (by rw [notificationContext?_congr hAg] at hS; exact hS)) hInv1, hP1]

/-- The return keeps the object index: its writes rewrite a thread's and a
context's slot in place and move the context's release links. -/
theorem schedContextReturnPerform_objectIndexSet (st : SystemState) (vS : SeLe4n.ValidObjId) (t : SeLe4n.ThreadId) :
    (schedContextReturnPerform st vS t).objectIndexSet = st.objectIndexSet := by
  have hR : ∀ s : SystemState, (SchedContextOps.purgeReplenishment s
      (SeLe4n.SchedContextId.ofObjId vS.val)).objectIndexSet = s.objectIndexSet := by
    intro s
    unfold SchedContextOps.purgeReplenishment SystemState.releaseRemoveAnywhere
    split
    · rename_i d _
      have hF := (SystemState.releaseRemoveOn_releaseOnlyWrite s d (SeLe4n.SchedContextId.ofObjId vS.val)).fields
      rw [hF]
    · rfl
  unfold schedContextReturnPerform
  rw [hR]
  unfold schedContextReturnLinks
  split
  · rfl
  · split
    · rfl
    · rw [markKeyChangeFor_objectIndexSet, markCandidacyGainFor_objectIndexSet]
      split
      · show (SystemState.updateTcb _ _ _).objectIndexSet = _
        rw [SystemState.updateTcb_objectIndexSet]; rfl
      · rw [SystemState.updateTcb_objectIndexSet]; rfl

/-- The receive's return keeps the object index complete: every slot it writes
held an object before. -/
theorem receiveReturnSchedContext_objectIndexSetComplete (blocks : Bool) (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hC : objectIndexSetComplete st) :
    objectIndexSetComplete (receiveReturnSchedContext blocks st tid) :=
  receiveReturnSchedContext_induct (fun _ b => objectIndexSetComplete b) blocks st tid hC
    fun vS _ _ _ => by
      intro oid hne
      rw [schedContextReturnPerform_objectIndexSet]
      apply hC oid
      rcases schedContextReturnPerform_objects st vS tid hInv oid with e | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩
      · rw [e] at hne; exact hne
      · rw [h1]; simp
      · rw [h1]; simp

/-- The holder a receive's busy reply cancels is one the receiver flows to. -/
theorem recvBusyReplyHolderCode_flows {tid : SeLe4n.ThreadId} {gate : SyscallGate}
    {decoded : SyscallDecodeResult} {st : SystemState} {k : UInt32}
    (h : recvBusyReplyHolderCode ctx tid gate decoded st = k) (hk : k ≠ 0) :
    securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf ⟨k⟩) = true := by
  unfold recvBusyReplyHolderCode at h
  split at h
  · exact absurd h.symm hk
  · split at h
    · exact absurd h.symm hk
    · dsimp only at h
      split at h
      · exact absurd h.symm hk
      · split at h
        · rename_i hF
          rw [h] at hF
          exact hF
        · exact absurd h.symm hk

/-- A thread a hidden thread flows to is hidden. -/
theorem threadHigh_of_flowsTo {a b : SeLe4n.ThreadId}
    (hF : securityFlowsTo (ctx.threadLabelOf a) (ctx.threadLabelOf b) = true)
    (hA : threadObservable ctx observer a = false) : threadObservable ctx observer b = false := by
  cases hB : threadObservable ctx observer b with
  | false => rfl
  | true =>
    unfold threadObservable at hA hB
    rw [securityFlowsTo_trans _ _ _ hF hB] at hA
    cases hA

/-- **A reply holder's cancel (`cancelReplyHolder`) is invisible** at a hidden
holder, with the context its reply frame heads: the IPC cancel
(`cancelIpcKeepingContexts_preserves_projection_of_hidden`), the inheritance
revert from the hidden server, then the `Inactive` write in the holder's slot. -/
theorem cancelReplyHolder_preserves_projection {st : SystemState} {holder : SeLe4n.ThreadId}
    (hValid : LabelingContextValid ctx)
    (hHolderHigh : threadObservable ctx observer holder = false)
    (hRh : ∀ tcb, st.getTcb? holder = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hRings : waitRingsConsistent st) (hIdx : objectIndexSetComplete st)
    (hInv : st.objects.invExt) :
    projectState ctx observer (cancelReplyHolder st holder) = projectState ctx observer st := by
  rcases cancelReplyHolder_cases st holder with e | ⟨tcb, hL, -, e⟩ <;> rw [e]
  have hT := getTcb?_of_lookupTcb st holder tcb hL
  have hP1 := cancelIpcKeepingContexts_preserves_projection_of_hidden (t := holder) hValid
    hHolderHigh hInv hQ hN hRings hIdx hT (hRh tcb hT)
  have hInv1 := (LendersStep.cancelIpcKeepingContexts (ctx := ctx) st holder tcb hInv).invExt
  rw [updateTcb_high_preserves_projection ctx observer _ holder _
    (hValid.coherenceImpliesObjectHigh observer holder hHolderHigh)
    hInv1, hP1]

/-- **A receive's busy-reply cancel (`cancelRecvBusyReply`) is invisible** at a
hidden receiver: the holder it cancels is one the receiver flows to, so hidden
with it (`recvBusyReplyHolderCode_flows`), and the cancel is
`cancelReplyHolder_preserves_projection`. -/
theorem cancelRecvBusyReply_preserves_projection {tid : SeLe4n.ThreadId} {gate : SyscallGate}
    {decoded : SyscallDecodeResult} {st : SystemState}
    (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hRh : ∀ k tcb, recvBusyReplyHolderCode ctx tid gate decoded st = k → k ≠ 0 →
      st.getTcb? ⟨k⟩ = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hRings : waitRingsConsistent st) (hIdx : objectIndexSetComplete st)
    (hInv : st.objects.invExt) :
    projectState ctx observer (cancelRecvBusyReply ctx tid gate decoded st) =
      projectState ctx observer st := by
  unfold cancelRecvBusyReply
  generalize hC : recvBusyReplyHolderCode ctx tid gate decoded st = k
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    exact cancelReplyHolder_preserves_projection hValid
      (threadHigh_of_flowsTo (recvBusyReplyHolderCode_flows hC h0) hReceiverHigh)
      (hRh k · hC h0) hQ hN hRings hIdx hInv

/-- **The thread a call donation lends from is the caller's context**, so a
hidden caller's donated context is hidden under equal binding labels. -/
theorem callDonationSchedContext?_hidden {st : SystemState} (hBind : bindingLabelsEqual ctx st)
    {caller receiver : SeLe4n.ThreadId} {s : SeLe4n.SchedContextId}
    (hC : threadObservable ctx observer caller = false)
    (h : callDonationSchedContext? st caller receiver = some s) :
    objectObservable ctx observer s.toObjId = false := by
  unfold callDonationSchedContext? at h
  split at h
  · split at h
    · split at h
      · rename_i cTcb hL
        exact hBind.threadContextHidden (lookupTcb_some_objects _ _ _ hL)
          ((SeLe4n.Kernel.SchedContextBinding.scId?_ofCodes_eq_some_iff _ _ _).mp h) hC
      · cases h
    · cases h
  · cases h

/-- A receive that completes its bound notification finds a word there. -/
theorem receiveCompletesSignal_pendingBadge {st : SystemState} {tid : SeLe4n.ThreadId}
    (h : receiveCompletesSignal ctx st tid = true) (ntfn : Notification)
    (hN : st.getNotification? (receiverBoundNotification st tid) = some ntfn) :
    ntfn.pendingBadge.isSome = true := by
  unfold receiveCompletesSignal at h
  unfold receiverBoundNotification at hN
  cases hT : st.getTcb? tid with
  | none => rw [hT] at h; cases h
  | some t =>
    rw [hT] at h hN
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨_, hB⟩, _⟩ := h
    rw [hN] at hB
    exact hB

/-- **What the receive's rendezvous leg writes beyond the receiver and the
endpoint, read at the state the leg runs from** (after seL4-MCS's return):
the first waiting sender and the ring neighbours its pop relinks, the
neighbours the receiver would join beside, and the capability transfer's CNodes (`capTransferHidden`, the hidden-target kind the
authority policy derives). -/
def receiveLegHidden (ctx : LabelingContext) (observer : IfObserver) (st : SystemState)
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId) : Prop :=
  (∀ ep sender, st.objects[endpointId]? = some (.endpoint ep) →
      ep.sendHead = some sender → threadObservable ctx observer sender = false) ∧
  (∀ ep sender senderTcb t,
      st.objects[endpointId]? = some (.endpoint ep) →
      ep.sendHead = some sender →
      st.objects[sender.toObjId]? = some (.tcb senderTcb) →
      senderTcb.ringNeighbours.Names t →
      objectObservable ctx observer t.toObjId = false) ∧
  (∀ t, (endpointJoinNeighbours st endpointId receiver).Names t →
      objectObservable ctx observer t.toObjId = false) ∧
  (∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (receiveCapRequest st endpointId) (receiverCapTarget? st receiver) s)

/-- WS-WQ: **a receive that completes a signal joins no ring**: the bound
notification holds a word, so its wait reads no first waiter and names no ring
neighbour. -/
theorem receiveCompletesSignal_waitRing_empty {st : SystemState} {tid t : SeLe4n.ThreadId}
    (h : receiveCompletesSignal ctx st tid = true) :
    ¬ (notificationWaitRing st (receiverBoundNotification st tid) tid).Names t := by
  intro ht
  have h0 : notificationWaitHeadCode st (receiverBoundNotification st tid) = 0 := by
    unfold notificationWaitHeadCode
    cases hN : st.getNotification? (receiverBoundNotification st tid) with
    | none => rfl
    | some ntfn =>
      have hB := receiveCompletesSignal_pendingBadge h ntfn hN
      dsimp only
      cases e : ntfn.pendingBadge with
      | none => rw [e] at hB; cases hB
      | some _ => rfl
  unfold notificationWaitRing ringJoinNeighbours at ht
  dsimp only at ht
  rw [h0, ite_eq_left rfl] at ht
  rcases ht with e | e | e | e <;> cases e

/-- WS-WQ: **every ring neighbour a join names carries the first waiter's
label**: the waiter the newcomer joins before is the first or one the walk
reached over run leader links (`WaitRing.label_insertPoint`), and its
predecessor and previous run leader are named by its own links
(`WaitRing.LinksLabelled`). -/
theorem ringJoinNeighbours_label {o : ObjectStore} {h : UInt32} {waiter t : SeLe4n.ThreadId}
    {c : SecurityLabel} (hL : WaitRing.LinksLabelled (threadWordLabel ctx) o)
    (hJ : WaitRing.JoinHeld o h waiter.word) (hH : h ≠ 0 → threadWordLabel ctx h = c)
    (ht : (ringJoinNeighbours o h waiter).Names t) : ctx.threadLabelOf t = c := by
  have key : ∀ w, WaitRing.InClass (threadWordLabel ctx) c w →
      SeLe4n.ThreadId.ofLinkCode w = some t → ctx.threadLabelOf t = c := by
    intro w hw ho
    unfold SeLe4n.ThreadId.ofLinkCode at ho
    split at ho
    · cases ho
    · next hw0 => cases ho; exact hw.resolve_left hw0
  unfold ringJoinNeighbours at ht
  by_cases h0 : h = 0
  · rw [ite_eq_left h0] at ht
    rcases ht with e | e | e | e <;> cases e
  rw [ite_eq_right h0] at ht
  dsimp only at ht
  have hH := hH h0
  obtain ⟨hJh, hJb⟩ := hJ h0
  generalize hb : WaitRing.insertPoint o h waiter.word = b at ht hJb
  have hc : threadWordLabel ctx (if b ≠ 0 then b else h) = c := by
    by_cases hb0 : b ≠ 0
    · rw [ite_eq_left hb0]
      rw [← hb] at hb0 ⊢
      exact (WaitRing.label_insertPoint hL hb0).trans hH
    · rw [ite_eq_right hb0]; exact hH
  have hHc : WaitRing.HeldAt o (if b ≠ 0 then b else h) := by
    by_cases hb0 : b ≠ 0
    · rw [ite_eq_left hb0]; exact hJb hb0
    · rw [ite_eq_right hb0]; exact hJh
  generalize (if b ≠ 0 then b else h) = c' at ht hc hHc
  obtain ⟨_, hpc, _, hgp⟩ := hL.read hHc hc
  rcases ht with e | e | e | e
  · exact key _ hpc e
  · exact key _ (.inr hc) e
  · dsimp only at e
    split at e
    · exact key _ hgp e
    · cases e
  · cases e

/-- WS-WQ WQ3.3: a notification wait's join reads only pairs the ring holds. -/
theorem waitRingsConsistent.ntfnJoinHeld {st : SystemState} (hC : waitRingsConsistent st)
    (nid : SeLe4n.ObjId) (t : WaitRing.Word) :
    WaitRing.JoinHeld st.objects (notificationWaitHeadCode st nid) t := by
  unfold notificationWaitHeadCode
  cases hNt : st.getNotification? nid with
  | none => exact fun h0 => absurd rfl h0
  | some ntfn =>
    dsimp only
    cases ntfn.pendingBadge with
    | some _ => exact fun h0 => absurd rfl h0
    | none =>
      obtain ⟨q, hq⟩ := hC.ntfnRing ((SystemState.getNotification?_eq_some_iff _ _ _).mp hNt)
      exact hC.joinHeld hq t

/-- WS-WQ WQ3.3: an endpoint block's join reads only pairs the ring holds. -/
theorem waitRingsConsistent.epJoinHeld {st : SystemState} (hC : waitRingsConsistent st)
    (eid : SeLe4n.ObjId) (t : WaitRing.Word) :
    ∀ ep, st.getEndpoint? eid = some ep → WaitRing.JoinHeld st.objects ep.waitHeadCode t :=
  fun _ hE => hC.joinHeld (hC.epRing ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE)).choose_spec t

/-- WS-WQ: **every ring neighbour a wait joins beside carries the
notification's label**: the first waiter does (`notificationLabelsAgree`), and
the join names only threads of the first waiter's label
(`ringJoinNeighbours_label`). -/
theorem notificationWaitRing_label {st : SystemState} {nid : SeLe4n.ObjId}
    {waiter t : SeLe4n.ThreadId} (hN : notificationLabelsAgree ctx st)
    (hJ : WaitRing.JoinHeld st.objects (notificationWaitHeadCode st nid) waiter.word)
    (ht : (notificationWaitRing st nid waiter).Names t) :
    ctx.threadLabelOf t = ctx.objectLabelOf nid := by
  unfold notificationWaitRing at ht
  refine ringJoinNeighbours_label hN.linksLabelled hJ (fun h0 => ?_) ht
  generalize hh : notificationWaitHeadCode st nid = h at h0
  unfold notificationWaitHeadCode at hh
  cases hNt : st.getNotification? nid with
  | none => rw [hNt] at hh; exact absurd hh.symm h0
  | some ntfn =>
    rw [hNt] at hh
    dsimp only at hh
    cases hB : ntfn.pendingBadge with
    | some _ => rw [hB] at hh; exact absurd hh.symm h0
    | none =>
      rw [hB] at hh
      dsimp only at hh
      have hG := (notificationLabelsAgree_notification hN hNt).2 ⟨h⟩ (by
        unfold Notification.waitHead SeLe4n.ThreadId.ofLinkCode
        rw [hh, ite_eq_right h0])
      unfold notificationFlowGate at hG
      exact ((twoWayLabelGate_iff_eq _ _).mp hG).symm

/-- WS-WQ: **every ring neighbour an endpoint block joins beside carries the
endpoint's label**: the first waiter does (`endpointQueueLabelsAgree`), and the
join names only threads of its label (`ringJoinNeighbours_label`). -/
theorem endpointJoinNeighbours_label {st : SystemState} {eid : SeLe4n.ObjId}
    {waiter t : SeLe4n.ThreadId} (hN : notificationLabelsAgree ctx st)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hJ : ∀ ep, st.getEndpoint? eid = some ep → WaitRing.JoinHeld st.objects ep.waitHeadCode waiter.word)
    (ht : (endpointJoinNeighbours st eid waiter).Names t) :
    ctx.threadLabelOf t = ctx.endpointLabelOf eid := by
  unfold endpointJoinNeighbours at ht
  cases hE : st.getEndpoint? eid with
  | none => rw [hE] at ht; rcases ht with e | e | e | e <;> cases e
  | some ep =>
    rw [hE] at ht
    refine ringJoinNeighbours_label hN.linksLabelled (hJ ep hE) (fun h0 => ?_) ht
    exact hQ eid _ ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) ⟨ep.waitHeadCode⟩ (by
      unfold Endpoint.waitHead SeLe4n.ThreadId.ofLinkCode
      rw [ite_eq_right h0])

/-- WS-WQ WQ3.3: an endpoint's first waiter has its pair held by the ring. -/
theorem waitRingsConsistent.ringHeld_of_waitHead {st : SystemState} (hC : waitRingsConsistent st)
    {e : SeLe4n.ObjId} {ep : Endpoint} (hE : st.objects[e]? = some (.endpoint ep))
    {r : SeLe4n.ThreadId} (hH : ep.waitHead = some r) {tcb : TCB}
    (hT : st.objects[r.toObjId]? = some (.tcb tcb)) : tcb.ringHeld = tcb := by
  have hc : ep.waitHeadCode = r.word ∧ r.word ≠ 0 := by
    unfold Endpoint.waitHead SeLe4n.ThreadId.ofLinkCode at hH
    split at hH
    · cases hH
    · next h0 => cases hH; exact ⟨rfl, h0⟩
  obtain ⟨q, hq⟩ := hC.epRing hE
  have hHd := hC.heldAt_head hq (hc.1 ▸ hc.2)
  rw [hc.1] at hHd
  exact TCB.ringHeld_of_holds (hHd tcb hT)

/-- WS-WQ: **a thread's ring neighbours carry its label** (the ring links'
labels, `notificationLabelsAgree`). -/
theorem ringNeighbours_label {st : SystemState} {tid t : SeLe4n.ThreadId} {tcb : TCB}
    (hN : notificationLabelsAgree ctx st) (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hHd : tcb.ringHeld = tcb)
    (ht : tcb.ringNeighbours.Names t) : ctx.threadLabelOf t = ctx.threadLabelOf tid := by
  obtain ⟨hn, hp, hgn, hgp⟩ := (hN _ _ hT).2
  rw [hHd] at hn hp
  have key : ∀ v, WaitRing.LinkIn (threadWordLabel ctx) tid.toObjId.word v →
      SeLe4n.ThreadId.ofLinkCode v = some t → ctx.threadLabelOf t = ctx.threadLabelOf tid :=
    fun v hv hu => LinkIn.label hv hu
  rcases ht with e | e | e | e
  · exact key _ hp e
  · exact key _ hn e
  · exact key _ hgp e
  · exact key _ hgn e

/-- **The resolved receive (`receiveResolvedArm`) is invisible** at a hidden
receiver the endpoint admitted (`hG`, the receive gate's label equation):
- a completed bound notification is `completeSignalArm_preserves_projection`,
  its wait-queue tail never read (the notification holds a word);
- a non-blocking miss writes the receiver's return frame;
- otherwise seL4-MCS's return (`receiveReturnSchedContext_preserves_projection`),
  the rendezvous leg with its transfer
  (`endpointReceiveWithCapsOnCore_preserves_projection`, its writes beyond
  the receiver and the endpoint `receiveLegHidden` at the leg's state), the
  hand-off (`applyReceiveRendezvousDonation_preserves_projection`: the dequeued
  thread is the receiver or a sender at the queue's head, and the context a
  call lends is that sender's own, hidden under equal binding labels), and the
  delivered message staged in the receiver's slot. -/
theorem receiveResolvedArm_preserves_projection {decoded : SyscallDecodeResult}
    {gate : SyscallGate} {tid : SeLe4n.ThreadId} {epId : SeLe4n.ObjId} {ec : CoreId}
    {st st' : SystemState} (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hG : ctx.threadLabelOf tid = ctx.endpointLabelOf epId)
    (hLeg : receiveLegHidden ctx observer
      (receiveReturnSchedContext (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st tid)
      epId tid)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hIdx : objectIndexSetComplete st)
    (hLend : lendingLabelsEqual ctx st)
    (h : receiveResolvedArm ctx decoded gate tid epId ec st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold receiveResolvedArm at h
  split at h
  · cases h
  by_cases hSig : receiveCompletesSignal ctx st tid = true
  · simp only [hSig, ↓reduceIte] at h
    exact completeSignalArm_preserves_projection hValid hReceiverHigh
      (fun _ ht => absurd ht (receiveCompletesSignal_waitRing_empty hSig))
      hObjInv hLend.2 h
  simp only [Bool.not_eq_true] at hSig
  by_cases hNb : receiveFindsNothing (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st
      epId = true
  · simp only [hSig, Bool.false_eq_true, hNb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
      true_and] at h
    subst h
    exact writeReturnFrameToTcb_preserves_projection ctx observer st tid _
      (hValid.coherenceImpliesObjectHigh observer tid hReceiverHigh) hObjInv
  simp only [Bool.not_eq_true] at hNb
  simp only [hSig, hNb, Bool.false_eq_true, ↓reduceIte] at h
  rename_i r _
  generalize hR : receiveReturnSchedContext (Syscall.wordReceiveBlocks (callerSyscallWord st tid))
    st tid = stR at h hLeg
  have hPR : projectState ctx observer stR = projectState ctx observer st := by
    rw [← hR]
    exact receiveReturnSchedContext_preserves_projection hValid hReceiverHigh hObjInv hLend.2
  have hInvR : stR.objects.invExt := by
    rw [← hR]; exact receiveReturnSchedContext_objects_invExt _ st tid hObjInv
  have hBindR : bindingLabelsEqual ctx stR := by
    rw [← hR]
    exact ((LendersStep.receiveReturnSchedContext (ctx := ctx) _ st tid hObjInv).stage hLend).2
  have hIdxR : objectIndexSetComplete stR := by
    rw [← hR]; exact receiveReturnSchedContext_objectIndexSetComplete _ st tid hObjInv hIdx
  have hEpHigh : objectObservable ctx observer epId = false :=
    endpointObjectHigh_of_admittedThreadHigh ctx observer epId tid hValid
      (by rw [hG]; exact securityFlowsTo_refl _) hReceiverHigh
  split at h
  · rename_i st1 dequeued summary sgi hRecv
    split at h
    · cases h
    rename_i stDon hHand
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    have hP1 := endpointReceiveWithCapsOnCore_preserves_projection hValid hEpHigh
      hReceiverHigh hLeg.1 hLeg.2.1 hLeg.2.2.1 hLeg.2.2.2 hInvR
      (hR ▸ receiveReturnSchedContext_preserves_waitRingsConsistent _ st tid hObjInv hRings)
      hIdxR hBindR hRecv
    have hInv1 : st1.objects.invExt := by
      have := endpointReceiveWithCapsOnCore_preserves_objects_invExt epId tid r ec stR hInvR
      rw [hRecv] at this; exact this
    have hDeq : threadObservable ctx observer dequeued = false ∧
        ∀ s, callDonationSchedContext? st1 dequeued tid = some s →
          objectObservable ctx observer s.toObjId = false := by
      rcases endpointReceiveWithCapsOnCore_dequeued_cases hRecv with rfl | ⟨ep, _, hEp, hH, _⟩
      · refine ⟨hReceiverHigh, fun s hS => ?_⟩
        rw [callDonationSchedContext?_self] at hS
        cases hS
      · have hDH := hLeg.1 ep dequeued hEp hH
        refine ⟨hDH, fun s hS => ?_⟩
        have hSame := endpointReceiveWithCapsOnCore_sameSchedContextBindings_of_rendezvous
          epId tid r ec stR ep dequeued hInvR
          ((SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hEp) hH
        rw [hRecv] at hSame
        exact callDonationSchedContext?_hidden hBindR hDH
          (callDonationSchedContext?_some_of_sameSchedContextBindings hSame dequeued tid s hS)
    have hP2 := applyReceiveRendezvousDonation_preserves_projection hValid
      hReceiverHigh hDeq.1 hDeq.2 hInv1 hHand
    have hInvDon := applyReceiveRendezvousDonation_preserves_objects_invExt _ _ _ _ hInv1 hHand
    rw [stageDeliveredMessage_preserves_projection ctx observer stDon tid _
      (hValid.coherenceImpliesObjectHigh observer tid hReceiverHigh) hInvDon, hP2, hP1, hPR]
  · cases h

/-- **The `.receive` arm's operation is invisible** at a hidden receiver the
endpoint admitted: the busy reply's holder cancelled
(`cancelRecvBusyReply_preserves_projection`), then the resolved receive on the
cancelled state (`receiveResolvedArm_preserves_projection`), its equal binding
labels carried across the cancel (`LendersStep.cancelReplyHolder`).  The leg's
writes beyond the receiver and the endpoint (`receiveLegHidden`) and the object
index are read at the states the steps run from. -/
theorem receiveResolvedArm_afterBusyReplyCancel_preserves_projection {decoded : SyscallDecodeResult}
    {gate : SyscallGate} {tid : SeLe4n.ThreadId} {epId : SeLe4n.ObjId} {ec : CoreId}
    {st st' : SystemState} (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hG : ctx.threadLabelOf tid = ctx.endpointLabelOf epId)
    (hRh : ∀ k tcb, recvBusyReplyHolderCode ctx tid gate decoded st = k → k ≠ 0 →
      st.getTcb? ⟨k⟩ = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hRings : waitRingsConsistent st) (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st)
    (hLend : lendingLabelsEqual ctx st)
    (hIdxC : objectIndexSetComplete (cancelRecvBusyReply ctx tid gate decoded st))
    (hLeg : receiveLegHidden ctx observer
      (receiveReturnSchedContext
        (Syscall.wordReceiveBlocks
          (callerSyscallWord (cancelRecvBusyReply ctx tid gate decoded st) tid))
        (cancelRecvBusyReply ctx tid gate decoded st) tid)
      epId tid)
    (h : receiveResolvedArm ctx decoded gate tid epId ec
      (cancelRecvBusyReply ctx tid gate decoded st) = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hLendC : lendingLabelsEqual ctx (cancelRecvBusyReply ctx tid gate decoded st) := by
    rcases cancelRecvBusyReply_cases ctx tid gate decoded st with e | ⟨hd, -, e⟩ <;> rw [e]
    · exact hLend
    · exact (LendersStep.cancelReplyHolder (ctx := ctx) st hd hObjInv).stage hLend
  exact (receiveResolvedArm_preserves_projection hValid hReceiverHigh hG hLeg
    (cancelRecvBusyReply_objects_invExt ctx tid gate decoded st hObjInv)
    (cancelRecvBusyReply_preserves_waitRingsConsistent ctx tid gate decoded st hObjInv hRings)
    hIdxC hLendC
    h).trans
    (cancelRecvBusyReply_preserves_projection hValid hReceiverHigh hRh hQ hN
      hRings hIdx hObjInv)

/-- A signal completion that succeeded ran at a notification carrying the
receiver's label: the checked wait admitted it. -/
theorem completeSignalArm_label_of_ok {tid : SeLe4n.ThreadId} {n : SeLe4n.ObjId} {c : CoreId}
    {st st' : SystemState} (h : completeSignalArm ctx tid n c st = .ok ((), st')) :
    ctx.threadLabelOf tid = ctx.objectLabelOf n := by
  unfold completeSignalArm at h
  split at h
  · rename_i hW
    exact notificationWaitCrossCoreDispatchChecked_label_of_ok hW
  · rename_i hW
    exact notificationWaitCrossCoreDispatchChecked_label_of_ok hW
  · cases h

/-- **The `.notificationWait` arm's operation is invisible** at a hidden
waiter: a non-blocking wait that finds nothing writes only the waiter's return
frame; otherwise the signal completion
(`completeSignalArm_preserves_projection`), whose notification carries the
waiter's label (the checked wait admitted it), so under the notifications'
labels (`notificationLabelsAgree`) the thread at its wait queue's tail carries
it too and is hidden. -/
theorem completeSignalArm_unlessWaitFindsNothing_preserves_projection {tid : SeLe4n.ThreadId}
    {n : SeLe4n.ObjId} {c : CoreId} {blocks : Bool} {st st' : SystemState}
    (hValid : LabelingContextValid ctx)
    (hWaiterHigh : threadObservable ctx observer tid = false)
    (hN : notificationLabelsAgree ctx st) (hRings : waitRingsConsistent st)
    (hObjInv : st.objects.invExt) (hBind : bindingLabelsEqual ctx st)
    (h : (if waitFindsNothing ctx blocks st tid n then
        Except.ok ((), Architecture.nbRecvFailedTransfer st tid)
      else completeSignalArm ctx tid n c st) = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    unfold Architecture.nbRecvFailedTransfer
    exact writeReturnFrameToTcb_preserves_projection ctx observer st tid _
      (hValid.coherenceImpliesObjectHigh observer tid hWaiterHigh) hObjInv
  · have hL := completeSignalArm_label_of_ok h
    refine completeSignalArm_preserves_projection hValid hWaiterHigh ?_ hObjInv hBind h
    intro t ht
    have hE := notificationWaitRing_label hN (hRings.ntfnJoinHeld n tid.word) ht
    refine hValid.coherenceImpliesObjectHigh observer t ?_
    unfold threadObservable at hWaiterHigh ⊢
    rw [hE, ← hL]
    exact hWaiterHigh

end ReceiveProjection

end SeLe4n.Kernel
