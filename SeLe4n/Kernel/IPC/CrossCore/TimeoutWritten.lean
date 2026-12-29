/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.FaultWritten
import SeLe4n.Kernel.IPC.CrossCore.TimeoutFault

/-!
# WS-SX SX69.1 — the timeout delivery, written in place

The compiled form of `timeoutFaultDeliverOnCore`: the fault delivery's in-place
shapes (`FaultWritten`, `FaultInPlace`) for the Call that lends nothing.  The
handler is found in continuation form (`resolveTimeoutHandlerK`), whether the
Call refuses is read off the state before any write (`timeoutCallRefused`), and
an admitted Call is written by `timeoutDeliverHandledWords`: the rendezvous
that links no reply, the linking rendezvous **without** its donation
(`performFaultCallDelivered`, never `performFaultCallDonatingDelivered`), or
the blocking Call.
-/

namespace SeLe4n.Kernel

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

section
attribute [local irreducible] LookupFault.ofStored

set_option compiler.extract_closed false in
/-- **`resolveTimeoutHandler` in continuation form**, as `resolveFaultHandlerK`
over the timeout-handler slot. -/
@[inline] def resolveTimeoutHandlerK {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (onErr : Unit → α) (onOk : SeLe4n.ObjId → Capability → α) : α :=
  match st.getTcb? tid with
  | none => onErr ()
  | some tcb =>
    match tcb.timeoutHandlerCap with
    | none => onErr ()
    | some cap =>
      if faultHandlerCapAuthorized cap then
        match cap.target with
        | .object epId =>
          match st.getEndpoint? epId with
          | some _ => onOk epId cap
          | none => onErr ()
        | _ => onErr ()
      else onErr ()

theorem resolveTimeoutHandlerK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (onErr : Unit → α) (onOk : SeLe4n.ObjId → Capability → α) :
    resolveTimeoutHandlerK st tid onErr onOk =
      (match resolveTimeoutHandler st tid with
       | .error _ => onErr ()
       | .ok tgt => onOk tgt.endpoint tgt.cap) := by
  unfold resolveTimeoutHandlerK resolveTimeoutHandler
  cases st.getTcb? tid with
  | none => rfl
  | some tcb =>
    simp only
    cases tcb.timeoutHandlerCap with
    | none => rfl
    | some cap =>
      simp only
      cases faultHandlerCapAuthorized cap
      · rfl
      · simp only [↓reduceIte]
        cases cap.target with
        | object epId =>
          rcases hE : st.getEndpoint? epId with _ | _ <;> simp only [hE]
        | _ => rfl

/-- **Whether the timeout Call refuses**, read before any write: no endpoint, a
waiting handler the store does not hold, the no-reply rendezvous's refusal
(the faulting thread no thread, a reserved handler), the linking rendezvous's
(`callLinkRefusal?`), or a block that cannot be written (`sendBlockWritable`). -/
@[inline] def timeoutCallRefused (st : SystemState) (tid : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (link : Bool) : Bool :=
  match st.getEndpoint? epId with
  | some ep =>
    match ep.recvHead with
    | some r =>
      match st.getTcb? r with
      | some rt =>
        if callLinksNoReply link rt then !((lookupTcb st tid).isSome && !r.isReserved)
        else (callLinkRefusal? st tid r ⟨rt.pendingReceiveReplyCode⟩).isSome
      | none => true
    | none => !sendBlockWritable st tid
  | none => true

/-- **The admitted timeout Call, handed words**: every shape the fault delivery
writes in place, with the linking rendezvous's donation left out.  The arms a
refusal reaches (`timeoutCallRefused`) leave the state as it is: the caller
reads the refusal first. -/
@[noinline] def timeoutDeliverHandledWords (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (epId : SeLe4n.ObjId)
    (badgeWord : SeLe4n.Badge) (badged link : Bool) (k : Nat) (flag : Bool)
    (w0 w1 : UInt64) (lk : UInt64) (ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) :
    SystemState :=
  let w := faultWordsOf k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7
  match st.getEndpoint? epId with
  | some ep =>
    match ep.recvHead with
    | some r =>
      match st.getTcb? r with
      | some rt =>
        if callLinksNoReply link rt then
          recordFaultWords
            (performFaultCallNoReplyDelivered st epId tid r badgeWord badged k flag w0 w1
              lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 c) tid w
        else
          recordFaultWords
            (performFaultCallDelivered st epId tid r ⟨rt.pendingReceiveReplyCode⟩ badgeWord badged
              k flag w0 w1 lk ip sp lr spsr x0 x1 x2 x3 x4 x5 x6 x7 c) tid w
      | none => st
    | none =>
      if sendBlockWritable st tid then
        recordFaultWords (performFaultCallBlock st epId tid ep.waitHeadCode badgeWord badged link
          c) tid w
      else st
  | none => st

/-- **A refused timeout Call is not delivered.** -/
theorem timeoutFaultDeliverOnCore_refused (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (f : Fault) (ctx : FaultContext) (tgt : FaultHandlerTarget)
    (hRes : resolveTimeoutHandler st tid = .ok tgt)
    (hRef : timeoutCallRefused st tid tgt.endpoint tgt.cap.canLinkReply = true) :
    (timeoutFaultDeliverOnCore st tid f ctx c).2.disposition = .suspended := by
  have hReq : sendCapRequest st tgt.endpoint tid
      (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) = none := by
    unfold sendCapRequest; split <;> (try rfl); split <;> rfl
  unfold timeoutFaultDeliverOnCore
  rw [hRes]
  simp only
  rw [endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq]
  unfold timeoutCallRefused at hRef
  cases hE : st.getEndpoint? tgt.endpoint with
  | none =>
    rw [endpointCallOnCore_noEndpoint st _ tid _ c hE]
    rfl
  | some ep =>
    simp only [hE] at hRef
    cases hH : ep.recvHead with
    | some r =>
      simp only [hH] at hRef
      cases hT : st.getTcb? r with
      | none =>
        rw [endpointCallOnCore_noLink_refused st _ ep tid r _ c hE hH
          (by simp [callRendezvousLinks, hT]) (by simp [hT])]
        rfl
      | some rt =>
        simp only [hT] at hRef
        skip
        by_cases hNL : callLinksNoReply tgt.cap.canLinkReply rt = true
        · rw [ite_eq_left hNL] at hRef
          have hLinks := callRendezvousLinks_false_of
            (payload := .fault f ctx tgt.cap.badge tgt.cap.canLinkReply) hT hNL
          rw [endpointCallOnCore_noLink_refused st _ ep tid r _ c hE hH hLinks
            (by simp only [Bool.not_eq_true'] at hRef; simp [hT, hRef])]
          rfl
        · rw [ite_eq_right hNL] at hRef
          have hLR : tgt.cap.canLinkReply = true ∧ rt.pendingReceiveReplyCode ≠ 0 := by
            unfold callLinksNoReply at hNL
            simp only [Bool.not_eq_true', ne_eq, Bool.and_eq_false_iff] at hNL ⊢
            revert hNL; cases tgt.cap.canLinkReply <;> simp
          obtain ⟨hGr, hNz⟩ := hLR
          have hRid : rt.pendingReceiveReply = some ⟨rt.pendingReceiveReplyCode⟩ :=
            (SeLe4n.ReplyId.ofLinkCode_eq_some_iff _ _).mpr ⟨hNz, rfl⟩
          have hLk : callRendezvousLinks st r
              (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) = true := by
            rw [callRendezvousLinks_of_stash _ hT hRid]; exact hGr
          have hR := endpointCallOnCore_link_refusal (core := c) (caller := tid) hE hH hT hRid hLk
          cases hC : endpointCallOnCore tgt.endpoint tid
              (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) c st with
          | mk S0 res0 =>
          rw [hC] at hR
          cases res0 with
          | error e => rfl
          | ok sgi =>
            simp only [refusalOf] at hR
            rw [← hR] at hRef; cases hRef
    | none =>
      simp only [hH] at hRef
      simp only [Bool.not_eq_true'] at hRef
      rw [endpointCallOnCore_block_refused st _ ep tid _ c hE hH hRef]
      rfl

/-- **An admitted timeout Call is delivered, written in place**: the state is
`timeoutDeliverHandledWords`'s for the fault's words. -/
theorem timeoutFaultDeliverOnCore_written (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (f : Fault) (ctx : FaultContext) (tgt : FaultHandlerTarget)
    (hRes : resolveTimeoutHandler st tid = .ok tgt)
    (hAdm : timeoutCallRefused st tid tgt.endpoint tgt.cap.canLinkReply = false) :
    (timeoutFaultDeliverOnCore st tid f ctx c).1 =
        timeoutDeliverHandledWords st tid c tgt.endpoint tgt.cap.badgeWord tgt.cap.badged
          tgt.cap.canLinkReply
          (ThreadFaultWords.ofFault f ctx).kind (ThreadFaultWords.ofFault f ctx).flag
          (ThreadFaultWords.ofFault f ctx).word0 (ThreadFaultWords.ofFault f ctx).word1
          (ThreadFaultWords.ofFault f ctx).lookup (ThreadFaultWords.ofFault f ctx).ip
          (ThreadFaultWords.ofFault f ctx).sp (ThreadFaultWords.ofFault f ctx).lr
          (ThreadFaultWords.ofFault f ctx).spsr (ThreadFaultWords.ofFault f ctx).x0
          (ThreadFaultWords.ofFault f ctx).x1 (ThreadFaultWords.ofFault f ctx).x2
          (ThreadFaultWords.ofFault f ctx).x3 (ThreadFaultWords.ofFault f ctx).x4
          (ThreadFaultWords.ofFault f ctx).x5 (ThreadFaultWords.ofFault f ctx).x6
          (ThreadFaultWords.ofFault f ctx).x7 ∧
      (timeoutFaultDeliverOnCore st tid f ctx c).2.disposition = .delivered tgt.endpoint := by
  have hReq : sendCapRequest st tgt.endpoint tid
      (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) = none := by
    unfold sendCapRequest; split <;> (try rfl); split <;> rfl
  have hMsg : sendPayloadMessage st tid (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) =
      faultMessage f ctx tgt.cap.badge := rfl
  unfold timeoutFaultDeliverOnCore timeoutDeliverHandledWords
  rw [hRes]
  simp only [faultWordsOf_fields]
  rw [endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq]
  unfold timeoutCallRefused at hAdm
  cases hE : st.getEndpoint? tgt.endpoint with
  | none => simp only [hE] at hAdm; cases hAdm
  | some ep =>
    simp only [hE] at hAdm
    simp only [Option.bind_some]
    cases hH : ep.recvHead with
    | some r =>
      simp only [hH] at hAdm
      simp only
      cases hT : st.getTcb? r with
      | none => simp only [hT] at hAdm; cases hAdm
      | some rt =>
        simp only [hT] at hAdm
        simp only at hAdm ⊢
        by_cases hNL : callLinksNoReply tgt.cap.canLinkReply rt = true
        · rw [ite_eq_left hNL] at hAdm ⊢
          have hLinks := callRendezvousLinks_false_of
            (payload := .fault f ctx tgt.cap.badge tgt.cap.canLinkReply) hT hNL
          simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true'] at hAdm
          obtain ⟨hS, hRsv⟩ := hAdm
          rw [endpointCallOnCore_noLink_writable st _ ep tid r rt _ c hE hH hT hLinks hRsv hS]
          simp only [Except.map, SendPayload.rewindsCaller]
          refine ⟨?_, trivial⟩
          rw [recordPendingFault_eq_words, hMsg]
          have hIC : CapTransferSummary.capInfo { results := #[] } = 0 := rfl
          have hRdy := storeCallNoReplyReady_ready_of_tcb st tgt.endpoint tid r rt false c hT
          rw [hIC, ← performFaultCallNoReplyDelivered_eq st tgt.endpoint tid r
            tgt.cap f ctx c hRdy]
        · rw [ite_eq_right hNL] at hAdm ⊢
          have hLR : tgt.cap.canLinkReply = true ∧ rt.pendingReceiveReplyCode ≠ 0 := by
            unfold callLinksNoReply at hNL
            simp only [Bool.not_eq_true', ne_eq, Bool.and_eq_false_iff] at hNL ⊢
            revert hNL; cases tgt.cap.canLinkReply <;> simp
          obtain ⟨hGr, hNz⟩ := hLR
          have hRid : rt.pendingReceiveReply = some ⟨rt.pendingReceiveReplyCode⟩ :=
            (SeLe4n.ReplyId.ofLinkCode_eq_some_iff _ _).mpr ⟨hNz, rfl⟩
          have hLk : callRendezvousLinks st r
              (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) = true := by
            rw [callRendezvousLinks_of_stash _ hT hRid]; exact hGr
          have hR := endpointCallOnCore_link_refusal (core := c) (caller := tid) hE hH hT hRid hLk
          cases hC : endpointCallOnCore tgt.endpoint tid
              (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) c st with
          | mk S0 res0 =>
          rw [hC] at hR
          cases res0 with
          | error e =>
            simp only [refusalOf] at hR
            rw [← hR] at hAdm; cases hAdm
          | ok sgi =>
            obtain ⟨rfl, -, hNe, -, -⟩ := endpointCallOnCore_link_ok_eq hE hH hT hRid hLk hC
            simp only [Except.map]
            refine ⟨?_, trivial⟩
            rw [recordPendingFault_eq_words, hMsg]
            have hIC : CapTransferSummary.capInfo { results := #[] } = 0 := rfl
            have hRdy := storeCallRendezvousReady_ready_of_tcb st tgt.endpoint tid r rt
              ⟨rt.pendingReceiveReplyCode⟩ c hT hNe
            rw [hIC, performFaultCallDelivered_eq _ _ _ _ _ _ _ _ _ hNe hRdy]
            rfl
    | none =>
      simp only [hH] at hAdm
      simp only [Bool.not_eq_false'] at hAdm
      simp only
      have hW := hAdm
      unfold sendBlockWritable at hW
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
      obtain ⟨hRsv, hW⟩ := hW
      cases hT : st.getTcb? tid with
      | none => rw [hT] at hW; cases hW
      | some t =>
        rw [hT] at hW
        rw [callBlock_writable_eq _ _ _ _ _ ep t
            ((SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE) hH
            ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hW hRsv]
        simp only [Except.map, Architecture.stageWokenDelivery_none, hAdm, ↓reduceIte]
        refine ⟨?_, trivial⟩
        rw [recordPendingFault_eq_words]
        unfold performFaultCallBlock
        rw [recordSendCapWords_eq]
        rfl


-- ============================================================================
-- A scheduling-context write reads alike for the Call
-- ============================================================================

/-- An object rewrite that every projection `p` reads alike leaves `p`'s reading
of every key, with no invariant on the store. -/
theorem objects_bind_modifyObject_keep {α : Type} (X : SystemState) (k : SeLe4n.ObjId)
    (g : KernelObject → KernelObject) (p : KernelObject → Option α)
    (hp : ∀ o, p (g o) = p o) (x : SeLe4n.ObjId) :
    ((X.modifyObject k g).objects[x]?).bind p = (X.objects[x]?).bind p := by
  unfold SystemState.modifyObject
  cases h : X.objects[k]? with
  | none => simp only [ObjectStore.modify_of_getElem?_none h]
  | some o =>
    simp only [ObjectStore.modify_of_getElem? h]
    have hF := ObjectStore.findsKey_of_getElem? h
    by_cases e : k = x
    · subst e
      simp only [ObjectStore.getElem?_insert_self_of_findsKey _ hF, h, Option.bind_some, hp]
    · simp only [ObjectStore.getElem?_insert_ne_of_findsKey _ _ hF e]

/-- The thread reader keeps across a scheduling-context write. -/
theorem getTcb?_modifyObject_mapSc (X : SystemState) (k : SeLe4n.ObjId)
    (g : SchedContext → SchedContext) (t : SeLe4n.ThreadId) :
    (X.modifyObject k (SystemState.mapSchedContextObject g)).getTcb? t = X.getTcb? t := by
  have h := objects_bind_modifyObject_keep X k (SystemState.mapSchedContextObject g)
    (fun o => match o with | .tcb t => some t | _ => none)
    (fun o => by cases o <;> rfl) t.toObjId
  unfold SystemState.getTcb?
  revert h
  cases (X.modifyObject k (SystemState.mapSchedContextObject g)).objects[t.toObjId]? <;>
    cases X.objects[t.toObjId]? <;> simp only [Option.bind_none, Option.bind_some] <;>
    intro h <;> (try split) <;> (try split) <;> simp_all

/-- The endpoint reader keeps across a scheduling-context write. -/
theorem getEndpoint?_modifyObject_mapSc (X : SystemState) (k : SeLe4n.ObjId)
    (g : SchedContext → SchedContext) (e : SeLe4n.ObjId) :
    (X.modifyObject k (SystemState.mapSchedContextObject g)).getEndpoint? e = X.getEndpoint? e := by
  have h := objects_bind_modifyObject_keep X k (SystemState.mapSchedContextObject g)
    (fun o => match o with | .endpoint ep => some ep | _ => none)
    (fun o => by cases o <;> rfl) e
  unfold SystemState.getEndpoint?
  revert h
  cases (X.modifyObject k (SystemState.mapSchedContextObject g)).objects[e]? <;>
    cases X.objects[e]? <;> simp only [Option.bind_none, Option.bind_some] <;>
    intro h <;> (try split) <;> (try split) <;> simp_all

/-- The reply reader keeps across a scheduling-context write. -/
theorem getReply?_modifyObject_mapSc (X : SystemState) (k : SeLe4n.ObjId)
    (g : SchedContext → SchedContext) (r : SeLe4n.ReplyId) :
    (X.modifyObject k (SystemState.mapSchedContextObject g)).getReply? r = X.getReply? r := by
  have h := objects_bind_modifyObject_keep X k (SystemState.mapSchedContextObject g)
    (fun o => match o with | .reply rp => some rp | _ => none)
    (fun o => by cases o <;> rfl) r.toObjId
  unfold SystemState.getReply?
  revert h
  cases (X.modifyObject k (SystemState.mapSchedContextObject g)).objects[r.toObjId]? <;>
    cases X.objects[r.toObjId]? <;> simp only [Option.bind_none, Option.bind_some] <;>
    intro h <;> (try split) <;> (try split) <;> simp_all

/-- **Whether the timeout Call refuses does not move with a scheduling-context
write**: it reads endpoints, threads and reply objects alone. -/
theorem timeoutCallRefused_modifyObject_mapSc (X : SystemState) (k : SeLe4n.ObjId)
    (g : SchedContext → SchedContext) (tid : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (link : Bool) :
    timeoutCallRefused (X.modifyObject k (SystemState.mapSchedContextObject g)) tid epId link =
      timeoutCallRefused X tid epId link := by
  unfold timeoutCallRefused callLinkRefusal? sendBlockWritable lookupTcb SystemState.replyLinkable
  simp only [getEndpoint?_modifyObject_mapSc, getTcb?_modifyObject_mapSc,
    getReply?_modifyObject_mapSc]

/-- **The timeout handler resolves alike across a scheduling-context write.** -/
theorem resolveTimeoutHandler_modifyObject_mapSc (X : SystemState) (k : SeLe4n.ObjId)
    (g : SchedContext → SchedContext) (tid : SeLe4n.ThreadId) :
    resolveTimeoutHandler (X.modifyObject k (SystemState.mapSchedContextObject g)) tid =
      resolveTimeoutHandler X tid := by
  unfold resolveTimeoutHandler
  simp only [getEndpoint?_modifyObject_mapSc, getTcb?_modifyObject_mapSc]

end

end SeLe4n.Kernel
