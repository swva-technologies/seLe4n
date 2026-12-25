/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveLegRefusal

/-!
# The receive leg's refusal across seL4's context return

WS-SX SX53.3 (checks-first): seL4-MCS `receiveIPC` returns a bound
notification's context (`maybeReturnSchedContext`) before it receives.  The
return writes the receiver's binding (cleared), the context's thread link
(cleared) and the context's release-queue links, and nothing the leg reads
otherwise.  So the leg's refusal on the returned state is read off the state
the receive is handed, the receiver read as holding no context
(`receiveLegRefusal? … true`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The pop's refusal is read alike on two states agreeing on what the
receive reads. -/
theorem popHeadRefusal?_of_receiveReadsKept {s' s : SystemState} (h : receiveReadsKept s' s)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) :
    popHeadRefusal? endpointId isReceiveQ s' = popHeadRefusal? endpointId isReceiveQ s := by
  have hE := h.getEndpoint? endpointId
  have hK := h.kinds endpointId
  unfold popHeadRefusal?
  have hO : ∀ st : SystemState, st.getObject? endpointId = st.objects[endpointId]? := fun _ => rfl
  rw [hO, hO]
  unfold SystemState.getEndpoint? at hE
  cases h1 : s'.objects[endpointId]? with
  | none => rw [h1] at hK; cases h2 : s.objects[endpointId]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[endpointId]? with
    | none => rw [h1, h2] at hK; cases hK
    | some o =>
      rw [h1, h2] at hE hK
      cases o' <;> cases o <;> simp only [Option.map_some, Option.some.injEq,
        KernelObject.objectType, reduceCtorEq] at hK hE ⊢
      subst hE
      split
      · rfl
      · next tid _ =>
        have hT := h.lookupTcb_off tid
        cases hs' : lookupTcb s' tid <;> cases hs : lookupTcb s tid <;> rw [hs', hs] at hT <;>
          simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hT
        all_goals try rfl
        next t' t =>
          have e4 : t'.queueNext = t.queueNext :=
            (congrArg TCB.queueNext hT : (tcbOffBinding t').queueNext = (tcbOffBinding t).queueNext)
          simp only [e4, h.kinds.lookupTcb]

theorem replyReadsKept.getReply? {s' s : SystemState} (h : replyReadsKept s' s)
    (rid : SeLe4n.ReplyId) : s'.getReply? rid = s.getReply? rid := by
  have hx := h rid.toObjId
  unfold SystemState.getReply?
  cases h1 : s'.objects[rid.toObjId]? with
  | none => rw [h1] at hx; cases h2 : s.objects[rid.toObjId]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[rid.toObjId]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o' <;> cases o <;> first | rfl | (simp only [replyLinkView] at hx; cases hx; done) |
        (simp only [replyLinkView, Sum.inl.injEq] at hx; cases hx; rfl) |
        (simp only [replyLinkView] at hx; cases hx; rfl)

theorem receiveReadsKept.getTcb?_off {s' s : SystemState} (h : receiveReadsKept s' s)
    (tid : SeLe4n.ThreadId) :
    (s'.getTcb? tid).map tcbOffBinding = (s.getTcb? tid).map tcbOffBinding := by
  have hx := h tid.toObjId
  unfold SystemState.getTcb?
  cases h1 : s'.objects[tid.toObjId]? with
  | none => rw [h1] at hx; cases h2 : s.objects[tid.toObjId]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[tid.toObjId]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o' <;> cases o <;> first | rfl | (simp only [receiveView] at hx; cases hx; done) |
        (simp only [receiveView, Sum.inl.injEq, KernelObject.tcb.injEq] at hx
         simp only [Option.map_some, tcbOffBinding]; rw [hx]) |
        (simp only [receiveView] at hx; cases hx; rfl)

/-- The reply stash's check is read alike on two states agreeing on what the
receive and the reply link read. -/
theorem replyStashValid_of_kept {s' s : SystemState} (hR : receiveReadsKept s' s)
    (hP : replyReadsKept s' s) (replyId : Option SeLe4n.ReplyId) :
    s'.replyStashValid replyId = s.replyStashValid replyId := by
  unfold SystemState.replyStashValid
  cases replyId with
  | none => rfl
  | some rid =>
    dsimp only
    rw [hP.getReply? rid]
    cases s.getReply? rid with
    | none => rfl
    | some r =>
      dsimp only
      unfold SystemState.replyStashedAt
      by_cases h0 : r.stasherCode = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        have hT := hR.getTcb?_off ⟨r.stasherCode⟩
        cases hs' : s'.getTcb? ⟨r.stasherCode⟩ <;> cases hs : s.getTcb? ⟨r.stasherCode⟩ <;> rw [hs', hs] at hT <;>
          simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hT
        all_goals try rfl
        next t' t =>
          have e1 : t'.ipcStateCode = t.ipcStateCode :=
            (congrArg TCB.ipcStateCode hT : (tcbOffBinding t').ipcStateCode = (tcbOffBinding t).ipcStateCode)
          have e2 : t'.pendingReceiveReplyCode = t.pendingReceiveReplyCode :=
            (congrArg TCB.pendingReceiveReplyCode hT :
              (tcbOffBinding t').pendingReceiveReplyCode = (tcbOffBinding t).pendingReceiveReplyCode)
          simp only [e1, e2]

/-- **The receive refuses on the returned state as on the state it is handed,
the receiver read as holding no context**: the two states agree on what the
receive reads, and the returned receiver holds none. -/
theorem dualReceiveRefusal?_returned {R S : SystemState} (hR : receiveReadsKept R S)
    (hP : replyReadsKept R S) (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hU : ∀ u, lookupTcb R receiver = some u → u.schedContextBinding = .unbound) :
    dualReceiveRefusal? endpointId receiver replyId R =
      dualReceiveRefusal? endpointId receiver replyId S true := by
  unfold dualReceiveRefusal?
  rw [hR.getEndpoint? endpointId]
  cases S.getEndpoint? endpointId with
  | none =>
    dsimp only
    have : (R.getObject? endpointId).isSome = (S.getObject? endpointId).isSome := by
      have hk := hR.kinds endpointId
      show (R.objects[endpointId]?).isSome = (S.objects[endpointId]?).isSome
      cases h1 : R.objects[endpointId]? <;> cases h2 : S.objects[endpointId]? <;> simp_all
    rw [this]
  | some ep =>
    dsimp only
    cases ep.sendQ.head with
    | some sender =>
      dsimp only
      rw [popHeadRefusal?_of_receiveReadsKept hR]
      cases popHeadRefusal? endpointId false S with
      | some e => rfl
      | none =>
        dsimp only
        have hT := hR.lookupTcb_off sender
        cases hs' : lookupTcb R sender <;> cases hs : lookupTcb S sender <;> rw [hs', hs] at hT <;>
          simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hT
        all_goals try rfl
        next t' t =>
          dsimp only
          have e1 : t'.ipcState = t.ipcState :=
            (congrArg TCB.ipcState hT : (tcbOffBinding t').ipcState = (tcbOffBinding t).ipcState)
          have e2 : t'.ipcCanGrant = t.ipcCanGrant :=
            (congrArg TCB.ipcCanGrant hT : (tcbOffBinding t').ipcCanGrant = (tcbOffBinding t).ipcCanGrant)
          have e3 : t'.ipcCanGrantReply = t.ipcCanGrantReply :=
            (congrArg TCB.ipcCanGrantReply hT :
              (tcbOffBinding t').ipcCanGrantReply = (tcbOffBinding t).ipcCanGrantReply)
          simp only [e1, e2, e3, hR.kinds.lookupTcb, linkCallerReplyRefusal?_of_replyReadsKept hP]
    | none =>
      dsimp only [cond]
      have hC : cleanupPreReceiveRefusal? R receiver = none := by
        unfold cleanupPreReceiveRefusal?
        cases h : lookupTcb R receiver with
        | none => rfl
        | some u => dsimp only; rw [hU u h]
      rw [hC]
      dsimp only
      rw [enqueueRefusal?_of_receiveReadsKept hR, replyStashValid_of_kept hR hP]

/-- What the donation reads of a scheduling context: its thread and its reply. -/
@[inline] def scDonationReads (sc : SchedContext) : Option SeLe4n.ThreadId × Option SeLe4n.ReplyId :=
  (sc.boundThread, sc.scReply)

/-- **The linked caller's donation refuses on the returned state as on the
entry state read unbound**: the returned receiver holds no context, every
other thread keeps its binding, every context but the returned one keeps its
thread and reply, and the returned one names the receiver before and nothing
after. -/
theorem linkedDonationRefusal?_returned {R S : SystemState} (hR : receiveReadsKept R S)
    (hP : replyReadsKept R S) {sender receiver : SeLe4n.ThreadId} (rid : SeLe4n.ReplyId)
    {s : SeLe4n.SchedContextId} (hNe : sender ≠ receiver)
    (hU : ∀ u, lookupTcb R receiver = some u → u.schedContextBinding = .unbound)
    (hB : (lookupTcb R sender).map (·.schedContextBinding) =
      (lookupTcb S sender).map (·.schedContextBinding))
    (hSC : ∀ id, id ≠ s → (R.getSchedContext? id).map scDonationReads =
      (S.getSchedContext? id).map scDonationReads)
    (hSR : (R.getSchedContext? s).map (·.boundThread) = some none)
    (hSS : (S.getSchedContext? s).map (·.boundThread) = some (some receiver)) :
    linkedDonationRefusal? R sender receiver rid = linkedDonationRefusal? S sender receiver rid true := by
  unfold linkedDonationRefusal?
  simp only [not_isEqSome_eq_bne]
  cases sender.toValid? with
  | none => cases receiver.toValid? <;> rfl
  | some _ =>
  cases receiver.toValid? with
  | none => rfl
  | some _ =>
  dsimp only [cond]
  have hK := hR.kinds.lookupTcb receiver
  cases hr' : lookupTcb R receiver with
  | none =>
    rw [hr'] at hK
    cases hr : lookupTcb S receiver with
    | none => rfl
    | some _ => rw [hr] at hK; cases hK
  | some rT' =>
  rw [hr'] at hK
  cases hr : lookupTcb S receiver with
  | none => rw [hr] at hK; cases hK
  | some rT =>
  dsimp only
  rw [hU rT' hr']
  dsimp only
  have hKs := hR.kinds.lookupTcb sender
  cases hc' : lookupTcb R sender with
  | none =>
    rw [hc'] at hKs
    cases hc : lookupTcb S sender with
    | none => rfl
    | some _ => rw [hc] at hKs; cases hKs
  | some cT' =>
  cases hc : lookupTcb S sender with
  | none => rw [hc', hc] at hKs; cases hKs
  | some cT =>
  rw [hc', hc] at hB
  simp only [Option.map_some, Option.some.injEq] at hB
  dsimp only
  rw [hB]
  cases cT.schedContextBinding.scId? with
  | none => rfl
  | some scId =>
  dsimp only
  by_cases hE : scId = s
  · subst hE
    cases h1 : R.getSchedContext? scId with
    | none => rw [h1] at hSR; cases hSR
    | some sc' =>
    cases h2 : S.getSchedContext? scId with
    | none => rw [h2] at hSS; cases hSS
    | some sc =>
    rw [h1] at hSR; rw [h2] at hSS
    simp only [Option.map_some, Option.some.injEq] at hSR hSS
    dsimp only
    have a1 : (sc'.boundThread != some sender) = true := by rw [hSR]; rfl
    have a2 : (sc.boundThread != some sender) = true := by
      rw [hSS]; simpa using fun h => hNe h.symm
    rw [ite_eq_left a1, ite_eq_left a2]
  · have hx := hSC scId hE
    cases h1 : R.getSchedContext? scId with
    | none =>
      rw [h1] at hx
      cases h2 : S.getSchedContext? scId with
      | none => rfl
      | some _ => rw [h2] at hx; cases hx
    | some sc' =>
    cases h2 : S.getSchedContext? scId with
    | none => rw [h1, h2] at hx; cases hx
    | some sc =>
    rw [h1, h2] at hx
    simp only [Option.map_some, Option.some.injEq, scDonationReads, Prod.mk.injEq] at hx
    dsimp only
    rw [hx.1, hx.2]; simp only [hP.getReply?]

/-- **The hand-off refuses on the returned state as on the entry state read
unbound.** -/
theorem handoffRefusal?_returned {R S : SystemState} (hR : receiveReadsKept R S)
    (hP : replyReadsKept R S) (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) {s : SeLe4n.SchedContextId}
    (hU : ∀ u, lookupTcb R receiver = some u → u.schedContextBinding = .unbound)
    (hB : ∀ t, t ≠ receiver → (lookupTcb R t).map (·.schedContextBinding) =
      (lookupTcb S t).map (·.schedContextBinding))
    (hSC : ∀ id, id ≠ s → (R.getSchedContext? id).map scDonationReads =
      (S.getSchedContext? id).map scDonationReads)
    (hSR : (R.getSchedContext? s).map (·.boundThread) = some none)
    (hSS : (S.getSchedContext? s).map (·.boundThread) = some (some receiver)) :
    handoffRefusal? endpointId receiver replyId R = handoffRefusal? endpointId receiver replyId S true := by
  unfold handoffRefusal?
  rw [hR.getEndpoint? endpointId]
  cases S.getEndpoint? endpointId with
  | none => rfl
  | some ep =>
  dsimp only
  cases ep.sendQ.head with
  | none => rfl
  | some sender =>
  dsimp only
  have hT := hR.lookupTcb_off sender
  cases hs' : lookupTcb R sender <;> cases hs : lookupTcb S sender <;> rw [hs', hs] at hT <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hT
  all_goals try rfl
  next t' t =>
  dsimp only
  have e1 : t'.ipcState = t.ipcState :=
    (congrArg TCB.ipcState hT : (tcbOffBinding t').ipcState = (tcbOffBinding t).ipcState)
  have e2 : t'.ipcCanGrant = t.ipcCanGrant :=
    (congrArg TCB.ipcCanGrant hT : (tcbOffBinding t').ipcCanGrant = (tcbOffBinding t).ipcCanGrant)
  have e3 : t'.ipcCanGrantReply = t.ipcCanGrantReply :=
    (congrArg TCB.ipcCanGrantReply hT :
      (tcbOffBinding t').ipcCanGrantReply = (tcbOffBinding t).ipcCanGrantReply)
  rw [e1, e2, e3]
  by_cases hG : (ipcStateIsCall t.ipcState && (t.ipcCanGrant || t.ipcCanGrantReply) &&
      replyId.isSome && sender != receiver) = true
  · rw [ite_eq_left hG, ite_eq_left hG]
    have hNe : sender ≠ receiver := by
      intro h; subst h; simp at hG
    cases replyId with
    | none => rfl
    | some rid =>
      exact linkedDonationRefusal?_returned hR hP rid hNe hU (hB sender hNe) hSC hSR hSS
  · rw [ite_eq_right hG, ite_eq_right hG]

/-- **seL4's three writes, object by object**, on any state: the context with
its thread link cleared, then the thread with its binding cleared. -/
theorem schedContextReturnLinks_objects_eq {st : SystemState} {vS : SeLe4n.ValidObjId}
    {tid : SeLe4n.ThreadId} {sc : SchedContext} {t : TCB}
    (hS : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vS.val) = some sc)
    (hT : st.getTcb? tid = some t) :
    (schedContextReturnLinks st vS tid).objects =
      (st.objects.insert vS.val (.schedContext { sc with boundThreadCode := 0 })).insert tid.toObjId
        (.tcb { t with scBindingScCode := 0, scBindingOwnerCode := 0 }) := by
  have hSo := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hS
  have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have hNe : vS.val ≠ tid.toObjId := by
    intro e; rw [SeLe4n.SchedContextId.toObjId_ofObjId, e, hTo] at hSo; cases hSo
  have hT1 : ∀ h, (st.rewriteObject vS.val (.schedContext { sc with boundThreadCode := 0 }) h).getTcb? tid =
      some t := by
    intro h
    unfold SystemState.getTcb? SystemState.rewriteObject
    rw [ObjectStore.getElem?_insert']
    simp only [beq_iff_eq, hNe, ↓reduceIte, hTo]
  unfold schedContextReturnLinks
  rw [SystemState.getSchedContextWitnessed?_eq_some hS, hT]
  simp only [markKeyChangeFor_objects, markCandidacyGainFor_objects]
  split <;> (erw [SystemState.updateTcb_eq_of_some (hT1 _)]; rfl)

/-- **Where it fires the receive's return is seL4's writes**, the context
naming the receiver and the receiver a thread. -/
theorem receiveReturnSchedContext_of_fires {blocks : Bool} {st : SystemState}
    {tid : SeLe4n.ThreadId} (h : receiveReturnFires blocks st tid = true) :
    ∃ (vS : SeLe4n.ValidObjId) (sc : SchedContext) (t : TCB),
      receiveReturnSchedContext blocks st tid = schedContextReturnPerform st vS tid ∧
      st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vS.val) = some sc ∧
      sc.boundThread = some tid ∧ st.getTcb? tid = some t := by
  unfold receiveReturnFires at h
  cases blocks with
  | false => cases h
  | true =>
  simp only [Bool.true_and] at h
  cases hT : st.getTcb? tid with
  | none => rw [hT] at h; cases h
  | some t =>
  rw [hT] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h0, hG⟩ := h
  unfold signalReturnGuard at hG
  cases hN : st.getNotification? ⟨t.boundNotificationCode⟩ with
  | none => rw [hN] at hG; cases hG
  | some ntfn =>
  rw [hN] at hG
  simp only at hG
  cases hS : ntfn.schedContext with
  | none => rw [hS] at hG; cases hG
  | some s =>
  rw [hS] at hG
  simp only at hG
  cases hV : s.toObjId.toValid? with
  | none => rw [hV] at hG; cases hG
  | some vS =>
  cases hW : tid.toValid? with
  | none => rw [hV, hW] at hG; cases hG
  | some vT =>
  rw [hV, hW] at hG
  simp only at hG
  have hA := hG
  unfold schedContextReturnAdmitted at hA
  cases hSc : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vS.val) with
  | none => rw [hSc] at hA; cases hA
  | some sc =>
  rw [hSc] at hA
  simp only at hA
  cases hT' : st.getTcb? vT.val with
  | none => rw [hT'] at hA; cases hA
  | some _ =>
  rw [hT'] at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
  have e2 := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hW
  refine ⟨vS, sc, t, ?_, hSc, by rw [hA.1, e2], rfl⟩
  unfold receiveReturnSchedContext maybeReturnSchedContext
  simp only [↓reduceIte, hT, h0, hN, hS, hV, hW, hG]

/-- Two states whose stores differ by one insert agree on any reading that
does not tell the inserted object from the one it replaced. -/
theorem agreeUnder_objects_insert {α : Type} {f : KernelObject → α} {a b : SystemState}
    {k : SeLe4n.ObjId} {o o0 : KernelObject} (hO : a.objects = b.objects.insert k o)
    (h0 : b.objects[k]? = some o0) (hV : f o = f o0) : agreeUnder f a b := by
  intro x
  rw [hO, ObjectStore.getElem?_insert']
  by_cases hE : k = x
  · subst hE; simp only [beq_self_eq_true, ↓reduceIte, h0, Option.map_some, hV]
  · simp only [beq_iff_eq, hE, ↓reduceIte]

/-- Agreement off the release-queue fields keeps every reading that ignores
them. -/
theorem agreeUnder_of_offReleaseLinks {α : Type} {f : KernelObject → α} {a b : SystemState}
    (hf : ∀ o, f o.withoutRelease = f o) (h : a.objectsAgreeOffReleaseLinks b) : agreeUnder f a b := by
  intro x
  have e := congrArg (Option.map f) (h x)
  simpa only [Option.map_map, Function.comp_def, hf] using e

/-- **The receive leg refuses on the state seL4's return leaves as on the
state the receive is handed, the receiver read as holding no context where the
return fires.** -/
theorem receiveLegRefusal?_returned (blocks : Bool) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId) (st : SystemState) :
    receiveLegRefusal? endpointId receiver replyId (receiveReturnSchedContext blocks st receiver) =
      receiveLegRefusal? endpointId receiver replyId st (receiveReturnFires blocks st receiver) := by
  cases hF : receiveReturnFires blocks st receiver with
  | false => rw [receiveReturnSchedContext_of_fires_false hF]
  | true =>
  obtain ⟨vS, sc, t, hRet, hS, hSB, hT⟩ := receiveReturnSchedContext_of_fires hF
  rw [hRet]
  have hSo := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hS
  have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  rw [SeLe4n.SchedContextId.toObjId_ofObjId] at hSo
  have hNe : vS.val ≠ receiver.toObjId := by intro e; rw [e, hTo] at hSo; cases hSo
  have hOff : (schedContextReturnPerform st vS receiver).objectsAgreeOffReleaseLinks
      (schedContextReturnLinks st vS receiver) :=
    SchedContextOps.purgeReplenishment_agree _ _
  have hL := schedContextReturnLinks_objects_eq hS hT
  let M : SystemState :=
    { st with objects := st.objects.insert vS.val (.schedContext { sc with boundThreadCode := 0 }) }
  have hM0 : M.objects[receiver.toObjId]? = some (.tcb t) := by
    show (st.objects.insert _ _)[_]? = _
    rw [ObjectStore.getElem?_insert']; simp [hNe, hTo]
  -- Readings the return keeps.
  have hR : receiveReadsKept (schedContextReturnPerform st vS receiver) st :=
    (agreeUnder_of_offReleaseLinks (f := receiveView) (fun o => by cases o <;> rfl) hOff).trans
      ((agreeUnder_objects_insert (b := M) hL hM0 rfl).trans
        (agreeUnder_objects_insert (a := M) (b := st) rfl hSo rfl))
  have hP : replyReadsKept (schedContextReturnPerform st vS receiver) st :=
    (agreeUnder_of_offReleaseLinks (f := replyLinkView) (fun o => by cases o <;> rfl) hOff).trans
      ((agreeUnder_objects_insert (b := M) hL hM0 rfl).trans
        (agreeUnder_objects_insert (a := M) (b := st) rfl hSo rfl))
  -- Thread lookups: the links' store.
  have hLk : ∀ x, lookupTcb (schedContextReturnPerform st vS receiver) x =
      lookupTcb (schedContextReturnLinks st vS receiver) x := by
    intro x; unfold lookupTcb; rw [hOff.getTcb? x]
  have hLx : ∀ x : SeLe4n.ThreadId, (schedContextReturnLinks st vS receiver).getTcb? x =
      if receiver = x then some { t with scBindingScCode := 0, scBindingOwnerCode := 0 }
      else st.getTcb? x := by
    intro x
    unfold SystemState.getTcb?
    rw [hL, ObjectStore.getElem?_insert', ObjectStore.getElem?_insert']
    by_cases h1 : receiver = x
    · subst h1; simp
    · have h1' : receiver.toObjId ≠ x.toObjId := fun e => h1 (SeLe4n.ThreadId.toObjId_injective _ _ e)
      simp only [beq_iff_eq, h1', ↓reduceIte, h1]
      by_cases h2 : vS.val = x.toObjId
      · rw [ite_eq_left h2, ← h2, hSo]
      · rw [ite_eq_right h2]
  have hU : ∀ u, lookupTcb (schedContextReturnPerform st vS receiver) receiver = some u →
      u.schedContextBinding = .unbound := by
    intro u hu
    rw [hLk] at hu
    unfold lookupTcb at hu
    rw [hLx] at hu
    split at hu
    · cases hu
    · simp only [↓reduceIte, Option.some.injEq] at hu; subst hu; rfl
  have hB : ∀ x, x ≠ receiver → (lookupTcb (schedContextReturnPerform st vS receiver) x).map
      (·.schedContextBinding) = (lookupTcb st x).map (·.schedContextBinding) := by
    intro x hx
    rw [hLk]
    unfold lookupTcb
    rw [hLx, ite_eq_right (Ne.symm hx)]
  -- Context lookups.
  have hSx : ∀ id : SeLe4n.SchedContextId, (schedContextReturnLinks st vS receiver).getSchedContext? id =
      if vS.val = id.toObjId then some { sc with boundThreadCode := 0 } else st.getSchedContext? id := by
    intro id
    unfold SystemState.getSchedContext?
    rw [hL, ObjectStore.getElem?_insert', ObjectStore.getElem?_insert']
    by_cases h1 : receiver.toObjId = id.toObjId
    · rw [← h1]; simp only [beq_iff_eq, ↓reduceIte, hNe, hTo]
    · simp only [beq_iff_eq, h1, ↓reduceIte]
      by_cases h2 : vS.val = id.toObjId
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
  have hSC : ∀ id, id ≠ SeLe4n.SchedContextId.ofObjId vS.val →
      ((schedContextReturnPerform st vS receiver).getSchedContext? id).map scDonationReads =
      (st.getSchedContext? id).map scDonationReads := by
    intro id hid
    rw [hOff.getSchedContext?_map scDonationReads, hSx]
    have : ¬ vS.val = id.toObjId := by
      intro e; apply hid; rw [← SeLe4n.SchedContextId.toObjId_ofObjId vS.val] at e
      exact (SeLe4n.SchedContextId.toObjId_injective _ _ e).symm
    rw [ite_eq_right this]
  have hSR : ((schedContextReturnPerform st vS receiver).getSchedContext?
      (SeLe4n.SchedContextId.ofObjId vS.val)).map (·.boundThread) = some none := by
    rw [hOff.getSchedContext?_map (·.boundThread), hSx]
    simp only [SeLe4n.SchedContextId.toObjId_ofObjId, ↓reduceIte, Option.map_some]; rfl
  have hSS : (st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vS.val)).map (·.boundThread) =
      some (some receiver) := by rw [hS, Option.map_some, hSB]
  unfold receiveLegRefusal?
  rw [dualReceiveRefusal?_returned hR hP endpointId receiver replyId hU,
    handoffRefusal?_returned hR hP endpointId receiver replyId hU hB hSC hSR hSS]

end SeLe4n.Kernel
