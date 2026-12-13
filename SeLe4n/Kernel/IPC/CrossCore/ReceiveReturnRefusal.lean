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
      cases r.stasherCode with
      | zero => rfl
      | succ k =>
        dsimp only
        have hT := hR.getTcb?_off ⟨k⟩
        cases hs' : s'.getTcb? ⟨k⟩ <;> cases hs : s.getTcb? ⟨k⟩ <;> rw [hs', hs] at hT <;>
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

end SeLe4n.Kernel
