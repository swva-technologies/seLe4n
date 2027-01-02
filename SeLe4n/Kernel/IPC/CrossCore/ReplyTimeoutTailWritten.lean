-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyTimeoutTail
import SeLe4n.Kernel.IPC.CrossCore.TimeoutWritten

/-!
# WS-SX SX69.2 — `doReplyTransfer`'s tail, written in place

The compiled form of `replyTimeoutTail`: the outcome read off the state the
reply left, with no option or target built; on a re-fault the consumed time's
restart in the context's slot (badge and count read first), the answered
thread taken off the run queue its reply placed it on, the Call's refusal read
on that state, and the Call that lends nothing handed the fault's words
(`timeoutDeliverHandledWords`, the tick's).  Proven equal to the specification
(`replyTimeoutTail_eq_impl`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)

section
attribute [local irreducible] LookupFault.ofStored

/-- The timeout handler resolves alike in two stores that agree off the
run-queue links: it reads the thread's handler capability and its CSpace root,
and the endpoint. -/
theorem resolveTimeoutHandler_of_agreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st) (tid : SeLe4n.ThreadId) :
    resolveTimeoutHandler st' tid = resolveTimeoutHandler st tid := by
  have hT := h.getTcb? tid
  have hE : ∀ e, st'.getEndpoint? e = st.getEndpoint? e := fun e => by
    unfold SystemState.getEndpoint?
    cases e1 : st.objects[e]? with
    | none =>
      rw [(h.get_none_iff).mpr e1]
    | some o =>
      cases o with
      | endpoint ep => rw [h.get_endpoint_iff.mpr e1]
      | tcb t =>
        obtain ⟨t', ht', _⟩ := h.get_tcb e1
        rw [ht']
      | _ => rw [h.get_of_not_tcb (fun _ e => KernelObject.noConfusion e) e1]
  unfold resolveTimeoutHandler
  cases e1 : st.getTcb? tid with
  | none =>
    rw [e1] at hT
    cases e2 : st'.getTcb? tid with
    | none => rfl
    | some _ => rw [e2] at hT; cases hT
  | some t =>
    rw [e1] at hT
    cases e2 : st'.getTcb? tid with
    | none => rw [e2] at hT; cases hT
    | some t' =>
      rw [e2] at hT
      have ht := TCB.eq_withRunLinks_of_withoutRunLinks_eq (Option.some.inj hT)
      have hC : t'.timeoutHandlerCap = t.timeoutHandlerCap := by rw [ht]
      have hR : t'.cspaceRoot = t.cspaceRoot := by rw [ht]
      simp only [hC, hR, hE]


/-- **The re-fault, written in place**: the badge and the consumed count read,
the count restarted in the context's slot, the answered thread taken off its
placement, then the Call's refusal read on that state and, admitted, the Call
that lends nothing handed the fault's words. -/
@[inline] def replyTimeoutRefaultW (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (scId : SchedContextId) (epId : SeLe4n.ObjId) (cap : Capability) : SystemState :=
  match st.getSchedContext? scId with
  | none => st
  | some sc =>
      let badge := sc.badge
      let consumed := sc.consumed
      let st1 := descheduleAtPlacement (st.modifyObject scId.toObjId
        (SystemState.mapSchedContextObject SchedContext.updateConsumed)) t
      if timeoutCallRefused st1 t epId cap.canLinkReply then st1 else
      match st1.getTcb? t with
      | some x =>
          timeoutDeliverHandledWords st1 t c epId cap.badgeWord cap.badged cap.canLinkReply
            5 false badge consumed 0 x.registerContext.pc x.registerContext.sp
            x.registerContext.x30 0 x.registerContext.x0 x.registerContext.x1
            x.registerContext.x2 x.registerContext.x3 x.registerContext.x4
            x.registerContext.x5 x.registerContext.x6 x.registerContext.x7
      | none =>
          timeoutDeliverHandledWords st1 t c epId cap.badgeWord cap.badged cap.canLinkReply
            5 false badge consumed 0 0 0 0 0 0 0 0 0 0 0 0 0

/-- A refused timeout Call leaves the state it was handed: every refusal of
the Call returns its pre-state, and a fault payload carries no capabilities. -/
theorem timeoutFaultDeliverOnCore_refused_state (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (f : Fault) (ctx : FaultContext) (tgt : FaultHandlerTarget)
    (hRes : resolveTimeoutHandler st tid = .ok tgt)
    (hRef : timeoutCallRefused st tid tgt.endpoint tgt.cap.canLinkReply = true) :
    (timeoutFaultDeliverOnCore st tid f ctx c).1 = st := by
  have hD := timeoutFaultDeliverOnCore_refused st tid c f ctx tgt hRes hRef
  have hReq : sendCapRequest st tgt.endpoint tid
      (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) = none := by
    unfold sendCapRequest; split <;> (try rfl); split <;> rfl
  revert hD
  unfold timeoutFaultDeliverOnCore
  rw [hRes]
  simp only
  rw [endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq]
  cases hC : endpointCallOnCore tgt.endpoint tid
      (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) c st with
  | mk S r =>
    cases r with
    | ok _ => intro h; cases h
    | error e =>
      intro _
      simp only [Except.map]
      revert hC
      unfold endpointCallOnCore
      repeat' split
      all_goals (intro h; first | (cases h; rfl) | (simp only [Prod.mk.injEq] at h; exact h.1.symm) | cases h)

/-- **The re-fault's specification, read as the compiled arm reads it**: for a
handler that resolves, the in-place re-fault. -/
theorem replyTimeoutRefault_eq_w (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (scId : SchedContextId) (tgt : FaultHandlerTarget)
    (hR : resolveTimeoutHandler st t = .ok tgt) :
    replyTimeoutRefault st c t scId = replyTimeoutRefaultW st c t scId tgt.endpoint tgt.cap := by
  unfold replyTimeoutRefault
  split
  · rename_i hS; unfold replyTimeoutRefaultW; rw [hS]
  · rename_i sc hS
    have hW0 : replyTimeoutRefaultW st c t scId tgt.endpoint tgt.cap =
        (let st1 := descheduleAtPlacement (st.modifyObject scId.toObjId
          (SystemState.mapSchedContextObject SchedContext.updateConsumed)) t
        if timeoutCallRefused st1 t tgt.endpoint tgt.cap.canLinkReply then st1 else
        match st1.getTcb? t with
        | some x =>
            timeoutDeliverHandledWords st1 t c tgt.endpoint tgt.cap.badgeWord tgt.cap.badged
              tgt.cap.canLinkReply 5 false sc.badge sc.consumed 0 x.registerContext.pc
              x.registerContext.sp x.registerContext.x30 0 x.registerContext.x0
              x.registerContext.x1 x.registerContext.x2 x.registerContext.x3
              x.registerContext.x4 x.registerContext.x5 x.registerContext.x6
              x.registerContext.x7
        | none =>
            timeoutDeliverHandledWords st1 t c tgt.endpoint tgt.cap.badgeWord tgt.cap.badged
              tgt.cap.canLinkReply 5 false sc.badge sc.consumed 0 0 0 0 0 0 0 0 0 0 0 0 0) := by
      unfold replyTimeoutRefaultW; rw [hS]
    rw [hW0]
    dsimp only
    have hW : st.updateSchedContext scId SchedContext.updateConsumed =
        st.modifyObject scId.toObjId
          (SystemState.mapSchedContextObject SchedContext.updateConsumed) := by
      rw [SystemState.updateSchedContext_eq_impl]
      unfold SystemState.updateSchedContextImpl
      rw [hS]
    rw [hW]
    generalize hX : descheduleAtPlacement (st.modifyObject scId.toObjId
      (SystemState.mapSchedContextObject SchedContext.updateConsumed)) t = X
    have hR' : resolveTimeoutHandler X t = .ok tgt := by
      rw [← hX, resolveTimeoutHandler_of_agreeOffRunLinks
        (descheduleAtPlacement_objectsAgreeOffRunLinks _ _),
        resolveTimeoutHandler_modifyObject_mapSc, hR]
    cases hF : timeoutCallRefused X t tgt.endpoint tgt.cap.canLinkReply with
    | true =>
      simp only [↓reduceIte]
      exact timeoutFaultDeliverOnCore_refused_state _ _ _ _ _ _ hR' hF
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hT : X.getTcb? t with
      | none =>
        simp only
        rw [(timeoutFaultDeliverOnCore_written X t c (.timeout sc.badge sc.consumed)
          (Architecture.faultContextOfThread X t 0 0) tgt hR' hF).1]
        unfold Architecture.faultContextOfThread
        rw [hT]; rfl
      | some x =>
        simp only
        rw [(timeoutFaultDeliverOnCore_written X t c (.timeout sc.badge sc.consumed)
          (Architecture.faultContextOfThread X t x.registerContext.pc 0) tgt hR' hF).1]
        unfold Architecture.faultContextOfThread
        rw [hT]; rfl

end

set_option compiler.extract_closed false in
/-- **The compiled tail**: the answered thread's runnability, its context's
head and its timeout handler read off the state the reply left, with no option
or target built; a re-fault written in place, every other outcome the state as
the reply left it. -/
@[inline] def replyTimeoutTailImpl (ctx : LabelingContext) (c : CoreId) (st : SystemState)
    (t : SeLe4n.ThreadId) (answeredTimeout : Bool) : SystemState :=
  match st.getTcb? t with
  | none => st
  | some tcb =>
      if !tcb.isRunnable then st else
      match tcb.schedContextBinding with
      | .unbound => st
      | .bound scId | .donated scId _ =>
          match st.getSchedContext? scId with
          | none => st
          | some sc =>
              if sc.budgetRemaining.isPositive then st
              else if answeredTimeout then st
              else
                resolveTimeoutHandlerK st t (fun _ => st) fun epId cap =>
                  if endpointFlowGate ctx epId (ctx.threadLabelOf t) (ctx.endpointLabelOf epId) then
                    replyTimeoutRefaultW st c t scId epId cap
                  else st

@[csimp] theorem replyTimeoutTail_eq_impl : @replyTimeoutTail = @replyTimeoutTailImpl := by
  funext ctx c st t a
  unfold replyTimeoutTail replyTimeoutOutcome replyTimeoutTailImpl timeoutHandlerAdmitted
  simp only [resolveTimeoutHandlerK_eq]
  cases hT : st.getTcb? t with
  | none => rfl
  | some tcb =>
    simp only
    cases hR : tcb.isRunnable with
    | false => simp
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hB : tcb.schedContextBinding with
    | unbound => simp [SchedContextBinding.scId?]
    | bound scId | donated scId _ =>
      simp only [SchedContextBinding.scId?]
      cases hS : st.getSchedContext? scId with
      | none => rfl
      | some sc =>
        simp only
        cases hP : sc.budgetRemaining.isPositive with
        | true => simp
        | false =>
          cases a with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
            cases hRes : resolveTimeoutHandler st t with
            | error e => simp
            | ok tgt =>
              simp only
              by_cases hG : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf t)
                  (ctx.endpointLabelOf tgt.endpoint) = true
              · rw [ite_eq_left hG, ite_eq_left hG]
                exact replyTimeoutRefault_eq_w st c t scId tgt hRes
              · rw [ite_eq_right hG, ite_eq_right hG]

end SeLe4n.Kernel
