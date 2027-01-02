-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.TimeoutFault

/-!
# WS-SX SX69.2 — the tail of seL4-MCS's `doReplyTransfer`

After any reply, seL4-MCS checks the answered thread's own context
(`doReplyTransfer`, `src/kernel/thread.c`):

```
if (receiver->tcbSchedContext && isRunnable(receiver)) {
    if (refill_ready(sc) && refill_sufficient(sc, 0)) possibleSwitchTo(receiver);
    else if (validTimeoutHandler(receiver) && fault_type != seL4_Fault_Timeout)
        { current_fault = seL4_Fault_Timeout_new(sc->scBadge); handleTimeout(receiver); }
    else postpone(sc);
}
```

The three outcomes are chosen by one function (`replyTimeoutOutcome`); the
re-fault is its own arm (`replyTimeoutRefault`), the timeout fault sent from
the answered thread without lending its context, as the tick's is
(`timeoutFaultDeliverOnCore`).  The other two outcomes write nothing here: a
ready context's thread is placed by the reply itself, and a context whose
refill is not ready already waits on its release queue (seLe4n queues a
used-up context where it is used up, and a bind of an unreleased context
postpones it), which is seL4's `postpone`.

A reply finds an answered thread's context unready only when the replier did
not run on it: a replier holding the context had budget when it replied.  One
way there is a bind: a used-up context unbound from a timeout faulter and
bound to a thread blocked on a reply.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)

/-- WS-SX SX69.2: what the reply's tail does to the answered thread. -/
inductive ReplyTimeoutOutcome where
  /-- Nothing: no context, not runnable, or its context is ready now (the
  reply placed the thread; seL4's `possibleSwitchTo`). -/
  | runs
  /-- The context's refill is not ready and the thread has an admitted timeout
  handler, and the fault the reply answered was not a timeout fault: seL4's
  `handleTimeout`, on the context `scId`. -/
  | refaults (scId : SchedContextId)
  /-- The context waits for its refill (seL4's `postpone`; the context is on
  its release queue already). -/
  | waits

/-- WS-SX SX69.2: **the outcome of `doReplyTransfer`'s tail** for the answered
thread `t`, on the state the reply left.  `answeredTimeout` is whether the
fault the reply answered was a timeout fault (seL4's `fault_type ==
seL4_Fault_Timeout`, read before the reply cleared it).  The context's
readiness is its head's budget now (`budgetRemaining`), the fact the
scheduler's eligibility reads. -/
noncomputable def replyTimeoutOutcome (ctx : LabelingContext) (st : SystemState)
    (t : SeLe4n.ThreadId) (answeredTimeout : Bool) : ReplyTimeoutOutcome :=
  match st.getTcb? t with
  | none => .runs
  | some tcb =>
      if !tcb.isRunnable then .runs else
      match tcb.schedContextBinding.scId? with
      | none => .runs
      | some scId =>
          match st.getSchedContext? scId with
          | none => .runs
          | some sc =>
              if sc.budgetRemaining.isPositive then .runs
              else if !answeredTimeout && timeoutHandlerAdmitted ctx st t then .refaults scId
              else .waits

/-- WS-SX SX69.2: **the re-fault** (seL4's `handleTimeout` from
`doReplyTransfer`): the context's consumed time read into the message and
restarted (`schedContext_updateConsumed`), and the timeout fault sent from the
answered thread to its timeout handler without lending the context.  The
thread is not running, so nothing is charged; the restart address is its saved
program counter, where the reply left it to resume.  The reply's wake placed
the thread on its home core's run queue, where its empty context kept it
ineligible; it is taken off at that placement first (`descheduleAtPlacement`,
seL4's `tcbSchedDequeue` in `sendFaultIPC`'s block), so the Call's own removal
on the executing core has nothing left to do.  The answered thread runs on no
core, so no core is stalled: seL4-SMP takes no `remoteTCBStall` here either.
A refused send leaves the state as the Call left it, as at the tick. -/
noncomputable def replyTimeoutRefault (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (scId : SchedContextId) : SystemState :=
  match st.getSchedContext? scId with
  | none => st
  | some sc =>
      let st1 := descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t
      let pc := match st1.getTcb? t with
        | some tcb => tcb.registerContext.pc
        | none => 0
      let fctx := Architecture.faultContextOfThread st1 t pc 0
      (timeoutFaultDeliverOnCore st1 t (.timeout sc.badge sc.consumed) fctx c).1

/-- WS-SX SX69.2: **`doReplyTransfer`'s tail**, run on core `c` after a reply
answered `t`. -/
noncomputable def replyTimeoutTail (ctx : LabelingContext) (c : CoreId) (st : SystemState)
    (t : SeLe4n.ThreadId) (answeredTimeout : Bool) : SystemState :=
  match replyTimeoutOutcome ctx st t answeredTimeout with
  | .refaults scId => replyTimeoutRefault st c t scId
  | .runs | .waits => st

/-- **The shape of a timeout delivery**: the state is the entry state (nothing
resolved), the Call's own state on a refused Call, or the Call's state staged
and recorded on a delivered one. -/
theorem timeoutFaultDeliverOnCore_shape (st : SystemState) (t : SeLe4n.ThreadId) (f : Fault)
    (fctx : FaultContext) (c : CoreId) :
    (timeoutFaultDeliverOnCore st t f fctx c).1 = st ∨
    ∃ tgt, resolveTimeoutHandler st t = .ok tgt ∧
      ((∃ st' e, endpointCallWithCapsOnCore tgt.endpoint t
          (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st = (st', .error e) ∧
          (timeoutFaultDeliverOnCore st t f fctx c).1 = st') ∨
       (∃ st' summary sgi?, endpointCallWithCapsOnCore tgt.endpoint t
          (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st = (st', .ok (summary, sgi?)) ∧
          (timeoutFaultDeliverOnCore st t f fctx c).1 =
            recordPendingFault (Architecture.stageWokenDelivery st'
              ((st.getEndpoint? tgt.endpoint).bind (·.recvHead)) summary.capInfo) t
              { fault := f, context := fctx })) := by
  unfold timeoutFaultDeliverOnCore
  split
  · exact .inl rfl
  · rename_i tgt hR
    refine .inr ⟨tgt, hR, ?_⟩
    rcases hC : endpointCallWithCapsOnCore tgt.endpoint t
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st with ⟨st', _ | ⟨summary, sgi?⟩⟩
    · exact .inl ⟨st', _, rfl, rfl⟩
    · exact .inr ⟨st', summary, sgi?, rfl, rfl⟩

/-- **The shape of the tail**: the state it was handed, or a re-fault on a
context `sc` of `st` — the delivery, from the state with the consumed count
restarted and the answered thread taken off its placement. -/
theorem replyTimeoutTail_shape (ctx : LabelingContext) (c : CoreId) (st : SystemState)
    (t : SeLe4n.ThreadId) (a : Bool) :
    replyTimeoutTail ctx c st t a = st ∨
    ∃ scId sc f fctx, replyTimeoutOutcome ctx st t a = .refaults scId ∧
      st.getSchedContext? scId = some sc ∧
      replyTimeoutTail ctx c st t a = (timeoutFaultDeliverOnCore
        (descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t)
        t f fctx c).1 := by
  unfold replyTimeoutTail
  split
  · rename_i scId hO
    unfold replyTimeoutRefault
    split
    · exact .inl rfl
    · rename_i sc hS
      exact .inr ⟨scId, sc, _, _, hO, hS, rfl⟩
  · exact .inl rfl
  · exact .inl rfl

/-- **The tail keeps the object store's extension invariant.** -/
theorem replyTimeoutTail_objects_invExt (ctx : LabelingContext) (c : CoreId) (st : SystemState)
    (t : SeLe4n.ThreadId) (a : Bool) (hInv : st.objects.invExt) :
    (replyTimeoutTail ctx c st t a).objects.invExt := by
  rcases replyTimeoutTail_shape ctx c st t a with h | ⟨scId, sc, f, fctx, -, -, h⟩ <;> rw [h]
  · exact hInv
  have h2 := descheduleAtPlacement_preserves_objects_invExt
    (st.updateSchedContext scId SchedContext.updateConsumed) t
    (SystemState.updateSchedContext_preserves_objects_invExt st scId SchedContext.updateConsumed hInv)
  generalize descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t
    = X at h2
  have hC := fun ep payload =>
    endpointCallWithCapsOnCore_preserves_objects_invExt ep t payload c X h2
  rcases timeoutFaultDeliverOnCore_shape X t f fctx c with e | ⟨tgt, -, ⟨st', er, hc, e⟩ | ⟨st', sm, sg, hc, e⟩⟩
    <;> rw [e]
  · exact h2
  · have := hC tgt.endpoint (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply); rw [hc] at this
    exact this
  · have := hC tgt.endpoint (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply); rw [hc] at this
    exact recordPendingFault_preserves_objects_invExt _ t _
      (stageWokenDelivery_preserves_objects_invExt _ _ _ this)

/-- **A relation every step of the tail keeps, the tail keeps**: the consumed
count's restart in the context's slot, the answered thread's removal from its
placement, the timeout Call (its state on either answer), the woken handler's
frame and the fault record.  Each step is handed a state whose object store
keeps its extension invariant. -/
theorem replyTimeoutTail_induction {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b d}, R a b → R b d → R a d)
    (hU : ∀ s scId sc, s.objects.invExt → s.getSchedContext? scId = some sc →
      R s (s.updateSchedContext scId SchedContext.updateConsumed))
    (hD : ∀ s t, s.objects.invExt → R s (descheduleAtPlacement s t))
    (hC : ∀ s ep t payload c, s.objects.invExt → R s (endpointCallWithCapsOnCore ep t payload c s).1)
    (hS : ∀ s w n, s.objects.invExt → R s (Architecture.stageWokenDelivery s w n))
    (hRec : ∀ s t tf, s.objects.invExt → R s (recordPendingFault s t tf))
    (ctx : LabelingContext) (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId) (a : Bool)
    (hInv : st.objects.invExt) : R st (replyTimeoutTail ctx c st t a) := by
  rcases replyTimeoutTail_shape ctx c st t a with h | ⟨scId, sc, f, fctx, -, hS0, h⟩ <;> rw [h]
  · exact hRefl st
  have hI1 := SystemState.updateSchedContext_preserves_objects_invExt st scId
    SchedContext.updateConsumed hInv
  have h1 := hTrans (hU st scId sc hInv hS0) (hD _ t hI1)
  have h2 := descheduleAtPlacement_preserves_objects_invExt _ t hI1
  generalize descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t
    = X at h1 h2
  rcases timeoutFaultDeliverOnCore_shape X t f fctx c with
    e | ⟨tgt, -, ⟨st', er, hc, e⟩ | ⟨st', sm, sg, hc, e⟩⟩ <;> rw [e]
  · exact h1
  · have := hC X tgt.endpoint t (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c h2
    rw [hc] at this
    exact hTrans h1 this
  · have h3 := hC X tgt.endpoint t (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c h2
    have hI3 := endpointCallWithCapsOnCore_preserves_objects_invExt tgt.endpoint t
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c X h2
    rw [hc] at h3 hI3
    exact hTrans (hTrans h1 h3) (hTrans (hS st' _ _ hI3)
      (hRec _ t _ (stageWokenDelivery_preserves_objects_invExt _ _ _ hI3)))

/-- **The thread a re-fault blocks is runnable**: the tail re-faults only a
thread the reply left ready and active. -/
theorem replyTimeoutOutcome_refaults_runnable {ctx : LabelingContext} {st : SystemState}
    {t : SeLe4n.ThreadId} {a : Bool} {s : SchedContextId}
    (h : replyTimeoutOutcome ctx st t a = .refaults s) :
    ∃ tcb, st.getTcb? t = some tcb ∧ tcb.ipcState = .ready ∧ tcb.threadState ≠ .Inactive := by
  unfold replyTimeoutOutcome at h
  split at h
  · cases h
  · rename_i tcb hT
    by_cases hR : tcb.isRunnable = true
    · simp only [TCB.isRunnable, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hR
      exact ⟨tcb, hT, hR.1, hR.2⟩
    · simp only [hR, Bool.not_false, ↓reduceIte] at h
      cases h

/-- A reply answering a timeout fault never re-faults (seL4's `fault_type !=
seL4_Fault_Timeout`). -/
theorem replyTimeoutOutcome_answeredTimeout (ctx : LabelingContext) (st : SystemState)
    (t : SeLe4n.ThreadId) (s : SchedContextId) :
    replyTimeoutOutcome ctx st t true ≠ .refaults s := by
  unfold replyTimeoutOutcome
  intro h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · simp at h

/-- **What a re-fault is**: the answered thread is runnable, bound to `scId`,
whose head holds no budget now, its timeout handler is admitted, and the reply
did not answer a timeout fault. -/
theorem replyTimeoutOutcome_refaults {ctx : LabelingContext} {st : SystemState}
    {t : SeLe4n.ThreadId} {a : Bool} {scId : SchedContextId}
    (h : replyTimeoutOutcome ctx st t a = .refaults scId) :
    a = false ∧ timeoutHandlerAdmitted ctx st t = true ∧
      ∃ tcb sc, st.getTcb? t = some tcb ∧ tcb.isRunnable = true ∧
        tcb.schedContextBinding.scId? = some scId ∧ st.getSchedContext? scId = some sc ∧
        sc.budgetRemaining.isPositive = false := by
  unfold replyTimeoutOutcome at h
  cases hT : st.getTcb? t with
  | none => rw [hT] at h; cases h
  | some tcb =>
    rw [hT] at h
    cases hR : tcb.isRunnable with
    | false => simp [hR] at h
    | true =>
    simp only [hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hB : tcb.schedContextBinding.scId? with
    | none => rw [hB] at h; cases h
    | some s =>
      simp only [hB] at h
      cases hS : st.getSchedContext? s with
      | none => simp only [hS] at h; cases h
      | some sc =>
        simp only [hS] at h
        cases hP : sc.budgetRemaining.isPositive with
        | true => simp [hP] at h
        | false =>
          cases a <;> cases hA : timeoutHandlerAdmitted ctx st t <;>
            simp [hP, hA] at h
          subst h
          exact ⟨rfl, rfl, tcb, sc, rfl, hR, hB, hS, hP⟩

/-- WS-SX SX69.2: whether the fault a reply to `t` answers is a timeout fault,
read before the reply (seL4's `fault_type == seL4_Fault_Timeout` in
`doReplyTransfer`, read before `handleFaultReply` clears it): the fault
record's kind word, which a fault-free thread holds as 0. -/
@[inline] def answersTimeoutFault (st : SystemState) (t : SeLe4n.ThreadId) : Bool :=
  match st.getTcb? t with
  | some tcb => !tcb.lendsOnTake
  | none => false

/-- WS-SX SX69.2: **a re-fault leaves the context waiting for its refill on a
release queue.**  Whenever the tail would re-fault on a configured context (a
positive budget), the context is on some core's release queue, keyed by its
head refill: its head holds nothing, so its budget is all pending
(`refillsConserved`), and its holder is runnable, so the refill is held and
not stranded (`releaseNoRefillStranded`).  The thread the re-fault blocks is
therefore run again when the refill comes due, after its handler answers. -/
theorem replyTimeoutOutcome_refaults_releaseQueued {ctx : LabelingContext} {st : SystemState}
    {t : SeLe4n.ThreadId} {a : Bool} {scId : SchedContextId}
    (h : replyTimeoutOutcome ctx st t a = .refaults scId) (hSound : st.refillsSound)
    (hBi : schedContextBindingBidirectional st) (hId : scId.val ≠ 0)
    (hCfg : ∀ sc, st.getSchedContext? scId = some sc → 0 < sc.budget.val) :
    ∃ c k, (scId, k) ∈ (st.scheduler.replenishQueueOnCore c).entries := by
  obtain ⟨-, -, tcb, sc, hT, hR, hB, hS, hP⟩ := replyTimeoutOutcome_refaults h
  have hWF := SystemState.schedContextWellFormed_of_get hSound.1 hS
  have hb := hCfg sc hS
  have h0 : sc.budgetRemaining.val = 0 := by
    have : ¬ (0 < sc.budgetRemaining.word) := by
      simpa [Budget.isPositive] using hP
    have hw : sc.budgetRemaining.word = 0 := by
      rcases Nat.eq_zero_or_pos sc.budgetRemaining.word.toNat with e | e
      · exact UInt64.toNat_inj.mp (by simpa using e)
      · exact absurd (UInt64.lt_iff_toNat_lt.mpr (by simpa using e)) this
    exact (Budget.word_eq_zero_iff _).mp hw
  have hHead : sc.refillHeadPresent = true := by
    have hC := hWF.2.2.2.2.1
    unfold SchedContext.refillTotal at hC
    cases e : sc.refillHeadPresent with
    | true => rfl
    | false =>
      simp [SchedContext.replenishments, e, h0, sumReplenishments] at hC
      omega
  obtain ⟨sc', hS', hBt⟩ := hBi t tcb scId ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hB
  have hSS : st.getSchedContext? scId = some sc' :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hS'
  rw [hS] at hSS; cases hSS
  have hAct : st.holderActive sc = true := by
    unfold SystemState.holderActive; rw [hBt]
    simp only [hT, Option.any_some]
    unfold TCB.isRunnable at hR
    simp only [Bool.and_eq_true] at hR
    exact hR.2
  refine (fun ⟨c, hc⟩ => ⟨c, _, hc⟩) (hSound.2.1 scId sc.refillHeadEligibleAt hId ?_)
  rw [hS]
  show st.heldReleaseKey? sc = _
  unfold SystemState.heldReleaseKey? SchedContext.releaseKey?
  simp only [hAct, (Budget.word_eq_zero_iff _).mpr h0, hHead, and_self, ↓reduceIte]


/-- WS-SX SX69.2: **the cores a re-fault may write**, read the way
`replyTimeoutRefault` runs: the answered thread's placement on the state with
the consumed count restarted, then the timeout Call's cores on the state with
the thread taken off its placement.  Re-running the steps keeps the write set
and the transition reading one state each. -/
noncomputable def replyTimeoutRefaultCores (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (scId : SchedContextId) : List CoreId :=
  match st.getSchedContext? scId with
  | none => []
  | some _ =>
      let s0 := st.updateSchedContext scId SchedContext.updateConsumed
      let st1 := descheduleAtPlacement s0 t
      descheduleAtPlacementCores s0 t ++
        (match resolveTimeoutHandler st1 t with
         | .ok tgt => endpointCallWriteSet st1 tgt.endpoint c
         | .error _ => [])

/-- WS-SX SX69.2: **the cores the tail may write**: the re-fault's whenever the
answered thread is runnable, its context holds no budget and the reply did not
answer a timeout fault.  The timeout handler's label gate is not read: the lock
set takes no labelling context, so where the gate refuses the set names cores
the tail leaves alone, which a footprint may do. -/
noncomputable def replyTimeoutTailCores (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId)
    (answeredTimeout : Bool) : List CoreId :=
  match st.getTcb? t with
  | none => []
  | some tcb =>
      if !tcb.isRunnable then [] else
      match tcb.schedContextBinding.scId? with
      | none => []
      | some scId =>
          match st.getSchedContext? scId with
          | none => []
          | some sc =>
              if sc.budgetRemaining.isPositive || answeredTimeout then []
              else replyTimeoutRefaultCores st c t scId

/-- On a re-fault the tail's cores are the re-fault's. -/
theorem replyTimeoutTailCores_of_refaults {ctx : LabelingContext} {c : CoreId}
    {st : SystemState} {t : SeLe4n.ThreadId} {a : Bool} {scId : SchedContextId}
    (h : replyTimeoutOutcome ctx st t a = .refaults scId) :
    replyTimeoutTailCores c st t a = replyTimeoutRefaultCores st c t scId := by
  obtain ⟨rfl, -, tcb, sc, hT, hR, hB, hS, hP⟩ := replyTimeoutOutcome_refaults h
  simp [replyTimeoutTailCores, hT, hR, hB, hS, hP]

/-- **The tail writes no release queue**: the consumed count is an object
write, the deschedule leaves the release queues, and so does the timeout
delivery. -/
theorem replyTimeoutTail_replenishQueueOnCore (ctx : LabelingContext) (c : CoreId)
    (st : SystemState) (t : SeLe4n.ThreadId) (a : Bool) (d : CoreId) :
    (replyTimeoutTail ctx c st t a).scheduler.replenishQueueOnCore d =
      st.scheduler.replenishQueueOnCore d := by
  rcases replyTimeoutTail_shape ctx c st t a with h | ⟨scId, sc, f, fctx, -, -, h⟩ <;> rw [h]
  rw [timeoutFaultDeliverOnCore_replenishQueueOnCore, descheduleAtPlacement_replenishQueueOnCore,
    SystemState.updateSchedContext_scheduler]

end SeLe4n.Kernel
