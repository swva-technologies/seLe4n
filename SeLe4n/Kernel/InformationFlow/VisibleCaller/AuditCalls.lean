-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.DeclassificationPerCore
import SeLe4n.Kernel.InformationFlow.VisibleCaller.CNodeWrites
import SeLe4n.Kernel.InformationFlow.VisibleCaller.ObjectReads

/-!
# The audit calls, for a caller the observer sees

The audit read, the audit drain and the declassification of an object.

The read and the drain serve the configured monitor alone.  Its clearance
dominates every label, so an observer that sees the monitor is one every label
flows to, and its view holds the trail and the refusal ledger whole
(`auditTrailObservable_of_monitor`).  So both calls answer from the view, and no
premise about the trail is left.

A declassification appends one row.  Two things outside the view reach it, and
each is a premise, asked only of the observer it concerns:

* whether the trail has room (`auditRoomAlike`).  The trail is shared by every
  subject, and a full one refuses the downgrade, so a subject the observer
  cannot see can fill it.  This is the accepted covert channel CC-8.
* the caller's taint words, which the row holds and no view shows.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section AuditCalls

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **Whoever sees the audit monitor sees the trail**: the monitor's validated
clearance dominates every label and flows to the monitor, which flows to the
observer. -/
theorem auditTrailObservable_of_monitor {t : SeLe4n.ThreadId}
    (hM : auditMonitorAuthorized (liftLabelingContext ctx) (validatedAuditMonitorClearance ctx)
      ((liftLabelingContext ctx).threadDomainOf t) = true)
    (hT : threadObservable ctx observer t = true) : auditTrailObservable observer = true := by
  cases hV : validatedAuditMonitorClearance ctx with
  | none => rw [hV] at hM; cases hM
  | some m =>
    rw [hV] at hM
    unfold validatedAuditMonitorClearance at hV
    split at hV
    · cases hV
    · split at hV
      · next hAll =>
        cases hV
        refine List.all_eq_true.mpr fun l hl => ?_
        refine securityFlowsTo_trans _ _ _ ?_ hT
        rw [← securityLabelLattice_canFlow_embed]
        exact DomainFlowPolicy.securityLabelLattice_transitive _ _ _
          (List.all_eq_true.mp hAll l hl) hM
      · cases hV

/-- An observer that sees the trail has the same trail and the same refusal
ledger in both runs. -/
theorem lowEquivalent_smp.auditRecords {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hO : auditTrailObservable observer = true) :
    s₁.declassificationAudit = s₂.declassificationAudit ∧
      s₁.declassificationRefusals = s₂.declassificationRefusals := by
  have h : projectAuditTrail observer s₁ = projectAuditTrail observer s₂ :=
    congrArg ObservableState.auditTrail (hL Concurrency.bootCoreId)
  simpa only [projectAuditTrail, hO, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] using h

/-- **One value returned to a thread in two runs.** -/
theorem writeCallReturnWord_lowEquivalent_pair {s₁ s₂ : SystemState} (t : SeLe4n.ThreadId)
    (w : UInt64) (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂) :
    lowEquivalent_smp ctx observer (Architecture.writeCallReturnWord s₁ t w)
      (Architecture.writeCallReturnWord s₂ t w) := by
  refine updateTcb_lowEquivalent_pair t _ hI₁ hI₂ (fun a b h => ?_) hL
  have eR : a.registerContext = b.registerContext := congrArg (fun o : KernelObject =>
    match o with | .tcb t => t.registerContext | _ => default) h
  have eC : a.trappedCall = b.trappedCall := by unfold TCB.trappedCall; rw [eR]
  unfold TCB.withCallReturnWord
  rw [eC]
  split
  · exact projectTcb_registers_pair (fun r => Architecture.stageReturnWords r w 0 r.x2 r.x3 r.x4 r.x5) h
  · exact h

/-- **The trail written in two runs**: alike where the observer sees the same
trail after it, or may see none. -/
theorem auditWrite_lowEquivalent_pair {s₁ s₂ : SystemState} {r₁ r₂ : AuditRing}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hR : auditTrailObservable observer = true → r₁ = r₂) :
    lowEquivalent_smp ctx observer { s₁ with declassificationAudit := r₁ }
      { s₂ with declassificationAudit := r₂ } := by
  intro c
  cases hO : auditTrailObservable observer with
  | false =>
    exact (declassificationAudit_write_preserves_projectionOnCore ctx observer s₁ r₁ c hO).trans
      ((hL c).trans
        (declassificationAudit_write_preserves_projectionOnCore ctx observer s₂ r₂ c hO).symm)
  | true =>
    have hA := hL.auditRecords hO
    have e : ∀ (s : SystemState) (r : AuditRing),
        projectStateOnCore ctx observer { s with declassificationAudit := r } c =
          { projectStateOnCore ctx observer s c with
            auditTrail := projectAuditTrail observer { s with declassificationAudit := r } } :=
      fun _ _ => rfl
    have hT : projectAuditTrail observer { s₁ with declassificationAudit := r₁ } =
        projectAuditTrail observer { s₂ with declassificationAudit := r₂ } := by
      simp only [projectAuditTrail, hA.2, hR hO]
    have hV : projectStateOnCore ctx observer s₁ c = projectStateOnCore ctx observer s₂ c := hL c
    show projectStateOnCore ctx observer _ c = projectStateOnCore ctx observer _ c
    rw [e s₁ r₁, e s₂ r₂, hV, hT]

/-- **The audit read's answer on a state**: the state its value leaves, in the
caller's registers, as the `.auditRead` arm writes it. -/
noncomputable def auditReadReturned (ctx : LabelingContext) (c : CoreId) (t : SeLe4n.ThreadId)
    (op : AuditReadOp) (st : SystemState) : Except KernelError SystemState :=
  match auditReadFromCore (liftLabelingContext ctx) (validatedAuditMonitorClearance ctx) c op st with
  | .error e => .error e
  | .ok (w, st') => .ok (Architecture.writeCallReturnWord st' t w.toUInt64)

/-- **The audit drain's answer on a state**, as the `.auditDrain` arm writes
it. -/
noncomputable def auditDrainReturned (ctx : LabelingContext) (c : CoreId) (t : SeLe4n.ThreadId)
    (count : Nat) (st : SystemState) : Except KernelError SystemState :=
  match auditDrainVisiblePrefix (liftLabelingContext ctx) (validatedAuditMonitorClearance ctx)
      c count st with
  | .error e => .error e
  | .ok (n, st') => .ok (Architecture.writeCallReturnWord st' t n.toUInt64)

/-- **The audit read tells a visible caller nothing outside the view.** -/
theorem auditRead_answersAlike {op : AuditReadOp} {c : CoreId} {caller : SeLe4n.ThreadId}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true) :
    answersAlike ctx observer (auditReadReturned ctx c caller op s₁)
      (auditReadReturned ctx c caller op s₂) := by
  have hCur₂ := hL.visibleCaller hCaller hCur
  unfold auditReadReturned auditReadFromCore auditReaderDomain
  rw [hCur, hCur₂]
  cases hV : validatedAuditMonitorClearance ctx with
  | none => exact rfl
  | some m =>
    simp only [Option.map_some]
    cases hM : auditMonitorAuthorized (liftLabelingContext ctx) (some m)
        ((liftLabelingContext ctx).threadDomainOf caller) with
    | false => exact rfl
    | true =>
      have hA := hL.auditRecords (auditTrailObservable_of_monitor (hV ▸ hM) hCaller)
      rw [auditRead_determined_by_view (liftLabelingContext ctx) (some m) _ s₁ s₂ op
        (by unfold SystemState.declassificationAuditLog; rw [hA.1])
        (fun _ => by unfold SystemState.declassificationAuditEpoch; rw [hA.1]) (fun _ => hA.2)]
      simp only [↓reduceIte]
      cases auditReadWord (liftLabelingContext ctx) (some m)
          ((liftLabelingContext ctx).threadDomainOf caller) s₂ op with
      | error e => exact rfl
      | ok w =>
        by_cases hw : w < 2 ^ 64
        · simp only [hw, ↓reduceIte]
          exact writeCallReturnWord_lowEquivalent_pair caller _ hI₁ hI₂ hL
        · simp only [hw, ↓reduceIte]; exact rfl

/-- **The audit drain tells a visible caller nothing outside the view**, and
what it removes is what the observer sees removed. -/
theorem auditDrain_answersAlike {count : Nat} {c : CoreId} {caller : SeLe4n.ThreadId}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true) :
    answersAlike ctx observer (auditDrainReturned ctx c caller count s₁)
      (auditDrainReturned ctx c caller count s₂) := by
  have hCur₂ := hL.visibleCaller hCaller hCur
  unfold auditDrainReturned auditDrainVisiblePrefix auditMonitorGate auditDrainViewComplete
    auditReaderDomain
  rw [hCur, hCur₂]
  simp only [Option.map_some]
  cases hM : auditMonitorAuthorized (liftLabelingContext ctx) (validatedAuditMonitorClearance ctx)
      ((liftLabelingContext ctx).threadDomainOf caller) with
  | false => exact rfl
  | true =>
    have hA := hL.auditRecords (auditTrailObservable_of_monitor hM hCaller)
    unfold SystemState.declassificationAuditLog
    rw [hA.1]
    generalize (true && decide (auditLogVisibleTo (liftLabelingContext ctx)
      ((liftLabelingContext ctx).threadDomainOf caller) s₂.declassificationAudit.toList =
        s₂.declassificationAudit.toList)) = b
    cases b with
    | false => exact rfl
    | true =>
      simp only [↓reduceIte]
      by_cases hD : s₂.declassificationAudit.drainAdmitted
          (min count s₂.declassificationAudit.length) = true
      · simp only [hD, ↓reduceIte]
        exact writeCallReturnWord_lowEquivalent_pair caller _ hI₁ hI₂
          (auditWrite_lowEquivalent_pair hL fun _ => rfl)
      · simp only [hD]; exact rfl

/-- **The trail has room in both runs or in neither.** -/
def auditRoomAlike (s₁ s₂ : SystemState) : Prop :=
  s₁.declassificationAudit.length < maxDeclassificationAuditEntries ↔
    s₂.declassificationAudit.length < maxDeclassificationAuditEntries

/-- **A declassification tells a visible caller nothing outside the view**,
where its target exists in both runs or in neither.  An observer that does not
see the trail needs the trail's room to agree, and one that does needs the
caller's taint words to agree. -/
theorem declassifyObjectFromCore_answersAlike {targetId : SeLe4n.ObjId}
    {declPolicy : DeclassificationPolicy} {c : CoreId} {caller : SeLe4n.ThreadId}
    {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hTarget : (s₁.getObjectType? targetId).isSome = (s₂.getObjectType? targetId).isSome)
    (hRoom : auditTrailObservable observer = false → auditRoomAlike s₁ s₂)
    (hTaint : auditTrailObservable observer = true →
      s₁.taintWordsAt caller.toObjId = s₂.taintWordsAt caller.toObjId) :
    answersAlike ctx observer
      (stateOf (declassifyObjectFromCore (liftLabelingContext ctx) declPolicy c targetId s₁))
      (stateOf (declassifyObjectFromCore (liftLabelingContext ctx) declPolicy c targetId s₂)) := by
  have hCur₂ := hL.visibleCaller hCaller hCur
  have hR : auditRoomAlike s₁ s₂ := by
    cases hO : auditTrailObservable observer with
    | false => exact hRoom hO
    | true => unfold auditRoomAlike; rw [(hL.auditRecords hO).1]
  unfold declassifyObjectFromCore
  rw [hCur, hCur₂]
  cases h₁ : s₁.getObjectType? targetId <;> cases h₂ : s₂.getObjectType? targetId <;>
    rw [h₁, h₂] at hTarget
  · exact rfl
  · cases hTarget
  · cases hTarget
  · dsimp only
    unfold authorizeDeclassificationOnCore
    split
    · exact rfl
    · unfold recordDeclassificationChecked
      by_cases hr : s₁.declassificationAudit.length < maxDeclassificationAuditEntries
      · simp only [hr, hR.mp hr, ↓reduceIte]
        refine auditWrite_lowEquivalent_pair hL fun hO => ?_
        have hA := (hL.auditRecords hO).1
        simp only [declassifyStoreEvent, declassifyStoreEventWithTags, declassificationActorWords,
          SystemState.declassificationAuditEpoch, hA, hTaint hO]
      · have hr₂ : ¬ s₂.declassificationAudit.length < maxDeclassificationAuditEntries :=
          fun h => hr (hR.mpr h)
        simp only [hr, hr₂, ↓reduceIte]
        exact rfl

end AuditCalls

end SeLe4n.Kernel
