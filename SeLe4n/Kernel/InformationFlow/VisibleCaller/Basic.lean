-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.NotificationLendTwoRun

/-!
# What a caller the observer sees can learn

The one-sided non-interference theorems take the acting thread hidden.  A thread
the observer *does* see needs the two-run form (l4v's `reads_respects`): the
same call, made by the same thread from two states the observer cannot tell
apart, answers the same and leaves two states it still cannot tell apart
(`answersAlike`).  So nothing outside the observer's view reaches the caller's
registers, the refusal it receives, or any object it can see.

An arm reads the object its capability names.  The theorems take that object
visible, as an explicit premise: the arm's flow gate proves it where there is
one (the object's label flows to the caller's, and the caller's to the
observer), and the capability-authority invariant does elsewhere.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section VisibleCaller

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **Two runs the observer cannot tell apart**: both refused for the same
reason, or both done and in states that look the same from every core. -/
def answersAlike (ctx : LabelingContext) (observer : IfObserver) :
    Except KernelError SystemState → Except KernelError SystemState → Prop
  | .ok a, .ok b => lowEquivalent_smp ctx observer a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- A label that flows to a visible thread's is visible. -/
theorem objectObservable_of_flowsToThread {x : SeLe4n.ObjId} {t : SeLe4n.ThreadId}
    (hF : securityFlowsTo (ctx.objectLabelOf x) (ctx.threadLabelOf t) = true)
    (hT : threadObservable ctx observer t = true) : objectObservable ctx observer x = true :=
  securityFlowsTo_trans _ _ _ hF hT

/-- A core whose current thread the observer sees has the same one in both runs. -/
theorem lowEquivalent_smp.visibleCaller {s₁ s₂ : SystemState} {c : CoreId} {t : SeLe4n.ThreadId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hT : threadObservable ctx observer t = true)
    (h : s₁.scheduler.currentOnCore c = some t) : s₂.scheduler.currentOnCore c = some t := by
  have e := current_eq_pair t c hL hT
  rw [h] at e
  exact beq_iff_eq.mp (e.symm.trans (beq_self_eq_true _))

/-- **The object a visible slot holds**, read in two runs: the same kind, with
the same projection, or none in both. -/
theorem lowEquivalent_smp.slotCases {s₁ s₂ : SystemState} {k : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hk : objectObservable ctx observer k = true) :
    (s₁.objects[k]? = none ∧ s₂.objects[k]? = none) ∨
      ∃ o₁ o₂, s₁.objects[k]? = some o₁ ∧ s₂.objects[k]? = some o₂ ∧
        o₁.objectType = o₂.objectType ∧
        projectKernelObject ctx observer o₁ = projectKernelObject ctx observer o₂ := by
  have e := hL.slot hk
  cases h₁ : s₁.objects[k]? with
  | none =>
    cases h₂ : s₂.objects[k]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some _ => rw [h₁, h₂] at e; cases e
  | some o₁ =>
    cases h₂ : s₂.objects[k]? with
    | none => rw [h₁, h₂] at e; cases e
    | some o₂ =>
      rw [h₁, h₂] at e
      have e' := Option.some.inj e
      refine .inr ⟨o₁, o₂, rfl, rfl, ?_, e'⟩
      have hT := congrArg KernelObject.objectType e'
      rwa [projectKernelObject_objectType, projectKernelObject_objectType] at hT

/-- A visible slot holds the same untyped in both runs: nothing of it is
redacted. -/
theorem lowEquivalent_smp.getUntyped? {s₁ s₂ : SystemState} {k : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hk : objectObservable ctx observer k = true) :
    s₁.getUntyped? k = s₂.getUntyped? k := by
  unfold SystemState.getUntyped?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp_all [KernelObject.objectType, projectKernelObject]

/-- A visible slot holds the same frame in both runs. -/
theorem lowEquivalent_smp.getFrame? {s₁ s₂ : SystemState} {k : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hk : objectObservable ctx observer k = true) :
    s₁.getFrame? k = s₂.getFrame? k := by
  unfold SystemState.getFrame?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp_all [KernelObject.objectType, projectKernelObject]

/-- A write of the same words to the registers of the same thread in two runs
keeps two threads projecting the same. -/
theorem projectTcb_registers_pair {a b : TCB} (g : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (h : projectKernelObject ctx observer (.tcb a) = projectKernelObject ctx observer (.tcb b)) :
    projectKernelObject ctx observer (.tcb { a with registerContext := g a.registerContext }) =
      projectKernelObject ctx observer (.tcb { b with registerContext := g b.registerContext }) := by
  simp only [projectKernelObject, KernelObject.tcb.injEq] at h ⊢
  have e := congrArg (fun t : TCB => { t with registerContext := g t.registerContext }) h
  exact e

end VisibleCaller

end SeLe4n.Kernel
