-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API
import SeLe4n.Kernel.InformationFlow.VisibleCaller.Basic

/-!
# The object reads, for a caller the observer sees

`Page_GetAddress`, `Untyped_Describe`, `CNode_SlotOccupied` and
`SchedContext_Consumed` answer words of the object they name into the caller's
registers.  Each answers a visible caller the same from any two states the
observer cannot tell apart, where the object is one the observer sees, which
each arm's flow gate proves (`objectObservable_of_flowsToThread`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section ObjectReads

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **One thread's registers written in two runs by the same function**, which
may read the registers it writes. -/
theorem registersWrite_lowEquivalent_pair {s₁ s₂ : SystemState} (t : SeLe4n.ThreadId)
    (g : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂) :
    lowEquivalent_smp ctx observer
      (s₁.updateTcb t fun x => { x with registerContext := g x.registerContext })
      (s₂.updateTcb t fun x => { x with registerContext := g x.registerContext }) :=
  updateTcb_lowEquivalent_pair t _ hI₁ hI₂ (fun _ _ h => projectTcb_registers_pair g h) hL

/-- **`Page_GetAddress` tells a visible caller nothing outside the view.** -/
theorem pageGetAddressOnCore_answersAlike {f : SeLe4n.ObjId} {c : CoreId}
    {caller : SeLe4n.ThreadId} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hF : objectObservable ctx observer f = true) :
    answersAlike ctx observer (Architecture.pageGetAddressOnCore f c s₁)
      (Architecture.pageGetAddressOnCore f c s₂) := by
  unfold Architecture.pageGetAddressOnCore
  rw [hCur, hL.visibleCaller hCaller hCur, hL.getFrame? hF]
  cases s₂.getFrame? f with
  | none => exact rfl
  | some x => exact registersWrite_lowEquivalent_pair caller (·.withConsumedMsg x.base.word true) hI₁ hI₂ hL

/-- **`Untyped_Describe` tells a visible caller nothing outside the view.** -/
theorem untypedDescribeOnCore_answersAlike {u : SeLe4n.ObjId} {fi : UInt64} {c : CoreId}
    {caller : SeLe4n.ThreadId} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hU : objectObservable ctx observer u = true) :
    answersAlike ctx observer (Lifecycle.ObjectQueries.untypedDescribeOnCore u fi c s₁)
      (Lifecycle.ObjectQueries.untypedDescribeOnCore u fi c s₂) := by
  unfold Lifecycle.ObjectQueries.untypedDescribeOnCore
  rw [hCur, hL.visibleCaller hCaller hCur, hL.getUntyped? hU]
  cases s₂.getUntyped? u with
  | none => exact rfl
  | some x =>
    exact registersWrite_lowEquivalent_pair caller
      (Lifecycle.ObjectQueries.describeReplyFile · x.regionBase.word x.regionSizeWord
        (Lifecycle.ObjectQueries.boolWord x.isDevice) fi true) hI₁ hI₂ hL

/-- **Every capability of a CNode names something the observer sees**, so the
view redacts none of its slots.  A premise of the arms that read a CNode: the
capability-authority invariant gives it, since the target's label flows to the
CNode's wherever a capability may sit. -/
def slotTargetsShown (ctx : LabelingContext) (observer : IfObserver) (cn : CNode) : Prop :=
  ∀ s cap, cn.lookup s = some cap → capTargetObservable ctx observer cap.target = true

/-- Two CNodes that project the same and redact no slot hold the same
capability in every slot. -/
theorem slotTargetsShown.lookup_eq {a b : CNode} (ha : slotTargetsShown ctx observer a)
    (hb : slotTargetsShown ctx observer b)
    (h : projectKernelObject ctx observer (.cnode a) = projectKernelObject ctx observer (.cnode b))
    (s : SeLe4n.Slot) : a.lookup s = b.lookup s := by
  have hF : ∀ cn : CNode, slotTargetsShown ctx observer cn →
      (cn.filterSlots fun _ cap => capTargetObservable ctx observer cap.target).lookup s =
        cn.lookup s := fun cn hcn => by
    have e := congrFun (CNode.slots_filterSlots cn
      fun _ cap => capTargetObservable ctx observer cap.target) s
    show (cn.filterSlots _).slots s = cn.slots s
    rw [e]
    show (cn.lookup s).filter _ = cn.lookup s
    cases hc : cn.lookup s with
    | none => rfl
    | some cap => simp [hcn s cap hc]
  simp only [projectKernelObject, KernelObject.cnode.injEq] at h
  have e := congrArg (CNode.lookup · s) h
  simp only [CNode.lookup_withoutLinks] at e
  rw [hF a ha, hF b hb] at e
  exact e

/-- **`CNode_SlotOccupied` tells a visible caller nothing outside the view**,
where the CNode redacts no slot in either run. -/
theorem cnodeSlotOccupiedOnCore_answersAlike {n : SeLe4n.ObjId} {q : SeLe4n.Slot} {c : CoreId}
    {caller : SeLe4n.ThreadId} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hN : objectObservable ctx observer n = true)
    (hS₁ : ∀ cn, s₁.getCNode? n = some cn → slotTargetsShown ctx observer cn)
    (hS₂ : ∀ cn, s₂.getCNode? n = some cn → slotTargetsShown ctx observer cn) :
    answersAlike ctx observer (Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore n q c s₁)
      (Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore n q c s₂) := by
  unfold Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore
  rw [hCur, hL.visibleCaller hCaller hCur]
  have hOcc : ∀ cn : CNode, CNode.occupiedAt cn.caps q = (cn.lookup q).isSome := fun cn => by
    rw [CNode.occupiedAt_eq]
    show SlotOccupancy.occupied cn.cells q.toNat = (slotArrayGet cn.cells q).isSome
    unfold slotArrayGet SlotOccupancy.occupied
    by_cases h : q.toNat < cn.cells.size <;> simp [Array.getD, h]
  rcases hL.slotCases hN with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · simp only [SystemState.getCNode?, h₁, h₂]; exact rfl
  · cases o₁ <;> cases o₂ <;> simp [KernelObject.objectType] at hT <;>
      simp only [SystemState.getCNode?, h₁, h₂] <;> try exact rfl
    rename_i a b
    have e := slotTargetsShown.lookup_eq (hS₁ a ((SystemState.getCNode?_eq_some_iff _ _ _).mpr h₁))
      (hS₂ b ((SystemState.getCNode?_eq_some_iff _ _ _).mpr h₂)) hP q
    simp only [hOcc, e]
    exact registersWrite_lowEquivalent_pair caller
      (·.withConsumedMsg (Lifecycle.ObjectQueries.boolWord (b.lookup q).isSome) true) hI₁ hI₂ hL

/-- **One context updated in two runs**, by an update that keeps two contexts
projecting the same (`hf`): `updateTcb_lowEquivalent_pair`'s twin. -/
theorem updateSchedContext_lowEquivalent_pair {s₁ s₂ : SystemState} (s : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hf : ∀ a b, projectKernelObject ctx observer (.schedContext a) =
      projectKernelObject ctx observer (.schedContext b) →
      projectKernelObject ctx observer (.schedContext (f a)) =
        projectKernelObject ctx observer (.schedContext (f b)))
    (hL : lowEquivalent_smp ctx observer s₁ s₂) :
    lowEquivalent_smp ctx observer (s₁.updateSchedContext s f) (s₂.updateSchedContext s f) := by
  have hR : ∀ (x : SystemState) c, projectRunnableOnCore ctx observer (x.updateSchedContext s f) c =
      projectRunnableOnCore ctx observer x c := fun x c => by
    rw [SystemState.updateSchedContext_eq_objects_update]; rfl
  refine lowEquivalent_smp_pair_of_storeAndQueueWrite hL
    (storeAndQueueWrite.of_objects (SystemState.updateSchedContext_eq_objects_update _ _ _))
    (storeAndQueueWrite.of_objects (SystemState.updateSchedContext_eq_objects_update _ _ _)) ?_
    (fun c => by rw [hR, hR]; exact hL.runnable c)
  funext k
  have hk := congrFun hL.objects k
  unfold projectObjects SystemState.getObject? at hk ⊢
  split
  · rename_i hO
    simp only [hO, ite_true] at hk
    by_cases e : s.toObjId = k
    · subst e
      have hSelf : ∀ x : SystemState, x.objects.invExt →
          (x.updateSchedContext s f).objects[s.toObjId]? =
            match x.objects[s.toObjId]? with
            | some (.schedContext sc) => some (.schedContext (f sc))
            | o => o := fun x hI => by
        cases h : x.getSchedContext? s with
        | some sc =>
          rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mp h]
          exact (SystemState.getSchedContext?_eq_some_iff _ _ _).mp
            (by rw [SystemState.updateSchedContext_getSchedContext?_self _ _ _ hI, h]; rfl)
        | none =>
          rw [SystemState.updateSchedContext_eq_self_of_none h]
          split
          · rename_i sc hsc
            rw [(SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hsc] at h; cases h
          · rfl
      rw [hSelf _ hI₁, hSelf _ hI₂]
      rcases hL.slotCases hO with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂]
        cases o₁ <;> cases o₂ <;> simp [KernelObject.objectType] at hT <;>
          first | exact congrArg some (hf _ _ hP) | exact congrArg some hP
    · rw [SystemState.updateSchedContext_objects_ne _ _ _ _ e hI₁,
        SystemState.updateSchedContext_objects_ne _ _ _ _ e hI₂]
      exact hk
  · rfl

/-- **`setConsumed` in two runs** of the same context and thread, the context
one the observer sees: the word written is the same. -/
theorem setConsumed_lowEquivalent_pair {s : SeLe4n.SchedContextId} {t : SeLe4n.ThreadId}
    {b : Bool} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer s.toObjId = true) :
    lowEquivalent_smp ctx observer (setConsumed s₁ s t b) (setConsumed s₂ s t b) := by
  unfold setConsumed
  rcases hL.slotCases hS with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · simp only [SystemState.getSchedContext?, h₁, h₂]; exact hL
  · cases o₁ <;> cases o₂ <;> simp [KernelObject.objectType] at hT <;>
      simp only [SystemState.getSchedContext?, h₁, h₂] <;> try exact hL
    rename_i x y
    have hW : x.consumed = y.consumed := by
      simp only [projectKernelObject, KernelObject.schedContext.injEq] at hP
      have e := congrArg SchedContext.consumed hP
      exact e
    rw [hW]
    refine registersWrite_lowEquivalent_pair t (·.withConsumedMsg y.consumed b)
      (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI₁)
      (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI₂)
      (updateSchedContext_lowEquivalent_pair s _ hI₁ hI₂ (fun a b h => ?_) hL)
    simp only [projectKernelObject, KernelObject.schedContext.injEq] at h ⊢
    have e := congrArg SchedContext.updateConsumed h
    exact e

/-- **`SchedContext_Consumed` tells a visible caller nothing outside the
view**: the consumed time is a shown word of a visible context. -/
theorem schedContextConsumedOnCore_answersAlike {s : SeLe4n.SchedContextId} {c : CoreId}
    {caller : SeLe4n.ThreadId} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hS : objectObservable ctx observer s.toObjId = true) :
    answersAlike ctx observer (schedContextConsumedOnCore s c s₁)
      (schedContextConsumedOnCore s c s₂) := by
  unfold schedContextConsumedOnCore
  rw [hCur, hL.visibleCaller hCaller hCur]
  have hC : lowEquivalent_smp ctx observer (setConsumed s₁ s caller true)
      (setConsumed s₂ s caller true) := setConsumed_lowEquivalent_pair hI₁ hI₂ hL hS
  rcases hL.slotCases hS with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · simp only [SystemState.getSchedContext?, h₁, h₂]; exact rfl
  · cases o₁ <;> cases o₂ <;> simp [KernelObject.objectType] at hT <;>
      simp only [SystemState.getSchedContext?, h₁, h₂] <;> first | exact rfl | exact hC

end ObjectReads

end SeLe4n.Kernel
