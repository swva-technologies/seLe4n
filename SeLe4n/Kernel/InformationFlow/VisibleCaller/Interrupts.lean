-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.CNodeWrites
import SeLe4n.Kernel.Capability.IrqControl
import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference

/-!
# The interrupt calls, for a caller the observer sees

`IRQHandler_Ack` and `IRQControl_Get`.  A line is named by its interrupt node,
so the line is one the observer sees where the node is.  How many lines the
board has is the machine's, the same in every run (`hBoard`).

`IRQHandler_SetNotification` and `IRQHandler_Clear` empty the node's slot, and
that delete may finalise a notification, so they belong with the deletes.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section Interrupts

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **`IRQHandler_Ack` tells a visible caller nothing outside the view.** -/
theorem irqHandlerAck_answersAlike {line : Nat} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hBoard : s₁.machine.interruptLineCount = s₂.machine.interruptLineCount) :
    answersAlike ctx observer (stateOf (Architecture.irqHandlerAck line s₁))
      (stateOf (Architecture.irqHandlerAck line s₂)) := by
  unfold Architecture.irqHandlerAck Architecture.deviceInterruptLine
  rw [hBoard]
  split
  · exact lowEquivalent_smp_trans (setInterruptLineMask_lowEquivalent s₁ line false)
      (lowEquivalent_smp_trans hL
        (lowEquivalent_smp_symm (setInterruptLineMask_lowEquivalent s₂ line false)))
  · exact rfl

/-- Whether a visible line is issued. -/
theorem irqSignalLines_pair {s₁ s₂ : SystemState} {line : Nat}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hV : objectObservable ctx observer (irqNodeId line) = true) :
    s₁.irqSignalLines.mem line = s₂.irqSignalLines.mem line := by
  have e := congrFun (congrArg ObservableState.irqSignalLines (hL Concurrency.bootCoreId))
    (SeLe4n.Irq.ofNat line)
  have e' : (objectObservable ctx observer (irqNodeId line) && s₁.irqSignalLines.mem line) =
      (objectObservable ctx observer (irqNodeId line) && s₂.irqSignalLines.mem line) := e
  simpa [hV] using e'

/-- The view of a state whose line `line` was issued: the line's state alone
moves. -/
theorem setIrqLineSignal_view (st : SystemState) (line : Nat) (b : Bool) (c : CoreId) :
    projectStateOnCore ctx observer (Architecture.setIrqLineSignal st line b) c =
      { projectStateOnCore ctx observer st c with
        irqSignalLines := projectIrqSignalLines ctx observer
          (Architecture.setIrqLineSignal st line b) } := rfl

/-- **One line issued in two runs.** -/
theorem setIrqLineSignal_lowEquivalent_pair {s₁ s₂ : SystemState} (line : Nat) (b : Bool)
    (hl : line < InterruptLineSet.capacity)
    (hL : lowEquivalent_smp ctx observer s₁ s₂) :
    lowEquivalent_smp ctx observer (Architecture.setIrqLineSignal s₁ line b)
      (Architecture.setIrqLineSignal s₂ line b) := by
  intro c
  have e : projectIrqSignalLines ctx observer (Architecture.setIrqLineSignal s₁ line b) =
      projectIrqSignalLines ctx observer (Architecture.setIrqLineSignal s₂ line b) := by
    funext i
    have e := congrFun (congrArg ObservableState.irqSignalLines (hL c)) i
    have e' : (objectObservable ctx observer (irqNodeId i.toNat) && s₁.irqSignalLines.mem i.toNat) =
      (objectObservable ctx observer (irqNodeId i.toNat) && s₂.irqSignalLines.mem i.toNat) := e
    unfold projectIrqSignalLines
    by_cases h : i.toNat = line
    · rw [h, Architecture.setIrqLineSignal_mem _ _ hl, Architecture.setIrqLineSignal_mem _ _ hl]
    · have q : ∀ st : SystemState,
          (Architecture.setIrqLineSignal st line b).irqSignalLines.mem i.toNat =
            st.irqSignalLines.mem i.toNat := fun st => by
        unfold SystemState.irqSignalLines
        rw [Architecture.setIrqLineSignal_cdt]
        exact InterruptLineSet.mem_set_ne _ _ h
      rw [q, q]; exact e'
  show projectStateOnCore ctx observer _ c = projectStateOnCore ctx observer _ c
  rw [setIrqLineSignal_view, setIrqLineSignal_view, e, show _ = _ from hL c]

/-- **What an empty-slot check answers** of a visible CNode's shown slot. -/
theorem cspaceDstRefusalAt_pair {dst : CSpaceAddr} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hD : objectObservable ctx observer dst.cnode = true)
    (h₁ : slotShown ctx observer s₁ dst) (h₂ : slotShown ctx observer s₂ dst) :
    cspaceDstRefusalAt dst.cnode dst.slot s₁ = cspaceDstRefusalAt dst.cnode dst.slot s₂ := by
  have hS := hL.lookupSlotCap hD h₁ h₂
  unfold cspaceDstRefusalAt
  rcases hL.cnodeCases hD with ⟨e₁, e₂⟩ | ⟨x, y, e₁, e₂, hR, -⟩
  · rw [e₁, e₂]
  · rw [lookupSlotCap_eq_getCNode?, lookupSlotCap_eq_getCNode?, e₁, e₂] at hS
    have hS' : x.lookup dst.slot = y.lookup dst.slot := hS
    have hA : x.slotAddressable dst.slot = y.slotAddressable dst.slot := by
      unfold CNode.slotAddressable CNode.slotCount; rw [hR]
    simp only [e₁, e₂, hA, hS']

/-- **The line checks of `IRQControl_Get`** on a line the observer sees. -/
theorem irqControlLineRefusal_pair {line : Nat} {s₁ s₂ : SystemState}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hBoard : s₁.machine.interruptLineCount = s₂.machine.interruptLineCount)
    (hV : objectObservable ctx observer (irqNodeId line) = true) :
    irqControlLineRefusal s₁ line = irqControlLineRefusal s₂ line := by
  have hC : (s₁.getCNode? (irqNodeId line)).isNone = (s₂.getCNode? (irqNodeId line)).isNone := by
    rcases hL.cnodeCases hV with ⟨e₁, e₂⟩ | ⟨_, _, e₁, e₂, -, -⟩ <;> rw [e₁, e₂] <;> rfl
  unfold irqControlLineRefusal irqControlMaxLine Architecture.deviceInterruptLine
  rw [hBoard, hC, irqSignalLines_pair hL hV]

/-- A line the checks pass is one the model names. -/
theorem irqControlLineRefusal_none_lt {line : Nat} {st : SystemState}
    (h : irqControlLineRefusal st line = none) : line < InterruptLineSet.capacity := by
  unfold irqControlLineRefusal at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hd
      simp only [Architecture.deviceInterruptLine, Architecture.deviceInterruptLineUnder,
        Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact hd.2

/-- **`IRQControl_Get` tells a visible caller nothing outside the view**, where
the slot it fills holds nothing the view hides and the line is one the
observer sees. -/
theorem irqControlGet_answersAlike {control dst : CSpaceAddr} {line : Nat} {s₁ s₂ : SystemState}
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hBoard : s₁.machine.interruptLineCount = s₂.machine.interruptLineCount)
    (hV : objectObservable ctx observer (irqNodeId line) = true)
    (hD : objectObservable ctx observer dst.cnode = true)
    (hD₁ : slotShown ctx observer s₁ dst) (hD₂ : slotShown ctx observer s₂ dst) :
    answersAlike ctx observer (stateOf (irqControlGet control dst line s₁))
      (stateOf (irqControlGet control dst line s₂)) := by
  unfold irqControlGet
  rw [irqControlLineRefusal_pair hL hBoard hV, cspaceDstRefusalAt_pair hL hD hD₁ hD₂]
  cases hR : irqControlLineRefusal s₂ line with
  | some e => exact rfl
  | none =>
    cases hQ : cspaceDstRefusalAt dst.cnode dst.slot s₂ with
    | some e => exact rfl
    | none =>
      have hQ₁ : cspaceDstRefusalAt dst.cnode dst.slot s₁ = none :=
        (cspaceDstRefusalAt_pair hL hD hD₁ hD₂).trans hQ
      have a₁ := cspaceInsertSlot_of_admitted (cspaceDstAdmitted_of_dstRefusalAt
        ((cspaceDstRefusalAt_setIrqLineSignal dst s₁ line true).trans hQ₁))
        (Capability.irqHandlerOf (UInt64.ofNat line))
      have a₂ := cspaceInsertSlot_of_admitted (cspaceDstAdmitted_of_dstRefusalAt
        ((cspaceDstRefusalAt_setIrqLineSignal dst s₂ line true).trans hQ))
        (Capability.irqHandlerOf (UInt64.ofNat line))
      rcases cspaceInsertSlot_pair (cap := Capability.irqHandlerOf (UInt64.ofNat line))
        (s₁ := Architecture.setIrqLineSignal s₁ line true)
        (s₂ := Architecture.setIrqLineSignal s₂ line true) hI₁ hI₂
        (setIrqLineSignal_lowEquivalent_pair line true (irqControlLineRefusal_none_lt hR) hL)
        hD hD₁ hD₂ with ⟨e, i₁, -⟩ | ⟨t₁, t₂, i₁, i₂, j₁, j₂, hT⟩
      · rw [a₁] at i₁; cases i₁
      · rw [a₁] at i₁; rw [a₂] at i₂
        cases i₁; cases i₂
        exact lowEquivalent_smp_trans (cdtAddChild_lowEquivalent _ control dst .mint j₁)
          (lowEquivalent_smp_trans hT
            (lowEquivalent_smp_symm (cdtAddChild_lowEquivalent _ control dst .mint j₂)))

end Interrupts

end SeLe4n.Kernel
