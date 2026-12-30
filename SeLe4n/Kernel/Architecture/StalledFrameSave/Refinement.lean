-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.StalledFrameSave.Impl

/-!
# The stalled core's save: the compiled form is the specified one (WS-SX SX74.1)

`saveStalledFrames_eq_impl` joins `StalledFrameSave.Impl` to
`StalledFrameSave.Spec`, so the compiled syscall entry runs the specified
stage.
-/

namespace SeLe4n.Kernel.Architecture.StalledFrameSave

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- The code-read test is the specified one. -/
theorem currentElsewhereOver_eq (st : SystemState) (d : CoreId) (t : SeLe4n.ThreadId)
    (cores : List CoreId) :
    currentElsewhereOver st d t cores =
      cores.any fun c => decide (c ≠ d) && st.scheduler.currentOnCore c == some t := by
  induction cores with
  | nil => rfl
  | cons c cs ih =>
    simp only [currentElsewhereOver, List.any_cons, ih]
    congr 1
    rw [currentOnCore_beq_some]
    unfold runsOnCoreCode
    by_cases h : c = d <;> simp [h]

theorem vacateStalledCoreImpl_eq (st : SystemState) (d : CoreId) (t : SeLe4n.ThreadId) :
    vacateStalledCoreImpl st d t = vacateStalledCore st d t := by
  unfold vacateStalledCoreImpl vacateStalledCore vacatedScheduler; rfl

theorem stalledIntoTcb_eq (ic : InFlightContext) (kind : UInt64) :
    stalledIntoTcb ic kind = fun tcb =>
      { tcb with registerContext := stalledContext ic.snapshot kind } := by
  funext tcb
  simp only [stalledIntoTcb, InFlightContext.snapshotInto_eq, stalledContext]

theorem saveHeldImpl_eq (st : SystemState) (d : CoreId) (ic : InFlightContext)
    (kind : UInt64) (t : SeLe4n.ThreadId) (isCur : Bool)
    (hCur : isCur = true ↔ st.scheduler.currentOnCore d = some t) :
    saveHeldImpl st d ic kind t isCur =
      if t = idleThreadId d then st
      else if (Concurrency.allCores.any fun c =>
          decide (c ≠ d) && st.scheduler.currentOnCore c == some t) then st
      else
        match st.getTcb? t with
        | none => st
        | some _ =>
          let st1 := if st.scheduler.currentOnCore d = some t then vacateStalledCore st d t
            else st
          let st2 := if kind = 3 then st1 else st1.updateTcb t fun tcb =>
            { tcb with registerContext := stalledContext ic.snapshot kind }
          { st2 with machine := st2.machine.setResidentOnCore d none } := by
  unfold saveHeldImpl
  rw [currentElsewhereOver_eq, stalledIntoTcb_eq]
  have hIf : (if isCur = true then vacateStalledCoreImpl st d t else st) =
      (if st.scheduler.currentOnCore d = some t then vacateStalledCore st d t else st) := by
    by_cases h : isCur = true
    · rw [ite_eq_left h, ite_eq_left (hCur.mp h), vacateStalledCoreImpl_eq]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hCur.mpr h'))]
  rw [hIf]
  rfl

theorem saveStalledFrameImpl_eq (st : SystemState) (e d : CoreId) (ic : InFlightContext)
    (kind : UInt64) :
    saveStalledFrameImpl st e d ic kind = saveStalledFrame st e d ic.snapshot kind := by
  unfold saveStalledFrameImpl saveStalledFrame
  rw [trapFromEl0_snapshot]
  by_cases h0 : d = e ∨ kind = 0 ∨ 3 < kind
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases hE : ic.fromEl0 = true
  · rw [ite_eq_right (by simp [hE]), ite_eq_right (by simp [hE])]
    unfold stallHolderOf?
    cases hC : st.scheduler.currentOnCore d with
    | some t =>
      dsimp only
      rw [saveHeldImpl_eq st d ic kind t true (by simp [hC])]
      rw [hC]
      rfl
    | none =>
      dsimp only
      cases hR : st.machine.residentOnCore d with
      | none => rfl
      | some t =>
        dsimp only
        rw [saveHeldImpl_eq st d ic kind t false (by simp [hC])]
        rw [hC]
        rfl
  · rw [ite_eq_left (by simp [hE]), ite_eq_left (by simp [hE])]

/-- **The compiled stalled cores' saves are the specified ones.** -/
@[csimp] theorem saveStalledFrames_eq_impl :
    @saveStalledFrames = @saveStalledFramesImpl := by
  have h1 : ∀ st e code f k, saveStalledFrameOfCodeImpl st e code f k =
      saveStalledFrameOfCode st e code f k := by
    intro st e code f k
    cases f with
    | none =>
      unfold saveStalledFrameOfCodeImpl saveStalledFrameOfCode
      cases coreOfCode? code <;> rfl
    | some ic =>
      unfold saveStalledFrameOfCodeImpl saveStalledFrameOfCode coreOfCode?
      dsimp only
      have hSub : code ≠ 0 → (code - 1).toNat = code.toNat - 1 := fun hc => by
        have : code.toNat ≠ 0 := fun e => hc (UInt64.toNat_inj.mp (by simpa using e))
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
        simp
      have hIff : (code ≠ 0 ∧ wordLtNat (code - 1) Concurrency.numCores = true) ↔
          (code ≠ 0 ∧ code.toNat - 1 < Concurrency.numCores) := by
        rw [wordLtNat_iff]
        exact ⟨fun ⟨hc, hl⟩ => ⟨hc, hSub hc ▸ hl⟩, fun ⟨hc, hl⟩ => ⟨hc, (hSub hc).symm ▸ hl⟩⟩
      by_cases h : code ≠ 0 ∧ code.toNat - 1 < Concurrency.numCores
      · rw [dite_eq_left (hIff.mpr h), dite_eq_left h]
        have hD : coreOfCodeWord code (hIff.mpr h) = ⟨code.toNat - 1, h.2⟩ := by
          apply Fin.ext
          show wordToNatSmall (code - 1) = code.toNat - 1
          have := Concurrency.numCores_lt_word32
          rw [wordToNatSmall_eq (by rw [hSub h.1]; omega), hSub h.1]
        rw [hD]
        exact saveStalledFrameImpl_eq _ _ _ _ _
      · rw [dite_eq_right (fun h' => h (hIff.mp h')), dite_eq_right h]
  funext st e code₀ f₀ k₀ code₁ f₁ k₁
  unfold saveStalledFrames saveStalledFramesImpl
  rw [h1, h1]

end SeLe4n.Kernel.Architecture.StalledFrameSave
