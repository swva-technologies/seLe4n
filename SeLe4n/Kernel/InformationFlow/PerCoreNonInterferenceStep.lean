-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.TimeoutTickNonInterference

/-!
# The per-core non-interference step relation

WS-ZA ZA6.30, with the timer entry's tick WS-SX SX69.1.  The per-core step
relation names every single-core step the per-core theorems lift and every
per-core scheduler step proven invisible: the tick is the one the timer entry
runs (`timerTickTimeoutOnCore`, `TimeoutTickNonInterference`), the others are
`PerCoreSchedulerNonInterference`'s.  It sits above both, so a step's theorem
can draw on any IPC leg's.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId)

/-! ## The per-core step relation and its coverage

`PerCoreNonInterferenceStep` is the per-core relation: every single-core step
the per-core theorems lift (`NonInterferenceStep` under the boot-core
confinement and the store's table invariants), and every per-core scheduler
step proven invisible in the two modules below it.  Its soundness is one theorem.  The coverage taxonomy
(`PerCoreOperation`) is `KernelOperation` with the per-core scheduler steps
beside it, and its count is re-anchored over the whole of it. -/

section Coverage

/-- **The per-core scheduler steps** proven invisible below this module. -/
inductive PerCoreSchedulerOperation where
  | tick
  | replenishmentDrain
  | budgetExhaust
  | yieldCharge
  | yieldStep
  | activateHiddenYielder
  | activateObservableYielder
  | schedContextYieldTo
  | rescheduleSgi
  | rescheduleStep
  | rescheduleEntry
  | secondaryEntry
  | residencySettle
  | residencyDefer
  | interruptEntry
  | domainSwitch
  deriving DecidableEq

/-- Every per-core scheduler step, once. -/
noncomputable def PerCoreSchedulerOperation.all : List PerCoreSchedulerOperation :=
  [.tick, .replenishmentDrain, .budgetExhaust, .yieldCharge, .yieldStep,
    .activateHiddenYielder, .activateObservableYielder, .schedContextYieldTo, .rescheduleSgi,
    .rescheduleStep, .rescheduleEntry, .secondaryEntry, .residencySettle, .residencyDefer,
    .interruptEntry, .domainSwitch]

theorem PerCoreSchedulerOperation.mem_all (op : PerCoreSchedulerOperation) :
    op ∈ PerCoreSchedulerOperation.all := by
  cases op <;> simp [PerCoreSchedulerOperation.all]

/-- **The per-core operation taxonomy**: the single-core operations, lifted,
and the per-core scheduler steps. -/
inductive PerCoreOperation where
  | kernel (op : KernelOperation)
  | scheduler (op : PerCoreSchedulerOperation)

-- Proof-only, as `KernelOperation`'s equality is (WS-KI KI2).
deriving noncomputable instance DecidableEq for PerCoreOperation

noncomputable def PerCoreOperation.all : List PerCoreOperation :=
  KernelOperation.all.map .kernel ++ PerCoreSchedulerOperation.all.map .scheduler

theorem PerCoreOperation.mem_all (op : PerCoreOperation) : op ∈ PerCoreOperation.all := by
  cases op with
  | kernel op => exact List.mem_append_left _ (List.mem_map_of_mem (KernelOperation.mem_all op))
  | scheduler op =>
    exact List.mem_append_right _ (List.mem_map_of_mem (PerCoreSchedulerOperation.mem_all op))

/-- The theorem that covers each per-core scheduler step.  The secondary core's
entry is covered by the reschedule entry's theorem through
`secondaryKernelMain_commits`, which proves it commits the same state; the
observable yielder's activation and the domain switch by two-state theorems. -/
noncomputable def perCoreSchedulerNiTheorem : PerCoreSchedulerOperation → String
  | .tick                      => niName! timerTickTimeoutOnCore_lowEquivalent
  | .replenishmentDrain        => niName! processReplenishmentsDueOnCore_lowEquivalent
  | .budgetExhaust             => niName! budgetExhaustOnCore_lowEquivalent
  | .yieldCharge               => niName! yieldChargeOnCore_lowEquivalent
  | .yieldStep                 => niName! yieldOnCore_lowEquivalent
  | .activateHiddenYielder     => niName! activateThreadOnCore_lowEquivalent
  | .activateObservableYielder => niName! activateThreadOnCore_lowEquivalent_pair
  | .schedContextYieldTo       => niName! schedContextYieldToOnCore_lowEquivalent
  | .rescheduleSgi             => niName! handleRescheduleSgiOnCore_lowEquivalent
  | .rescheduleStep            => niName! perCoreRescheduleStep_lowEquivalent
  | .rescheduleEntry           => niName! perCoreRescheduleEntryState_lowEquivalent
  | .secondaryEntry            => niName! secondaryKernelMain_commits
  | .residencySettle           => niName! settleResidencyOnCore_lowEquivalent
  | .residencyDefer            => niName! deferResidentElsewhere_lowEquivalent
  | .interruptEntry            => niName! interruptEntryState_lowEquivalent
  | .domainSwitch              => niName! switchDomainOnCore_lowEquivalent_pair

/-- The theorem that covers each per-core operation. -/
noncomputable def perCoreOperationNiTheorem : PerCoreOperation → String
  | .kernel op => kernelOperationPerCoreNiTheorem op
  | .scheduler op => perCoreSchedulerNiTheorem op

/-- **Forty-three distinct per-core theorem names**: the twenty-seven single-core
operations' lifts and the sixteen per-core scheduler steps, counted over the
enumeration (`PerCoreOperation.mem_all` ties it to the type). -/
theorem niStepCoverage_perCore_count :
    (PerCoreOperation.all.map perCoreOperationNiTheorem).eraseDups.length = 43 := by
  decide

/-- The per-core theorem names are pairwise distinct. -/
theorem perCoreOperationNiTheorem_injective :
    ∀ op₁ op₂ : PerCoreOperation,
      perCoreOperationNiTheorem op₁ = perCoreOperationNiTheorem op₂ → op₁ = op₂ := by
  intro op₁ op₂ hEq
  cases op₁ with
  | kernel a =>
    cases op₂ with
    | kernel b => exact congrArg _ (niStepCoverage_perCore_injective a b hEq)
    | scheduler b => cases a <;> cases b <;> simp [perCoreOperationNiTheorem,
        kernelOperationPerCoreNiTheorem, perCoreSchedulerNiTheorem] at hEq
  | scheduler a =>
    cases op₂ with
    | kernel b => cases a <;> cases b <;> simp [perCoreOperationNiTheorem,
        kernelOperationPerCoreNiTheorem, perCoreSchedulerNiTheorem] at hEq
    | scheduler b => cases a <;> cases b <;> (first | rfl | simp [perCoreOperationNiTheorem,
        perCoreSchedulerNiTheorem] at hEq)

/-- **The per-core non-interference step relation**: a single-core step the
per-core theorems lift, confined to the boot core's slots, or one of the
per-core scheduler steps, each under the hypotheses its theorem takes. -/
inductive PerCoreNonInterferenceStep (ctx : LabelingContext) (observer : IfObserver) :
    SystemState → SystemState → Prop where
  | kernel {st st' : SystemState} (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
      (hBind : bindingLabelsEqual ctx st)
      (hStep : NonInterferenceStep ctx observer st st')
      (hConfined : observableSlotsConfinedToCore st st' bootCoreId) :
      PerCoreNonInterferenceStep ctx observer st st'
  | tick {st : SystemState} (c : CoreId) (h : timeoutTickHidden ctx observer st c) :
      PerCoreNonInterferenceStep ctx observer st (timerTickTimeoutOnCore ctx st c)
  | replenishmentDrain {st : SystemState} (c : CoreId) (now : UInt64) (hInv : st.objects.invExt)
      (hRef : st.releaseQueueRefined) (hRH : releaseHiddenOn ctx observer st c) :
      PerCoreNonInterferenceStep ctx observer st (processReplenishmentsDueOnCore st c now)
  | budgetExhaust {st : SystemState} (c : CoreId) (tid : SeLe4n.ThreadId)
      (k : SeLe4n.Priority × SeLe4n.DomainId) (scId : SchedContextId)
      (sc : SchedContext) (hSc : st.getSchedContext? scId = some sc) (ticks : UInt64)
      (hT : threadHidden ctx observer tid) (hS : objectObservable ctx observer scId.toObjId = false)
      (hInv : st.objects.invExt) :
      PerCoreNonInterferenceStep ctx observer st (budgetExhaustOnCore st c tid k scId sc hSc ticks)
  | yieldCharge {st st' : SystemState} (c : CoreId) (tid : SeLe4n.ThreadId)
      (h : yieldChargeOnCore st c tid = .ok st') (hT : threadHidden ctx observer tid)
      (hS : ∀ tcb scId, st.getTcb? tid = some tcb → tcb.schedContextBinding.scId? = some scId →
        objectObservable ctx observer scId.toObjId = false)
      (hInv : st.objects.invExt) : PerCoreNonInterferenceStep ctx observer st st'
  | yieldStep {st st' : SystemState} (c : CoreId) (h : yieldOnCore st c = .ok st')
      (hH : yieldHidden ctx observer st c) : PerCoreNonInterferenceStep ctx observer st st'
  | activateHiddenYielder {st : SystemState} (c : CoreId) (hInv : st.objects.invExt)
      (hX : activationContextHidden ctx observer st c) (hCur : currentHiddenOn ctx observer st c)
      (hYL : yieldLinksLabelled ctx st) (hCoh : threadObjectsCoherent ctx) :
      PerCoreNonInterferenceStep ctx observer st (activateThreadOnCore st c)
  | schedContextYieldTo {st st' : SystemState} (s : SeLe4n.SchedContextId) (c : CoreId)
      (h : SchedContextOps.schedContextYieldToOnCore s c st = .ok st')
      (hH : yieldToHidden ctx observer st c s) (hYL : yieldLinksLabelled ctx st)
      (hAgree : st.yieldLinksAgree) (hCoh : threadObjectsCoherent ctx) :
      PerCoreNonInterferenceStep ctx observer st st'
  | rescheduleSgi {st st' : SystemState} (c : CoreId) (h : schedulingPointHidden ctx observer st c)
      (hStep : handleRescheduleSgiOnCore st c = .ok st') : PerCoreNonInterferenceStep ctx observer st st'
  | rescheduleStep {st : SystemState} (coreId : UInt64)
      (h : ∀ hc : coreId.toNat < Concurrency.numCores,
        schedulingPointHidden ctx observer st ⟨coreId.toNat, hc⟩) :
      PerCoreNonInterferenceStep ctx observer st (perCoreRescheduleStep st coreId)
  | rescheduleEntry {st : SystemState} (c : CoreId) (coreId : UInt64)
      (frame : Option Architecture.InFlightContext)
      (h : rescheduleEntryHidden ctx observer st c coreId frame) :
      PerCoreNonInterferenceStep ctx observer st (perCoreRescheduleEntryState st c coreId frame)
  | residencySettle {st : SystemState} (c : CoreId) (h : schedulingPointHidden ctx observer st c)
      (hRes : residentObjectHiddenOn ctx observer
        (CoreDispatch.deferResidentElsewhere (CoreDispatch.dispatchVacatedCore st c) c) c) :
      PerCoreNonInterferenceStep ctx observer st (CoreDispatch.settleResidencyOnCore st c)
  | residencyDefer {st : SystemState} (c : CoreId) (hInv : st.objects.invExt)
      (hCur : currentHiddenOn ctx observer st c)
      (hIdle : threadObservable ctx observer (Kernel.idleThreadId c) = false)
      (hCoh : threadObjectsCoherent ctx) :
      PerCoreNonInterferenceStep ctx observer st (CoreDispatch.deferResidentElsewhere st c)
  | interruptEntry {st : SystemState} (c : CoreId) (coreId intId : UInt64)
      (frame : Option Architecture.InFlightContext)
      (h : interruptEntryHidden ctx observer st c coreId intId frame) :
      PerCoreNonInterferenceStep ctx observer st (interruptEntryState st c coreId intId frame)

/-- **The per-core relation is sound**: every step of it is invisible on every
core. -/
theorem perCoreNonInterferenceStep_sound {ctx : LabelingContext} {observer : IfObserver}
    {st st' : SystemState} (h : PerCoreNonInterferenceStep ctx observer st st') :
    lowEquivalent_smp ctx observer st' st := by
  cases h with
  | kernel hObjInv hIdx hBind hStep hConfined =>
    exact nonInterference_perCore ctx observer _ _ hObjInv hIdx hBind hStep hConfined
  | tick c h => exact timerTickTimeoutOnCore_lowEquivalent _ c h
  | replenishmentDrain c now hInv hRef hRH =>
    exact processReplenishmentsDueOnCore_lowEquivalent _ c now hInv hRef hRH
  | budgetExhaust c tid k scId sc hSc ticks hT hS hInv =>
    exact budgetExhaustOnCore_lowEquivalent _ c tid k scId sc hSc ticks hT hS hInv
  | yieldCharge c tid h hT hS hInv => exact (yieldChargeOnCore_lowEquivalent h hT hS hInv).1
  | yieldStep c h hH => exact yieldOnCore_lowEquivalent h hH
  | activateHiddenYielder c hInv hX hCur hYL hCoh =>
    exact activateThreadOnCore_lowEquivalent _ c hInv hX hCur hYL hCoh
  | schedContextYieldTo s c h hH hYL hAgree hCoh =>
    exact schedContextYieldToOnCore_lowEquivalent h hH hYL hAgree hCoh
  | rescheduleSgi c h hStep => exact handleRescheduleSgiOnCore_lowEquivalent _ _ c h hStep
  | rescheduleStep coreId h => exact perCoreRescheduleStep_lowEquivalent _ coreId h
  | rescheduleEntry c coreId frame h => exact perCoreRescheduleEntryState_lowEquivalent _ c coreId frame h
  | residencySettle c h hRes => exact settleResidencyOnCore_lowEquivalent _ c h hRes
  | residencyDefer c hInv hCur hIdle hCoh =>
    exact deferResidentElsewhere_lowEquivalent _ c hInv hCur hIdle hCoh
  | interruptEntry c coreId intId frame h => exact interruptEntryState_lowEquivalent _ c coreId intId frame h

/-- **The secondary core's entry is the reschedule entry's constructor**: the
state it commits is `perCoreRescheduleEntryState` (`secondaryKernelMain_commits`),
so the `rescheduleEntry` step covers it. -/
theorem secondaryKernelMain_covered {ctx : LabelingContext} {observer : IfObserver}
    (st : SystemState) (c : CoreId) (coreId : UInt64) (frame : Option Architecture.InFlightContext)
    (h : rescheduleEntryHidden ctx observer st c coreId frame) :
    PerCoreNonInterferenceStep ctx observer st (perCoreRescheduleEntryState st c coreId frame) :=
  .rescheduleEntry c coreId frame h

/-- **A paired step of two runs**: each run takes a step the observer sees
nothing of, or both switch core `c`'s domain.  The switch changes what every
observer sees (the active domain, its slice and its place in the schedule), so
no one-sided theorem covers it; both runs compute the same change from slots
that every observer sees. -/
inductive ComposedNonInterferenceStep (ctx : LabelingContext) (observer : IfObserver)
    (s₁ s₂ s₁' s₂' : SystemState) : Prop where
  | projectionPreserving
      (hStep₁ : PerCoreNonInterferenceStep ctx observer s₁ s₁')
      (hStep₂ : PerCoreNonInterferenceStep ctx observer s₂ s₂') :
      ComposedNonInterferenceStep ctx observer s₁ s₂ s₁' s₂'
  | switchDomain (c : CoreId)
      (hInv₁ : s₁.objects.invExt) (hInv₂ : s₂.objects.invExt)
      (hCur₁ : currentHiddenOn ctx observer s₁ c) (hCur₂ : currentHiddenOn ctx observer s₂ c)
      (hCurObj₁ : currentObjectHiddenOn ctx observer s₁ c)
      (hCurObj₂ : currentObjectHiddenOn ctx observer s₂ c)
      (hStep₁ : switchDomainOnCore s₁ c = .ok s₁') (hStep₂ : switchDomainOnCore s₂ c = .ok s₂') :
      ComposedNonInterferenceStep ctx observer s₁ s₂ s₁' s₂'

/-- **A paired step keeps two indistinguishable runs so on every core**, the
domain switch included. -/
theorem composedNI_withSwitchDomain {ctx : LabelingContext} {observer : IfObserver}
    {s₁ s₂ s₁' s₂' : SystemState} (hLow : lowEquivalent_smp ctx observer s₁ s₂)
    (hStep : ComposedNonInterferenceStep ctx observer s₁ s₂ s₁' s₂') :
    lowEquivalent_smp ctx observer s₁' s₂' := by
  cases hStep with
  | projectionPreserving h₁ h₂ =>
    exact fun c => ((perCoreNonInterferenceStep_sound h₁) c).trans
      ((hLow c).trans ((perCoreNonInterferenceStep_sound h₂) c).symm)
  | switchDomain c hInv₁ hInv₂ hCur₁ hCur₂ hO₁ hO₂ h₁ h₂ =>
    exact switchDomainOnCore_lowEquivalent_pair hLow hInv₁ hInv₂ hCur₁ hCur₂ hO₁ hO₂ h₁ h₂

/-- A run of paired steps. -/
inductive ComposedNonInterferenceTrace (ctx : LabelingContext) (observer : IfObserver) :
    SystemState → SystemState → SystemState → SystemState → Prop where
  | nil (s₁ s₂ : SystemState) : ComposedNonInterferenceTrace ctx observer s₁ s₂ s₁ s₂
  | cons {s₁ s₂ m₁ m₂ s₁' s₂' : SystemState}
      (hStep : ComposedNonInterferenceStep ctx observer s₁ s₂ m₁ m₂)
      (hTail : ComposedNonInterferenceTrace ctx observer m₁ m₂ s₁' s₂') :
      ComposedNonInterferenceTrace ctx observer s₁ s₂ s₁' s₂'

/-- **Two runs of any length stay indistinguishable on every core**, across
kernel steps, scheduler steps and domain switches. -/
theorem composedNI_trace {ctx : LabelingContext} {observer : IfObserver}
    {s₁ s₂ s₁' s₂' : SystemState} (hLow : lowEquivalent_smp ctx observer s₁ s₂)
    (hTrace : ComposedNonInterferenceTrace ctx observer s₁ s₂ s₁' s₂') :
    lowEquivalent_smp ctx observer s₁' s₂' := by
  induction hTrace with
  | nil => exact hLow
  | cons hStep _ ih => exact ih (composedNI_withSwitchDomain hLow hStep)

end Coverage

end SeLe4n.Kernel
