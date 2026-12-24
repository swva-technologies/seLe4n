-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations.Selection
import SeLe4n.Kernel.Scheduler.Invariant.PerCore

/-!
# What the end of an empty scheduling point keeps

A scheduling point that selects nothing takes at most one unfunded thread off
the head of its own core's ready queue (`parkUnfundedHeadOnCore`).  This file
states what that step leaves alone: every object off the run-queue links, the
machine, every other core's queue, every current thread, and the per-core
invariants the scheduling points preserve.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId)

/-- The unfunded head is queued on the core. -/
theorem unfundedHeadCodeOnCore_mem {st : SystemState} {c : CoreId}
    (hR : st.runQueueRefinedOnCore c) (hk : ¬ unfundedHeadCodeOnCore st c = 0) :
    (⟨unfundedHeadCodeOnCore st c⟩ : SeLe4n.ThreadId) ∈ st.scheduler.runQueueOnCore c := by
  have hE : unfundedHeadCodeOnCore st c =
      (st.scheduler.runQueueEndsOnCore c).pick (st.scheduler.activeDomainOnCore c) := by
    unfold unfundedHeadCodeOnCore at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · exact absurd rfl hk
    · rename_i h0
      rw [if_neg h0]
      split at hk
      · split at hk
        · exact absurd rfl hk
        · simp_all
      · exact absurd rfl hk
  rw [hE] at hk ⊢
  obtain ⟨t, r, e, hC, -⟩ := (hR.pick_spec _).2 hk
  rw [e]
  exact RunQueue.mem_iff_contains.mpr hC

/-- With a funded or empty head, the step is the flag clear. -/
theorem parkUnfundedHeadOnCore_of_funded {st : SystemState} {c : CoreId}
    (h : unfundedHeadCodeOnCore st c = 0) :
    parkUnfundedHeadOnCore st c = st.clearReschedulePendingOnCore c := by
  unfold parkUnfundedHeadOnCore; simp only [h, if_true]

/-- A property of both outcomes is a property of the step. -/
theorem parkUnfundedHeadOnCore_ind {P : SystemState → Prop} {st : SystemState} {c : CoreId}
    (hClear : P (st.clearReschedulePendingOnCore c))
    (hTake : ∀ t, P ((st.runRemoveOnCore c t).markReschedulePendingOnCore c)) :
    P (parkUnfundedHeadOnCore st c) := by
  rcases parkUnfundedHeadOnCore_cases st c with h | ⟨t, h⟩ <;> rw [h]
  · exact hClear
  · exact hTake t

/-- Only run-queue links move in the store. -/
theorem parkUnfundedHeadOnCore_objectsAgreeOffRunLinks (st : SystemState) (c : CoreId) :
    SystemState.objectsAgreeOffRunLinks (parkUnfundedHeadOnCore st c) st :=
  parkUnfundedHeadOnCore_ind (P := fun s => SystemState.objectsAgreeOffRunLinks s st)
    (.of_objects_eq rfl)
    (fun t => .congr rfl rfl (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks st c t))

theorem parkUnfundedHeadOnCore_objects_invExt (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) : (parkUnfundedHeadOnCore st c).objects.invExt :=
  parkUnfundedHeadOnCore_ind (P := fun s => s.objects.invExt) hInv
    (fun t => SystemState.runRemoveOnCore_objects_invExt st c t hInv)

@[simp] theorem parkUnfundedHeadOnCore_objects_capacity (st : SystemState) (c : CoreId) :
    (parkUnfundedHeadOnCore st c).objects.capacity = st.objects.capacity :=
  parkUnfundedHeadOnCore_ind (P := fun s => s.objects.capacity = st.objects.capacity) rfl
    (fun t => SystemState.runRemoveOnCore_objects_capacity st c t)

/-- Only the store and the scheduler record move. -/
theorem parkUnfundedHeadOnCore_onlyObjectsSchedulerDiffer (st : SystemState) (c : CoreId) :
    SystemState.onlyObjectsSchedulerDiffer (parkUnfundedHeadOnCore st c) st :=
  parkUnfundedHeadOnCore_ind (P := fun s => SystemState.onlyObjectsSchedulerDiffer s st)
    (.withScheduler (.refl _) _)
    (fun t => .withScheduler (SystemState.runRemoveOnCore_onlyObjectsSchedulerDiffer st c t) _)

@[simp] theorem parkUnfundedHeadOnCore_machine (st : SystemState) (c : CoreId) :
    (parkUnfundedHeadOnCore st c).machine = st.machine :=
  parkUnfundedHeadOnCore_ind (P := fun s => s.machine = st.machine) rfl
    (fun t => SystemState.runRemoveOnCore_machine st c t)

@[simp] theorem parkUnfundedHeadOnCore_currentOnCore (st : SystemState) (c c' : CoreId) :
    (parkUnfundedHeadOnCore st c).scheduler.currentOnCore c' = st.scheduler.currentOnCore c' :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.currentOnCore c' = st.scheduler.currentOnCore c')
    (by simp) (fun t => by simp)

theorem parkUnfundedHeadOnCore_runQueueOnCore_ne (st : SystemState) (c c' : CoreId)
    (h : c ≠ c') :
    (parkUnfundedHeadOnCore st c).scheduler.runQueueOnCore c' = st.scheduler.runQueueOnCore c' :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.runQueueOnCore c' = st.scheduler.runQueueOnCore c')
    (by simp) (fun t => by
      simp only [SystemState.markReschedulePendingOnCore_scheduler,
        SchedulerState.markReschedulePendingOnCore_runQueueOnCore,
        SystemState.runRemoveOnCore_runQueueOnCore_ne st c c' t h])

/-- The step's own queue keeps its members or loses one. -/
theorem parkUnfundedHeadOnCore_runQueueOnCore_self (st : SystemState) (c : CoreId) :
    (parkUnfundedHeadOnCore st c).scheduler.runQueueOnCore c = st.scheduler.runQueueOnCore c ∨
      ∃ t, (parkUnfundedHeadOnCore st c).scheduler.runQueueOnCore c =
        (st.scheduler.runQueueOnCore c).remove t := by
  rcases parkUnfundedHeadOnCore_cases st c with h | ⟨t, h⟩ <;> rw [h]
  · exact .inl (by simp)
  · exact .inr ⟨t, by
      rw [SystemState.markReschedulePendingOnCore_scheduler,
        SchedulerState.markReschedulePendingOnCore_runQueueOnCore,
        SystemState.runRemoveOnCore_runQueueOnCore_self]⟩

/-- No queue gains a member. -/
theorem parkUnfundedHeadOnCore_mem_runQueueOnCore (st : SystemState) (c c' : CoreId)
    {y : SeLe4n.ThreadId}
    (hy : y ∈ (parkUnfundedHeadOnCore st c).scheduler.runQueueOnCore c') :
    y ∈ st.scheduler.runQueueOnCore c' := by
  by_cases h : c = c'
  · subst h
    rcases parkUnfundedHeadOnCore_runQueueOnCore_self st c with e | ⟨t, e⟩ <;> rw [e] at hy
    · exact hy
    · exact ((RunQueue.mem_remove _ _ _).mp hy).1
  · rwa [parkUnfundedHeadOnCore_runQueueOnCore_ne st c c' h] at hy

/-- The same over the queue read as a list. -/
theorem parkUnfundedHeadOnCore_mem_toList (st : SystemState) (c c' : CoreId)
    {y : SeLe4n.ThreadId}
    (hy : y ∈ ((parkUnfundedHeadOnCore st c).scheduler.runQueueOnCore c').toList) :
    y ∈ (st.scheduler.runQueueOnCore c').toList :=
  (RunQueue.mem_toList_iff_mem _ _).2
    (parkUnfundedHeadOnCore_mem_runQueueOnCore st c c' ((RunQueue.mem_toList_iff_mem _ _).1 hy))

/-- No thread's links place it on a core they did not. -/
theorem parkUnfundedHeadOnCore_queuedOn (st : SystemState) (c c' : CoreId)
    {y : SeLe4n.ThreadId} (hy : (parkUnfundedHeadOnCore st c).queuedOn c' y = true) :
    st.queuedOn c' y = true := by
  revert hy
  refine parkUnfundedHeadOnCore_ind
    (P := fun s => s.queuedOn c' y = true → st.queuedOn c' y = true) (fun h => h) fun t h => ?_
  have h' : (st.runRemoveOnCore c t).queuedOn c' y = true := h
  rw [SystemState.runRemoveOnCore_queuedOn] at h'
  split at h'
  · cases h'
  · exact h'

@[simp] theorem parkUnfundedHeadOnCore_replenishQueueOnCore (st : SystemState) (c c' : CoreId) :
    (parkUnfundedHeadOnCore st c).scheduler.replenishQueueOnCore c' =
      st.scheduler.replenishQueueOnCore c' :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.replenishQueueOnCore c' = st.scheduler.replenishQueueOnCore c')
    (by simp) (fun t => by simp)

@[simp] theorem parkUnfundedHeadOnCore_activeDomainOnCore (st : SystemState) (c c' : CoreId) :
    (parkUnfundedHeadOnCore st c).scheduler.activeDomainOnCore c' =
      st.scheduler.activeDomainOnCore c' :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.activeDomainOnCore c' = st.scheduler.activeDomainOnCore c')
    (by simp) (fun t => by simp)

@[simp] theorem parkUnfundedHeadOnCore_domainTimeRemainingOnCore (st : SystemState)
    (c c' : CoreId) :
    (parkUnfundedHeadOnCore st c).scheduler.domainTimeRemainingOnCore c' =
      st.scheduler.domainTimeRemainingOnCore c' :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.domainTimeRemainingOnCore c' =
      st.scheduler.domainTimeRemainingOnCore c')
    (by simp) (fun t => by simp)

@[simp] theorem parkUnfundedHeadOnCore_domainScheduleIndexOnCore (st : SystemState)
    (c c' : CoreId) :
    (parkUnfundedHeadOnCore st c).scheduler.domainScheduleIndexOnCore c' =
      st.scheduler.domainScheduleIndexOnCore c' :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.domainScheduleIndexOnCore c' =
      st.scheduler.domainScheduleIndexOnCore c')
    (by simp) (fun t => by simp)

@[simp] theorem parkUnfundedHeadOnCore_domainSchedule (st : SystemState) (c : CoreId) :
    (parkUnfundedHeadOnCore st c).scheduler.domainSchedule = st.scheduler.domainSchedule :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.domainSchedule = st.scheduler.domainSchedule)
    (by simp) (fun t => by simp)

/-- Another core's flag is kept. -/
theorem parkUnfundedHeadOnCore_reschedulePendingOnCore_ne (st : SystemState) (c c' : CoreId)
    (h : c ≠ c') :
    (parkUnfundedHeadOnCore st c).scheduler.reschedulePendingOnCore c' =
      st.scheduler.reschedulePendingOnCore c' :=
  parkUnfundedHeadOnCore_ind
    (P := fun s => s.scheduler.reschedulePendingOnCore c' =
      st.scheduler.reschedulePendingOnCore c')
    (by simp [h]) (fun t => by simp [h])

/-! ### Object readings -/

@[simp] theorem parkUnfundedHeadOnCore_getSchedContext? (st : SystemState) (c : CoreId)
    (scId : SeLe4n.SchedContextId) :
    (parkUnfundedHeadOnCore st c).getSchedContext? scId = st.getSchedContext? scId :=
  (parkUnfundedHeadOnCore_objectsAgreeOffRunLinks st c).getSchedContext? scId

theorem parkUnfundedHeadOnCore_getTcb?_withoutRunLinks (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) :
    ((parkUnfundedHeadOnCore st c).getTcb? t).map TCB.withoutRunLinks =
      (st.getTcb? t).map TCB.withoutRunLinks :=
  (parkUnfundedHeadOnCore_objectsAgreeOffRunLinks st c).getTcb? t

theorem parkUnfundedHeadOnCore_getTcb?_isSome (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) :
    ((parkUnfundedHeadOnCore st c).getTcb? t).isSome = (st.getTcb? t).isSome :=
  (parkUnfundedHeadOnCore_objectsAgreeOffRunLinks st c).getTcb?_isSome t

@[simp] theorem parkUnfundedHeadOnCore_determineTargetCore (st : SystemState) (c : CoreId)
    (t : SeLe4n.ThreadId) :
    determineTargetCore (parkUnfundedHeadOnCore st c) t = determineTargetCore st t :=
  determineTargetCore_of_objectsAgreeOffRunLinks
    (parkUnfundedHeadOnCore_objectsAgreeOffRunLinks st c) t

theorem parkUnfundedHeadOnCore_notification (st : SystemState) (c : CoreId) {x : SeLe4n.ObjId}
    {n : Notification} :
    (parkUnfundedHeadOnCore st c).objects[x]? = some (.notification n) ↔
      st.objects[x]? = some (.notification n) :=
  (parkUnfundedHeadOnCore_objectsAgreeOffRunLinks st c).get_notification_iff

/-! ### Per-core invariants -/

theorem parkUnfundedHeadOnCore_currentThreadValidOnCore {st : SystemState} {c c' : CoreId}
    (h : currentThreadValidOnCore st c') :
    currentThreadValidOnCore (parkUnfundedHeadOnCore st c) c' := by
  unfold currentThreadValidOnCore at h ⊢
  rw [parkUnfundedHeadOnCore_currentOnCore]
  cases hC : st.scheduler.currentOnCore c' with
  | none => trivial
  | some t =>
    rw [hC] at h
    exact Option.isSome_iff_exists.mp
      ((parkUnfundedHeadOnCore_getTcb?_isSome st c t).trans (Option.isSome_iff_exists.mpr h))

theorem parkUnfundedHeadOnCore_queueCurrentConsistentOnCore {st : SystemState} {c c' : CoreId}
    (h : queueCurrentConsistentOnCore st.scheduler c') :
    queueCurrentConsistentOnCore (parkUnfundedHeadOnCore st c).scheduler c' := by
  unfold queueCurrentConsistentOnCore at h ⊢
  rw [parkUnfundedHeadOnCore_currentOnCore]
  cases hC : st.scheduler.currentOnCore c' with
  | none => trivial
  | some t =>
    rw [hC] at h
    exact fun hm => h (parkUnfundedHeadOnCore_mem_toList st c c' hm)

theorem parkUnfundedHeadOnCore_contextMatchesCurrentOnCore {st : SystemState} {c c' : CoreId}
    (h : contextMatchesCurrentOnCore st c') :
    contextMatchesCurrentOnCore (parkUnfundedHeadOnCore st c) c' := by
  unfold contextMatchesCurrentOnCore at h ⊢
  rw [parkUnfundedHeadOnCore_currentOnCore, parkUnfundedHeadOnCore_machine]
  cases hC : st.scheduler.currentOnCore c' with
  | none => trivial
  | some t =>
    rw [hC] at h
    have hR := TCB.map_proj_eq_of_map_withoutRunLinks_eq (·.registerContext)
      (parkUnfundedHeadOnCore_getTcb?_withoutRunLinks st c t)
    dsimp only at h ⊢
    cases hp : (parkUnfundedHeadOnCore st c).getTcb? t with
    | none => trivial
    | some b =>
      cases hq : st.getTcb? t with
      | none => rw [hp, hq] at hR; cases hR
      | some a =>
        rw [hp, hq] at hR
        rw [hq] at h
        have hE : b.registerContext = a.registerContext := Option.some.inj hR
        dsimp only at h ⊢
        rw [hE]
        exact h

theorem parkUnfundedHeadOnCore_currentThreadInActiveDomainOnCore {st : SystemState}
    {c c' : CoreId} (h : currentThreadInActiveDomainOnCore st c') :
    currentThreadInActiveDomainOnCore (parkUnfundedHeadOnCore st c) c' := by
  unfold currentThreadInActiveDomainOnCore at h ⊢
  rw [parkUnfundedHeadOnCore_currentOnCore, parkUnfundedHeadOnCore_activeDomainOnCore]
  cases hC : st.scheduler.currentOnCore c' with
  | none => trivial
  | some t =>
    rw [hC] at h
    have hR := TCB.map_proj_eq_of_map_withoutRunLinks_eq (·.domain)
      (parkUnfundedHeadOnCore_getTcb?_withoutRunLinks st c t)
    dsimp only at h ⊢
    cases hp : (parkUnfundedHeadOnCore st c).getTcb? t with
    | none => trivial
    | some b =>
      cases hq : st.getTcb? t with
      | none => rw [hp, hq] at hR; cases hR
      | some a =>
        rw [hp, hq] at hR
        rw [hq] at h
        exact (Option.some.inj hR).trans h

theorem parkUnfundedHeadOnCore_runnableThreadsAreTCBsOnCore {st : SystemState} {c c' : CoreId}
    (h : runnableThreadsAreTCBsOnCore st c') :
    runnableThreadsAreTCBsOnCore (parkUnfundedHeadOnCore st c) c' := fun t ht =>
  Option.isSome_iff_exists.mp ((parkUnfundedHeadOnCore_getTcb?_isSome st c t).trans
    (Option.isSome_iff_exists.mpr (h t (parkUnfundedHeadOnCore_mem_toList st c c' ht))))

/-- A property of every queued thread, read off its TCB apart from the run-queue
links, is kept: a queue only loses a member. -/
theorem parkUnfundedHeadOnCore_forall_queued {α : Type} (f : TCB → α)
    (hf : ∀ t, f t.withoutRunLinks = f t) {Q : SeLe4n.ThreadId → Option α → Prop}
    {st : SystemState} {c c' : CoreId}
    (h : ∀ t ∈ st.scheduler.runQueueOnCore c', Q t ((st.getTcb? t).map f)) :
    ∀ t ∈ (parkUnfundedHeadOnCore st c).scheduler.runQueueOnCore c',
      Q t (((parkUnfundedHeadOnCore st c).getTcb? t).map f) := fun t ht => by
  have hG := congrArg (Option.map f) (parkUnfundedHeadOnCore_getTcb?_withoutRunLinks st c t)
  simp only [Option.map_map, Function.comp_def, hf] at hG
  rw [hG]
  exact h t (parkUnfundedHeadOnCore_mem_runQueueOnCore st c c' ht)

end SeLe4n.Kernel
