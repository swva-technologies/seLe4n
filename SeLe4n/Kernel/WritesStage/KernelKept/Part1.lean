-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.IpcWrites
import SeLe4n.Kernel.WritesStage.SchedulingKept
import SeLe4n.Kernel.MappingRecordStage.Entry

/-! # Kernel steps that record no physical write, part 1

The thread, fault, scheduling, capability, retype and audit arms' steps that
keep the ledger (`physicalWrites`) and its drained flag, as `IpcKept.lean`
states them for the IPC steps: two simp lemmas for a step that returns a
state, two lemmas over the `.ok` equation of a refusable step, each registered
with `ledger_step`.  The steps are split over eight files in dependency order,
each importing the one before, so each builds in seconds.  Steps that reach a
memory store (the delete loop's scrubs, the retype window, the dispatch arms
that transfer capabilities or stage a message) are counted elsewhere, not
here.  The first lemmas are written by hand: the slot-link setters, the
scheduling point (`scheduleEffectiveOnCore`), the suspend head cut and the context return, whose
record updates the generic tactic does not finish. -/

namespace SeLe4n.Kernel.LedgerKept
open SeLe4n.Model SeLe4n.Kernel SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency (CoreId)

set_option maxHeartbeats 600000 in
@[simp] theorem linkSetAt_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.linkSetAt st a1 a2 a3 a4 a5).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkSetAt; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem linkSetAt_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.linkSetAt st a1 a2 a3 a4 a5).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkSetAt; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem linkSetBefore_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.linkSetBefore st a1 a2 a3 a4 a5).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkSetBefore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem linkSetBefore_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.linkSetBefore st a1 a2 a3 a4 a5).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkSetBefore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem linkSetAfter_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.linkSetAfter st a1 a2 a3 a4 a5).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkSetAfter; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem linkSetAfter_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5) :
    (SeLe4n.Model.SystemState.linkSetAfter st a1 a2 a3 a4 a5).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkSetAfter; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem linkRenameLinksTo_physicalWrites (st : SystemState) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) :
    (SeLe4n.Model.SystemState.linkRenameLinksTo st a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.linkRenameLinksTo; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem linkRenameLinksTo_physicalWritesDrained (st : SystemState) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) :
    (SeLe4n.Model.SystemState.linkRenameLinksTo st a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.linkRenameLinksTo; ledger_pure

@[simp] theorem cutThreadHeadFrameKeepingContext_physicalWrites (st : SystemState) (tcb : TCB) :
    (SeLe4n.Kernel.Lifecycle.Suspend.cutThreadHeadFrameKeepingContext st tcb).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.cutThreadHeadFrameKeepingContext; split <;> simp

@[simp] theorem cutThreadHeadFrameKeepingContext_physicalWritesDrained (st : SystemState) (tcb : TCB) :
    (SeLe4n.Kernel.Lifecycle.Suspend.cutThreadHeadFrameKeepingContext st tcb).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Lifecycle.Suspend.cutThreadHeadFrameKeepingContext; split <;> simp

@[simp] theorem schedContextReturnLinks_physicalWrites (st : SystemState) (vS : SeLe4n.ValidObjId) (tid : SeLe4n.ThreadId) :
    (SeLe4n.Kernel.schedContextReturnLinks st vS tid).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.schedContextReturnLinks
  split
  · rfl
  split
  · rfl
  dsimp only
  rw [markKeyChangeFor_physicalWrites, markCandidacyGainFor_physicalWrites]
  split <;> simp only [markReschedulePendingOnCore_physicalWrites, updateTcb_physicalWrites] <;> rfl

@[simp] theorem schedContextReturnLinks_physicalWritesDrained (st : SystemState) (vS : SeLe4n.ValidObjId) (tid : SeLe4n.ThreadId) :
    (SeLe4n.Kernel.schedContextReturnLinks st vS tid).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.schedContextReturnLinks
  split
  · rfl
  split
  · rfl
  dsimp only
  rw [markKeyChangeFor_physicalWritesDrained, markCandidacyGainFor_physicalWritesDrained]
  split <;> simp only [markReschedulePendingOnCore_physicalWritesDrained, updateTcb_physicalWritesDrained] <;> rfl

theorem scheduleEffectiveOnCore_physicalWrites {st st' : SystemState} {c : CoreId}
    (h : SeLe4n.Kernel.scheduleEffectiveOnCore st c = .ok st') : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.scheduleEffectiveOnCore at h
  split at h
  · cases h
  · cases h; simp only [parkUnfundedHeadOnCore_physicalWrites, idleFallbackOnCore_physicalWrites, saveOutgoingContextOnCore_physicalWrites]
  · split at h
    · split at h
      · cases h; show (restoreIncomingContextOnCore _ c _).physicalWrites = _
        simp only [restoreIncomingContextOnCore_physicalWrites, runRemoveOnCore_physicalWrites, saveOutgoingContextOnCore_physicalWrites]
      · cases h
    · cases h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (scheduleEffectiveOnCore_physicalWrites (by assumption)) ?_)

theorem scheduleEffectiveOnCore_physicalWritesDrained {st st' : SystemState} {c : CoreId}
    (h : SeLe4n.Kernel.scheduleEffectiveOnCore st c = .ok st') : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.scheduleEffectiveOnCore at h
  split at h
  · cases h
  · cases h; simp only [parkUnfundedHeadOnCore_physicalWritesDrained, idleFallbackOnCore_physicalWritesDrained, saveOutgoingContextOnCore_physicalWritesDrained]
  · split at h
    · split at h
      · cases h; show (restoreIncomingContextOnCore _ c _).physicalWritesDrained = _
        simp only [restoreIncomingContextOnCore_physicalWritesDrained, runRemoveOnCore_physicalWritesDrained, saveOutgoingContextOnCore_physicalWritesDrained]
      · cases h
    · cases h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (scheduleEffectiveOnCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
@[simp] theorem withAsidPoolMade_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.withAsidPoolMade st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.withAsidPoolMade; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem withAsidPoolMade_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.withAsidPoolMade st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.withAsidPoolMade; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem withAsidEntry_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.withAsidEntry st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Model.SystemState.withAsidEntry; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem withAsidEntry_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Model.SystemState.withAsidEntry st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Model.SystemState.withAsidEntry; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem withAsidBound_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.withAsidBound st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.withAsidBound; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem withAsidBound_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.Architecture.withAsidBound st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.withAsidBound; ledger_pure

set_option maxHeartbeats 600000 in
theorem asidPoolAssign_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.Architecture.asidPoolAssign a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.Architecture.asidPoolAssign at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (asidPoolAssign_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem asidPoolAssign_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.Architecture.asidPoolAssign a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.Architecture.asidPoolAssign at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (asidPoolAssign_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem auditDrainVisiblePrefix_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.auditDrainVisiblePrefix a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.auditDrainVisiblePrefix at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (auditDrainVisiblePrefix_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem auditDrainVisiblePrefix_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.auditDrainVisiblePrefix a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.auditDrainVisiblePrefix at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (auditDrainVisiblePrefix_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem auditReadFromCore_physicalWrites {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.auditReadFromCore a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.auditReadFromCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (auditReadFromCore_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem auditReadFromCore_physicalWritesDrained {st st' : SystemState} {a0 a1 a2 a3 r0}
    (h : SeLe4n.Kernel.auditReadFromCore a0 a1 a2 a3 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.auditReadFromCore at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (auditReadFromCore_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem bindNotification_physicalWrites {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.bindNotification a0 a1 st = .ok (r0, st')) : st'.physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.bindNotification at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (bindNotification_physicalWrites (by assumption)) ?_)

set_option maxHeartbeats 600000 in
theorem bindNotification_physicalWritesDrained {st st' : SystemState} {a0 a1 r0}
    (h : SeLe4n.Kernel.bindNotification a0 a1 st = .ok (r0, st')) : st'.physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.bindNotification at h; ledger_ok h
macro_rules | `(tactic| ledger_step) => `(tactic| first | refine Eq.trans (bindNotification_physicalWritesDrained (by assumption)) ?_)

set_option maxHeartbeats 600000 in
@[simp] theorem replenishOnCore_physicalWrites (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.replenishOnCore st a1 a2).physicalWrites = st.physicalWrites := by
  unfold SeLe4n.Kernel.replenishOnCore; ledger_pure

set_option maxHeartbeats 600000 in
@[simp] theorem replenishOnCore_physicalWritesDrained (st : SystemState) (a1 a2) :
    (SeLe4n.Kernel.replenishOnCore st a1 a2).physicalWritesDrained = st.physicalWritesDrained := by
  unfold SeLe4n.Kernel.replenishOnCore; ledger_pure

end SeLe4n.Kernel.LedgerKept
