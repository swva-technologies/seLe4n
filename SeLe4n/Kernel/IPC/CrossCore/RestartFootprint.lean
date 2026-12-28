/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.Restart
import SeLe4n.Kernel.IPC.CrossCore.SuspendFootprint
import SeLe4n.Kernel.Lifecycle.ResumeFootprint

/-!
# The scheduler-domain footprint of the restart (`.tcbResume`)

WS-SX SX4: `restartThreadOnCore` is seL4's `restart`: the resume of an
`Inactive` thread; the cancel of a thread blocked in an IPC (seL4-MCS's
`cancelIPC`, which writes no core and no release queue) and its fault retire,
followed by the resume; or nothing.  Its footprint is the resume's, read off
the state the resume runs on — the entry state, or the state the cancel and the
retire leave.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency
open SeLe4n.Kernel.Lifecycle.Suspend

/-- The state the restart's cancelling arm hands its resume — the cancel and
the fault retire run: `some` exactly on that arm. -/
noncomputable def restartCancelledState? (st : SystemState) (vtid : SeLe4n.ValidThreadId) :
    Option SystemState :=
  match st.getTcb? vtid.val with
  | none => none
  | some tcb =>
    if tcb.threadState == .Inactive then none
    else if tcb.ipcState != .ready then
      some (retirePendingFaultForResume (restartCancel st vtid tcb) vtid.val)
    else none

/-- The cores whose run queue and current slot the restart may write. -/
noncomputable def restartThreadOnCoreWriteSet (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) : List CoreId :=
  match restartCancelledState? st vtid with
  | some st1 => resumeThreadOnCoreWriteSet st1 vtid executingCore
  | none => resumeThreadOnCoreWriteSet st vtid executingCore

/-- The cores whose replenish queue the restart may write. -/
noncomputable def restartThreadOnCoreReplenishCores (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    : List CoreId :=
  match restartCancelledState? st vtid with
  | some st1 => resumeThreadOnCoreReplenishCores st1 vtid
  | none => resumeThreadOnCoreReplenishCores st vtid

/-- **The live `.tcbResume` arm's scheduler-domain footprint.** -/
noncomputable def schedLockSet_restartThreadOnCore (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) : List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores (restartThreadOnCoreWriteSet st vtid executingCore)
    (restartThreadOnCoreReplenishCores st vtid)

/-- Off the cancelling arm the restart's footprint is the resume's. -/
theorem schedLockSet_restartThreadOnCore_of_none {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    (h : restartCancelledState? st vtid = none) :
    schedLockSet_restartThreadOnCore st vtid executingCore =
      schedLockSet_resumeThreadOnCore st vtid executingCore := by
  unfold schedLockSet_restartThreadOnCore restartThreadOnCoreWriteSet
    restartThreadOnCoreReplenishCores schedLockSet_resumeThreadOnCore
  rw [h]

/-- A scheduler-domain footprint is always an accepted lock set. -/
theorem schedFootprintOfCores_ofList?_isSome (runCores replenishCores : List CoreId) :
    ∃ S, LockSet.ofList? (schedFootprintOfCores runCores replenishCores) = some S :=
  ⟨_, dite_eq_left (schedFootprintOfCores_keys_nodup runCores replenishCores)⟩

/-- On the cancelling arm the restart's footprint is the resume's, read off the
state the cancel and the retire leave. -/
theorem schedLockSet_restartThreadOnCore_of_some {st st1 : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    (h : restartCancelledState? st vtid = some st1) :
    schedLockSet_restartThreadOnCore st vtid executingCore =
      schedLockSet_resumeThreadOnCore st1 vtid executingCore := by
  unfold schedLockSet_restartThreadOnCore restartThreadOnCoreWriteSet
    restartThreadOnCoreReplenishCores schedLockSet_resumeThreadOnCore
  rw [h]

end SeLe4n.Kernel
