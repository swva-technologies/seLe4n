/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.Cancellation
import SeLe4n.Kernel.IPC.CrossCore.SuspendAdmission
import SeLe4n.Kernel.IPC.Operations.Fault

/-!
# The restart of a thread (`.tcbResume`)

WS-SX SX4: seL4's `restart` (`thread.c`), which `seL4_TCB_Resume` runs, acts on
a **stopped** thread only (`isStopped`, `include/kernel/thread.h`): one that is
`Inactive`, or blocked in an IPC — on a send, a receive, a notification or a
reply.  It cancels the thread's IPC (`cancelIPC`), sets it `Restart`, resumes
its scheduling context and makes it runnable.  A thread that is not stopped —
running, or already set to restart — is left as it is, and the call succeeds.

`restartThreadOnCore` follows seL4-MCS's `restart` (seL4 `src/kernel/thread.c`,
`restart`; `cancelIPC` in `src/object/endpoint.c`; `isStopped` and
`isSchedulable` in `include/kernel/thread.h`; `schedContext_resume` in
`src/object/schedcontext.c`) stage for stage:

1. **`cancelIPC`** (`restartCancel`): a thread blocked in an IPC leaves the
   endpoint, notification or reply it waits on (`suspendTeardownState`, the
   suspend's own teardown), its pending message and timeout budget are cleared
   (`clearPendingState`, seLe4n's transients) and it is set `Inactive`, as
   `cancelIPC`'s `setThreadState(tptr, ThreadState_Inactive)` sets it.  seL4's
   `cancelIPC` also discards the thread's fault (`tcbFault := NullFault`); here
   that is `retirePendingFaultForResume`, run after the cancel (the teardown
   reads no fault, so the order is not observable).  An `Inactive` thread has no
   IPC to cancel, so only its fault is retired.
2. **`setThreadState(Restart)`, `refill_unblock_check`, `schedContext_resume`
   and `possibleSwitchTo` when `isSchedulable`**: the resume
   (`resumeThreadOnCore`), whose stages are those four.  seLe4n's per-core
   placement adds where the thread is enqueued (its home core) and how the
   reschedule reaches that core (inline, or a `.reschedule` SGI).
3. A thread that is not stopped — running, or already set to restart — is left
   as it is, and the call succeeds.

Unlike the suspend, the restart does not take the thread off a run queue, its
context off the release queues or its yield link away: seL4's `restart` does
none of these, and a thread blocked in an IPC holds none of them.  When the
cancel leaves no thread to resume (a state the kernel never reaches: the
cancel writes the thread record, it never removes it), the restart ends with
the cancel.
-/

namespace SeLe4n.Kernel.Lifecycle.Suspend

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

/-- seL4's `isStopped`: the thread is `Inactive`, or blocked in an IPC. -/
@[inline] def threadStopped (tcb : TCB) : Bool :=
  tcb.threadState == .Inactive || tcb.ipcState != .ready

/-- **seL4-MCS's `cancelIPC`, as the restart runs it** on a thread blocked in an
IPC: the IPC torn down (`cancelIpcKeepingContexts`, the suspend's own cancel),
the pending transients cleared and the thread set `Inactive`. -/
noncomputable def restartCancel (st : SystemState) (vtid : SeLe4n.ValidThreadId) (tcb : TCB) :
    SystemState :=
  let st0 := cancelIpcKeepingContexts st vtid.val tcb
  let st1 := clearPendingStateValid st0 vtid
  st1.updateTcb vtid.val fun t => { t with threadState := .Inactive }

/-- The cancel as compiled: the teardown read off the thread the store holds
(`suspendTeardownState`), so no thread record is carried across it
(`restartCancelWrites_eq`). -/
def restartCancelWrites (st : SystemState) (vtid : SeLe4n.ValidThreadId) : SystemState :=
  let st0 := suspendTeardownState st vtid.val
  let st1 := clearPendingStateValid st0 vtid
  st1.updateTcb vtid.val fun t => { t with threadState := .Inactive }

theorem restartCancelWrites_eq {st : SystemState} {vtid : SeLe4n.ValidThreadId} {tcb : TCB}
    (hT : st.getTcb? vtid.val = some tcb) :
    restartCancelWrites st vtid = restartCancel st vtid tcb := by
  unfold restartCancelWrites restartCancel
  rw [suspendTeardownState_eq_cancel hT]

/-- **seL4's `restart`** — the `.tcbResume` transition.  See the module
docstring for its stages. -/
noncomputable def restartThreadOnCore (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) :
    Except KernelError (SystemState × Option (CoreId × SgiKind)) :=
  match st.getTcb? vtid.val with
  | none => .error (.invalidArgument 0)
  | some tcb =>
    if tcb.threadState == .Inactive then
      resumeThreadOnCore (retirePendingFaultForResume st vtid.val) vtid executingCore
    else if tcb.ipcState != .ready then
      let st1 := retirePendingFaultForResume (restartCancel st vtid tcb) vtid.val
      match resumeThreadOnCore st1 vtid executingCore with
      | .ok r => .ok r
      | .error _ => .ok (st1, none)
    else .ok (st, none)

/-- The cancel is an IPC-invariant stage: the suspend's cancel, the
pending-state clear and the `Inactive` store. -/
theorem restartCancel_ipcInvariantStage (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (tcb : TCB) : IpcInvariantStage st (restartCancel st vtid tcb) :=
  (cancelIpcKeepingContexts_ipcInvariantStage st vtid.val tcb).trans
    ((clearPendingState_ipcInvariantStage _ vtid.val).trans
      (updateTcb_ipcInvariantStage _ vtid.val _))

theorem restartCancel_preserves_objects_invExt (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (tcb : TCB) (hObjInv : st.objects.invExt) : (restartCancel st vtid tcb).objects.invExt :=
  (restartCancel_ipcInvariantStage st vtid tcb).invExt hObjInv

/-- The three arms of the restart, as one disjunction a proof cases on: the
resume of a retired `Inactive` thread; the cancel, the retire and the resume of a
thread blocked in an IPC (or the cancel and the retire alone, when the cancel
leaves no thread to resume); or nothing. -/
theorem restartThreadOnCore_cases {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (h : restartThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    resumeThreadOnCore (retirePendingFaultForResume st vtid.val) vtid executingCore
        = .ok (st', sgi) ∨
    (∃ tcb, st.getTcb? vtid.val = some tcb ∧ tcb.threadState ≠ .Inactive ∧
      tcb.ipcState ≠ .ready ∧
      (resumeThreadOnCore (retirePendingFaultForResume (restartCancel st vtid tcb) vtid.val)
          vtid executingCore = .ok (st', sgi) ∨
        (st' = retirePendingFaultForResume (restartCancel st vtid tcb) vtid.val ∧
          sgi = none))) ∨
    (st' = st ∧ sgi = none) := by
  unfold restartThreadOnCore at h
  split at h
  · exact absurd h (by simp)
  · rename_i tcb hT
    split at h
    · exact Or.inl h
    · rename_i hI
      have hI' : tcb.threadState ≠ .Inactive := by simpa using hI
      split at h
      · rename_i hB
        have hB' : tcb.ipcState ≠ .ready := by simpa using hB
        dsimp only at h
        split at h
        · rename_i hR
          exact Or.inr (Or.inl ⟨tcb, hT, hI', hB', Or.inl (hR.trans h)⟩)
        · rw [Except.ok.injEq, Prod.mk.injEq] at h
          exact Or.inr (Or.inl ⟨tcb, hT, hI', hB', Or.inr ⟨h.1.symm, h.2.symm⟩⟩)
      · rw [Except.ok.injEq, Prod.mk.injEq] at h
        exact Or.inr (Or.inr ⟨h.1.symm, h.2.symm⟩)

/-- A predicate the cancel, the fault retire and the resume each carry is
carried by the restart. -/
theorem restartThreadOnCore_preserves {P : SystemState → Prop}
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    {sgi : Option (CoreId × SgiKind)}
    (hCancel : ∀ s tcb, P s → s.getTcb? vtid.val = some tcb → P (restartCancel s vtid tcb))
    (hRetire : ∀ s, P s → P (retirePendingFaultForResume s vtid.val))
    (hRes : ∀ s s' g, P s →
      resumeThreadOnCore (retirePendingFaultForResume s vtid.val) vtid executingCore
        = .ok (s', g) → P s')
    (hP : P st) (h : restartThreadOnCore st vtid executingCore = .ok (st', sgi)) : P st' := by
  rcases restartThreadOnCore_cases h with h | ⟨tcb, hT, -, -, h | ⟨rfl, _⟩⟩ | ⟨rfl, _⟩
  · exact hRes _ _ _ hP h
  · exact hRes _ _ _ (hCancel _ _ hP hT) h
  · exact hRetire _ (hCancel _ _ hP hT)
  · exact hP

/-- A thread that is not stopped is left as it is. -/
theorem restartThreadOnCore_of_not_stopped {st : SystemState} {vtid : SeLe4n.ValidThreadId}
    {executingCore : CoreId} {tcb : TCB} (hT : st.getTcb? vtid.val = some tcb)
    (hS : threadStopped tcb = false) :
    restartThreadOnCore st vtid executingCore = .ok (st, none) := by
  unfold threadStopped at hS
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq] at hS
  unfold restartThreadOnCore
  simp [hT, hS.1, hS.2]

/-- A target that is not a TCB is refused, as seL4's decode refuses a capability
that names no thread. -/
theorem restartThreadOnCore_of_getTcb?_none {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    (hT : st.getTcb? vtid.val = none) :
    restartThreadOnCore st vtid executingCore = .error (.invalidArgument 0) := by
  unfold restartThreadOnCore
  simp [hT]

/-- On a target that is ready in IPC (the dispatch premises' quiescent shape),
the restart is the resume of an `Inactive` thread or nothing at all: the
cancelling arm needs a blocked thread. -/
theorem restartThreadOnCore_cases_of_ready {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (hReady : ∀ tcb : TCB, st.getTcb? vtid.val = some tcb → tcb.ipcState = .ready)
    (h : restartThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    resumeThreadOnCore (retirePendingFaultForResume st vtid.val) vtid executingCore
        = .ok (st', sgi) ∨
    (st' = st ∧ sgi = none) := by
  unfold restartThreadOnCore at h
  split at h
  · exact absurd h (by simp)
  · rename_i tcb hT
    split at h
    · exact Or.inl h
    · split at h
      · rename_i hB
        exact absurd (hReady tcb hT) (by simpa using hB)
      · rw [Except.ok.injEq, Prod.mk.injEq] at h
        exact Or.inr ⟨h.1.symm, h.2.symm⟩

end SeLe4n.Kernel.Lifecycle.Suspend
