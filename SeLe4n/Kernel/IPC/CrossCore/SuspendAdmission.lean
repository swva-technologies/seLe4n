-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.Cancellation
import SeLe4n.Kernel.IPC.Operations.CancelAll

/-!
# The suspend's checks, read before any write

seL4's `suspend` never fails once its target is decoded: it cancels the
thread's IPC, takes it off the scheduler and its context off the release queues,
marks it `Inactive` and cancels its yield link.  The specification here
(`Lifecycle.Suspend.suspendThreadOnCore`) is that, and is total after its two
checks (WS-ZA ZA6.33, `suspendThreadOnCore_total`).

This module asks, on the state the suspend is handed and before anything is
written, whether it runs (`suspendAdmitted`): the target is a thread.  When it
answers `true` the suspend's state is `suspendPerform`, every write in its slot
(`suspendThreadOnCore_of_admitted`), so the syscall entry hands the state to the
writes alone (`RefusalCarrying.ofCheckedExact`) and keeps no copy of it; when it
answers `false` the refusal is `invalidArgument`
(`suspendThreadOnCore_of_refused`), and no specification runs.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- §1  The suspend's checks and its writes
-- ============================================================================

namespace Lifecycle.Suspend

/-- **The IPC teardown of an admitted suspend, as its writes** (seL4's
`cancelIPC`): a thread blocked on a notification the store holds leaves that
notification's queue wherever it waits there and is restored `.ready` and set to
restart (`storeNotificationBlockedCancelled`, which the
specification's `cancelIpcBlocking` notification arm is,
`cancelIpcBlocking_notification_inPlace`), the notification read once for its
first waiter's word; every other thread is torn down by the
specification's own cancel (`cancelIpcKeepingContexts`), on the state the
syscall entry hands it alone. -/
def suspendTeardownState (st : SystemState) (tid : SeLe4n.ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some tcb =>
    if tcb.ipcStateCode = 2 then
      let n : SeLe4n.ObjId := ⟨tcb.ipcObjectCode⟩
      match st.getNotification? n with
      | some ntfn =>
        storeNotificationBlockedCancelled st n tid ntfn.waitHeadCode
      | none => cancelIpcKeepingContexts st tid tcb
    else cancelIpcKeepingContexts st tid tcb
  | none => st

/-- **The teardown is the specification's cancel** on any thread the store
holds: the in-place notification cancel is `cancelIpcBlocking`'s notification
arm, and every other arm is the specification's own cancel. -/
theorem suspendTeardownState_eq_cancel {st : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hT : st.getTcb? tid = some tcb) :
    suspendTeardownState st tid = cancelIpcKeepingContexts st tid tcb := by
  unfold suspendTeardownState
  rw [hT]
  by_cases hc : tcb.ipcStateCode = 2
  · simp only [hc, ↓reduceIte]
    cases hN : st.getNotification? ⟨tcb.ipcObjectCode⟩ with
    | none => rfl
    | some ntfn =>
      have hB : tcb.ipcState = .blockedOnNotification ⟨tcb.ipcObjectCode⟩ := by
        simp [TCB.ipcState, ThreadIpcState.ofCodes, hc]
      simp only []
      rw [cancelIpcKeepingContexts_of_not_reply _ _ _ (by rw [hB]; intro _ h; cases h)]
      exact (cancelIpcBlocking_notification_inPlace hN hT hB).symm
  · simp only [hc, ↓reduceIte]

/-- Whether `tid` names a thread whose state is `.Inactive`. -/
@[inline] def threadIsInactive (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  match st.getTcb? tid with
  | some t => t.threadState == .Inactive
  | none => false

/-- **The one check `.tcbSuspend` makes, asked before any write** (seL4's
`decodeTCBInvocation` then `suspend`, which never fails): the target is a
thread.  Every arm past it commits as `suspendPerform`: a thread blocked on a
notification the store holds leaves it by the in-place cancel, which is the
specification's (`cancelIpcBlocking_notification_inPlace`), and every other
thread by the specification's own cancel; an `.Inactive` thread's suspend is
the state it was handed.  Refused, the suspend answers `invalidArgument`
(`suspendThreadOnCore_of_refused`), so no specification runs on the compiled
path.

WS-ZA ZA6.33: seL4's `suspend` neither unbinds the thread's context nor returns
a loan it holds, so nothing about its binding is asked.  When the check passes
the suspend's state is `suspendPerform` (`suspendThreadOnCore_of_admitted`). -/
@[inline] def suspendAdmitted (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  (st.getTcb? tid).isSome

/-- **The admitted suspend** (seL4's `suspend`): the placement and the
core running the thread read before anything is written; then the IPC teardown (`suspendTeardownState`), the
thread's removal from where the state places it, its pending state cleared,
`.Inactive`, its context off the release queues (`releaseRemoveThread`, seL4's
`tcbReleaseRemove`), its yield link cancelled and the local scheduling point.
The state is handed to the writes alone.  An already-`.Inactive` thread's
suspend is the state it was handed, as the specification's is
(`suspendThreadOnCore_of_inactive`). -/
def suspendPerform (st : SystemState) (vtid : SeLe4n.ValidThreadId) (executingCore : CoreId) :
    SystemState :=
  let tid := vtid.val
  if threadIsInactive st tid then st else
  let placed := placedCoreOf? st tid
  let runningCore? := runningCoreOf? st tid
  let held := Lifecycle.TcbRegisters.heldElsewhere st executingCore tid
  let st0 := suspendTeardownState st tid
  let st1 := descheduleAt st0 tid placed
  let st2 := clearPendingStateValid st1 vtid
  let st3 := st2.updateTcb tid
    (TCB.suspended (Lifecycle.TcbRegisters.suspendKeepsRestartPc held st2 executingCore tid))
  let st3a := releaseRemoveThread st3 tid
  let st4 := cancelYieldTo st3a tid
  suspendRescheduleState st4 (runningCore?.getD executingCore) executingCore
    runningCore?.isSome

/-- **Every check `suspendThreadOnCore` makes is `suspendAdmitted`'s, and when
it passes the suspend commits as `suspendPerform`.**  The notification arm's
teardown is the in-place cancel; every other arm's teardown is the
specification's cancel, so the two states are one. -/
theorem suspendThreadOnCore_of_admitted (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) (h : suspendAdmitted st vtid.val = true) :
    ∃ sgi, suspendThreadOnCore st vtid executingCore =
      .ok (suspendPerform st vtid executingCore, sgi) := by
  unfold suspendAdmitted at h
  cases hT : st.getTcb? vtid.val with
  | none => simp [hT] at h
  | some tcb =>
    cases hI : (tcb.threadState == .Inactive) with
    | true =>
      -- An `.Inactive` thread: both sides are the state handed in.
      have hIn : tcb.threadState = .Inactive := by simpa using hI
      have hTI : threadIsInactive st vtid.val = true := by
        simp only [threadIsInactive, hT, hI]
      refine ⟨none, ?_⟩
      rw [suspendThreadOnCore_of_inactive st vtid executingCore tcb hT hIn]
      unfold suspendPerform
      simp only [hTI, ↓reduceIte]
    | false =>
    have hTI : threadIsInactive st vtid.val = false := by
      simp only [threadIsInactive, hT, hI]
    -- The teardown is the specification's cancel.
    have hMid := suspendTeardownState_eq_cancel hT
    unfold suspendThreadOnCore suspendPerform
    simp only [hT, hI, hTI, Bool.false_eq_true, ↓reduceIte, hMid]
    exact suspendRescheduleOnCore_eq_state _ _ _ _

/-- **A refused suspend answers `invalidArgument`**: the only check is that
the target is a thread. -/
theorem suspendThreadOnCore_of_refused (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) (h : suspendAdmitted st vtid.val = false) :
    suspendThreadOnCore st vtid executingCore = .error (.invalidArgument 0) := by
  unfold suspendAdmitted at h
  unfold suspendThreadOnCore
  cases hT : st.getTcb? vtid.val with
  | none => simp only [hT]
  | some _ => simp [hT] at h

end Lifecycle.Suspend

end SeLe4n.Kernel
