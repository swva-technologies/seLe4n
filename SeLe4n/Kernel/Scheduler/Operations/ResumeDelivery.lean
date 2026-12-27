-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations.PerCoreSwitchToThread
import SeLe4n.Kernel.Architecture.ContextRestore
import SeLe4n.Kernel.Lifecycle.Suspend
import SeLe4n.Kernel.Lifecycle.Invariant.SuspendPreservation
import SeLe4n.Kernel.IPC.DualQueue.Core
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame
import SeLe4n.Kernel.Scheduler.Operations.ReschedulePending
import SeLe4n.Kernel.Scheduler.Operations.Selection
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.SchedContext.Invariant.BindingLabels

/-!
# WS-BP BP7.5 — an unblocked thread resumes reading the error it was staged

WS-RR RR7.14 stages the `.ipcTimeout` frame into the saved context of a thread
whose budget expired under a blocking IPC (`abortPendingIpcOnEndpoint`, which
`timeoutThread` runs); a thread whose operation was destroyed under it restarts
the system call instead (WS-SX SX4: `restoreToReadyCancelled`, every blocked arm
of `cancelIpcBlocking`, moves its saved program counter to its restart PC).
What was not stated is that the context is what the thread *resumes with*: a
staged frame or a restart PC is only an answer if the context restore hands it
back.

The restore resumes a core from the committed state
(`Architecture.restoreTargetOnCore`), and a thread becomes a core's current
thread only by a switch.  So delivery is one relation:
**a switch to a thread resumes it with the return frame its TCB holds**
(`switchToThreadOnCore_delivers_readReturnFrame`).  The switch writes exactly
one TCB — the *outgoing* thread's context save — so the incoming thread's
context crosses it unchanged (`switchToThreadOnCore_delivers_context`).  The
timeout path states its frame (`abortPendingIpcOnEndpoint_readReturnFrame`) and
the cancellation its restart PC (`restoreToReadyCancelled_restarts`), and the two
corollaries compose them.

What is deliberately not claimed: that nothing between the unblock and the
switch rewrites the frame.  An unblocked thread is `.ready` and on no IPC queue,
so no IPC delivery targets it, and the trap-frame save writes only a core's
*current* thread — but that is a property of every transition in the tree, not
of this relation, and the executed witness
(`tests/SmpCancellationSuite.lean` §3.19b) drives the live cancellation and the
live switch end to end.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **The return frame a restore target delivers** — `x0`–`x5` of the context it
resumes, read the way `readReturnFrame` reads a TCB's.  An idle core and an
empty core deliver none. -/
noncomputable def RestoreTarget.deliveredFrame? : RestoreTarget → Option SyscallReturnFrame
  | .user ctx _ _ _ =>
    some { x0 := (ctx.gpr ⟨0⟩).word
           x1 := (ctx.gpr ⟨1⟩).word
           x2 := (ctx.gpr ⟨2⟩).word
           x3 := (ctx.gpr ⟨3⟩).word
           x4 := (ctx.gpr ⟨4⟩).word
           x5 := (ctx.gpr ⟨5⟩).word }
  | .idle => Option.none
  | .none => Option.none

/-- A core whose current thread is a user thread delivers that thread's
`readReturnFrame`. -/
theorem restoreTargetOnCore_deliveredFrame (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hCur : st.scheduler.currentOnCore c = some tid)
    (hIdle : SeLe4n.Kernel.isIdleThreadId tid = false) (hTcb : st.getTcb? tid = some tcb) :
    (restoreTargetOnCore st c).deliveredFrame? = some (readReturnFrame st tid) := by
  rw [restoreTargetOnCore_user st c tid tcb hCur hIdle hTcb]
  simp [RestoreTarget.deliveredFrame?, readReturnFrame, hTcb]

end SeLe4n.Kernel.Architecture

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Lifecycle.Suspend

/-- **WS-BP BP7.5: a switch resumes the incoming thread with the frame its TCB
holds.**  The switch's only object write off the run-queue links is the
outgoing thread's context save (`switchToThreadOnCore_getTcb?_ne_current`), so the incoming thread's context —
whatever an earlier transition staged into it — is what the committed state's
restore target carries. -/
theorem switchToThreadOnCore_delivers_readReturnFrame (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (st' : SystemState)
    (hInv : st.objects.invExt) (hTcb : st.getTcb? tid = some tcb)
    (hNe : st.scheduler.currentOnCore c ≠ some tid)
    (hIdle : isIdleThreadId tid = false) (h0 : tid ≠ ⟨0⟩)
    (h : switchToThreadOnCore st c tid = .ok st') :
    (restoreTargetOnCore st' c).deliveredFrame? = some (readReturnFrame st tid) := by
  have hSame := switchToThreadOnCore_getTcb?_ne_current st c tid tid st' hInv hNe h
  rw [hTcb] at hSame
  obtain ⟨t', h', hE⟩ := TCB.exists_of_map_withoutRunLinks_eq hSame
  have hCur := switchToThreadOnCore_sets_current st c tid st' h0 h
  rw [restoreTargetOnCore_deliveredFrame st' c tid t' hCur hIdle h']
  simp only [readReturnFrame, h', hTcb, TCB.proj_eq_of_withoutRunLinks_eq TCB.registerContext hE]

/-- **A switch resumes the incoming thread with the context its TCB holds**:
the restore target's register file, program counter included, is the
incoming thread's saved context. -/
theorem switchToThreadOnCore_delivers_context (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (st' : SystemState)
    (hInv : st.objects.invExt) (hTcb : st.getTcb? tid = some tcb)
    (hNe : st.scheduler.currentOnCore c ≠ some tid)
    (hIdle : isIdleThreadId tid = false) (h0 : tid ≠ ⟨0⟩)
    (h : switchToThreadOnCore st c tid = .ok st') :
    (restoreTargetOnCore st' c).context = tcb.registerContext := by
  have hSame := switchToThreadOnCore_getTcb?_ne_current st c tid tid st' hInv hNe h
  rw [hTcb] at hSame
  obtain ⟨t', h', hE⟩ := TCB.exists_of_map_withoutRunLinks_eq hSame
  have hCur := switchToThreadOnCore_sets_current st c tid st' h0 h
  rw [restoreTargetOnCore_user st' c tid t' hCur hIdle h']
  exact TCB.proj_eq_of_withoutRunLinks_eq TCB.registerContext hE

/-- **WS-SX SX4 — the cancellation half**: a thread `cancelIpcBlocking`
restored, once switched to, resumes at its restart PC — the `SVC` it was
blocked in — with its own request registers, so it re-issues the system call,
as seL4's `Restart` thread does. -/
theorem restoreToReadyCancelled_then_switch_resumes_at_restartPc
    (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) (tcb : TCB) (st' : SystemState)
    (hInv : st.objects.invExt) (hTcb : st.getTcb? tid = some tcb)
    (hNe : (restoreToReadyCancelled st tid).scheduler.currentOnCore c ≠ some tid)
    (hIdle : isIdleThreadId tid = false) (h0 : tid ≠ ⟨0⟩)
    (h : switchToThreadOnCore (restoreToReadyCancelled st tid) c tid = .ok st') :
    (restoreTargetOnCore st' c).context.pc = tcb.restartPc ∧
      (restoreTargetOnCore st' c).deliveredFrame? = some (readReturnFrame st tid) := by
  have hInv' : (restoreToReadyCancelled st tid).objects.invExt :=
    restoreToReadyCancelled_invExt st tid hInv
  have hT' : (restoreToReadyCancelled st tid).getTcb? tid = some tcb.restoredToRestart := by
    rw [restoreToReadyCancelled_tcb st tid hInv, hTcb]; rfl
  refine ⟨?_, ?_⟩
  · rw [switchToThreadOnCore_delivers_context _ c tid _ st' hInv' hT' hNe hIdle h0 h]
    rfl
  · rw [switchToThreadOnCore_delivers_readReturnFrame _ c tid _ st' hInv' hT' hNe hIdle h0 h]
    simp only [readReturnFrame, hT', hTcb]
    rfl

end SeLe4n.Kernel
