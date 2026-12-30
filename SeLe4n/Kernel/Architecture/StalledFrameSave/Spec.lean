-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.TrapFrameSave
import SeLe4n.Kernel.Scheduler.Operations.Core
import SeLe4n.Kernel.Scheduler.IdleThread

/-!
# The stalled core's save, run by the core that stalled it (WS-SX SX74.1)

seL4's `remoteTCBStall` (`smp/ipi.c`, `ipiStallCoreCallback`), at the head of
`decodeTCBInvocation`, holds the core `d` that runs the invoked thread in the
kernel and takes the thread off it before the invocation reads or writes the
thread's registers: `d`'s entry has saved them into the TCB, the thread is
enqueued again and `d` switches to its idle thread.

This kernel's syscall entry does the same in two halves under one hold of the
kernel-entry lock.  Before its step the HAL stalls each other core holding a
thread the invocation names (`Concurrency.stallRegisterTargets`): it waits
until the core is out of user mode, so the frame in the core's in-flight slot
is the thread's and stays put while the lock is held.  The step's first stage
is then `d`'s own save, run here on `d`'s captured frame:

1. the thread, if current on `d`, is taken off it and enqueued on `d` again,
   which is flagged to choose again (as the affinity change's vacate);
2. the frame is saved into the thread's TCB, restarted at the faulting
   instruction (`RegisterFile.faultIp`, the `SVC` the core was waiting to
   run) when it was taken by a syscall, as `d`'s own entry rewinds it
   (`saveVacatedFrameOnCore`), and as it stands otherwise; a frame the core's
   last restore installed and it has not resumed is the saved context
   already, and is not written back;
3. `d`'s resident record is cleared: `d` holds no thread's registers.

The thread is then held by no core but the executing one, so the invocation
reads and writes its saved context and no other core's bank
(`Lifecycle.TcbRegisters`).  When `d` takes the lock its entry finds no
current and no resident thread, saves nothing and chooses again.

The stage takes what the HAL hands it as it stands: a core that is the
executing one, holds no thread, holds its idle thread, or holds a thread
another core runs is left alone, and a frame that was not taken from user
mode is not saved.
-/

namespace SeLe4n.Kernel.Architecture.StalledFrameSave

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **The thread whose registers core `d` holds**: its current thread, else
the thread its last restore resumed. -/
noncomputable def stallHolderOf? (st : SystemState) (d : CoreId) : Option SeLe4n.ThreadId :=
  match st.scheduler.currentOnCore d with
  | some t => some t
  | none => st.machine.residentOnCore d

/-- **What the HAL captured from a stalled core** (`Platform.FFI.ffiStallAndCapture`):
`0` nothing (the core was not stalled), `1` a frame taken by an exception
other than a syscall, `2` a frame taken by a syscall, `3` the frame the core's
last restore installed, which it has not yet resumed (its thread's saved
context, word for word). -/
abbrev CaptureKind := UInt64

/-- **The context a captured frame saves**: restarted at its faulting
instruction (`RegisterFile.faultIp`) when it was taken by a syscall, so the
thread re-issues the syscall it was waiting to run, as `d`'s own entry would
(`restartAtSvc`); as it stands otherwise. -/
noncomputable def stalledContext (rf : SeLe4n.RegisterFile) (kind : CaptureKind) : SeLe4n.RegisterFile :=
  if kind = 2 then { rf with pc := rf.faultIp } else rf

/-- **Take `t` off core `d`**: the slot emptied, `d` flagged to choose again,
and `t` enqueued on `d` (the affinity change's vacate and requeue on one
core). -/
noncomputable def vacateStalledCore (st : SystemState) (d : CoreId) (t : SeLe4n.ThreadId) :
    SystemState :=
  requeueVacatedOnNewHome
    { st with scheduler := (st.scheduler.setCurrentOnCore d none).markReschedulePendingOnCore d }
    t d true

/-- **Core `d`'s save, on the frame `rf` captured from it**, run by core `e`
(see the module docstring).  A frame the core's last restore installed is its
thread's saved context already, so nothing is written but the vacate and the
residency. -/
noncomputable def saveStalledFrame (st : SystemState) (e d : CoreId) (rf : SeLe4n.RegisterFile)
    (kind : CaptureKind) : SystemState :=
  if d = e ∨ kind = 0 ∨ 3 < kind then st
  else if ¬ trapFromEl0 rf then st
  else
    match stallHolderOf? st d with
    | none => st
    | some t =>
      if t = idleThreadId d then st
      else if (Concurrency.allCores.any fun c =>
          decide (c ≠ d) && st.scheduler.currentOnCore c == some t) then st
      else
        match st.getTcb? t with
        | none => st
        | some _ =>
          let st1 := if st.scheduler.currentOnCore d = some t then vacateStalledCore st d t else st
          let st2 := if kind = 3 then st1 else st1.updateTcb t fun tcb =>
            { tcb with registerContext := stalledContext rf kind }
          { st2 with machine := st2.machine.setResidentOnCore d none }

/-- **A core code**: `0` names no core, `core + 1` names `core`. -/
noncomputable def coreOfCode? (code : UInt64) : Option CoreId :=
  if h : code ≠ 0 ∧ code.toNat - 1 < Concurrency.numCores then
    some ⟨code.toNat - 1, h.2⟩
  else none

/-- **One stalled core's save**, named by its code (`0` none). -/
noncomputable def saveStalledFrameOfCode (st : SystemState) (e : CoreId) (code : UInt64)
    (frame : Option InFlightContext) (kind : CaptureKind) : SystemState :=
  match coreOfCode? code, frame with
  | some d, some ic => saveStalledFrame st e d ic.snapshot kind
  | _, _ => st

/-- **The stalled cores' saves**: up to two cores (an invocation names at most
two threads), each a core code (`0` none, `core + 1`) with the frame captured
from it and what the capture was. -/
noncomputable def saveStalledFrames (st : SystemState) (e : CoreId)
    (code₀ : UInt64) (f₀ : Option InFlightContext) (k₀ : CaptureKind)
    (code₁ : UInt64) (f₁ : Option InFlightContext) (k₁ : CaptureKind) : SystemState :=
  saveStalledFrameOfCode (saveStalledFrameOfCode st e code₀ f₀ k₀) e code₁ f₁ k₁

end SeLe4n.Kernel.Architecture.StalledFrameSave
