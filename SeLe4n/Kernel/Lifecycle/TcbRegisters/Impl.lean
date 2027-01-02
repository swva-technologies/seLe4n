-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.TcbRegisters.Spec
import SeLe4n.Kernel.API

/-!
# Which cores the syscall entry stalls (WS-SX SX74.1)

seL4 stalls the core running the invoked thread at the head of
`decodeTCBInvocation` (`remoteTCBStall`).  The syscall entry does it before
its step, under the kernel-entry lock: it reads off the state, without
writing it, the other core holding each thread a `ReadRegisters`,
`WriteRegisters` or `CopyRegisters` names, and the HAL stalls those cores and
captures their frames for the step's first stage
(`Architecture.StalledFrameSave`).

The reading decides nothing the transition relies on.  A core it misses
leaves its thread held, and the operation refuses it fail-closed
(`heldCoreOf?`); a core it names needlessly has its thread taken off it and
saved, which is a preemption.  So it carries no proof, only the obligation
every compiled entry path has: it allocates nothing.  It reads codes and
words, and every lookup hands its answer to a continuation.
-/

namespace SeLe4n.Kernel.Lifecycle.TcbRegisters

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- The code (`0` none, `d + 1`) of the first core of `cores` other than `e`
whose current or resident thread is the thread with object word `w`. -/
def heldCoreCodeOver (st : SystemState) (e : CoreId) (w : UInt32) : List CoreId → UInt64
  | [] => 0
  | d :: ds =>
    if d ≠ e && w != 0 && (st.scheduler.currentCode.get d == w ||
        st.machine.residentCode.get d == w) then
      d.val.toUInt64 + 1
    else heldCoreCodeOver st e w ds

/-- The core other than `e` holding the TCB named by object `oid`, as a code
(`0` when `oid` is no TCB or no other core holds it). -/
@[inline] def heldCoreCodeOfObj (st : SystemState) (e : CoreId) (oid : SeLe4n.ObjId) : UInt64 :=
  match st.getObject? oid with
  | some (.tcb _) => heldCoreCodeOver st e oid.word Concurrency.allCores
  | _ => 0

/-- **The cores to stall for a register operation**, packed as two core codes
(`code₀ ||| code₁ <<< 8`): the core holding the invoked thread, and for a
`CopyRegisters` the core holding the source named by extra capability `0`.
`x0` and `x1` are the trapped capability pointer and message info, and
`bytes`/`count` the entry words the HAL captured from the caller's IPC buffer
(`IpcBufferRead.syncedWordLoop`).  `0` for every other syscall. -/
def registerStallCodes (st : SystemState) (e : CoreId) (x0 x1 : UInt64) (bytes : ByteArray)
    (count : UInt64) : UInt64 :=
  let label := x1 >>> 12
  if label = 2 || label = 3 || label = 4 then
    let caller := st.scheduler.currentCode.get e
    if caller = 0 then 0
    else
      let callerTid : SeLe4n.ThreadId := ⟨caller⟩
      resolveCallerCapSlotK callerTid (SeLe4n.CPtr.ofWord x0) none st (fun _ => 0)
        fun _ _ _ oid =>
          let c₀ := heldCoreCodeOfObj st e oid
          if label = 4 && (x1 >>> 7) &&& 3 != 0 then
            match st.getObject? callerTid.toObjId with
            | some (.tcb callerTcb) =>
              Architecture.IpcBufferRead.bufferFrameBaseK st false callerTcb.ipcBufferCap
                callerTcb.ipcBuffer (fun _ => c₀) fun base =>
                  let pa := base.word + 122 * 8
                  let srcAddr := Architecture.IpcBufferRead.syncedWordLoop bytes pa 0 count
                  resolveCallerCapSlotK callerTid (SeLe4n.CPtr.ofWord srcAddr) none st
                    (fun _ => c₀) fun _ _ _ srcId =>
                      c₀ ||| (heldCoreCodeOfObj st e srcId <<< 8)
            | _ => c₀
          else c₀
  else 0

end SeLe4n.Kernel.Lifecycle.TcbRegisters
