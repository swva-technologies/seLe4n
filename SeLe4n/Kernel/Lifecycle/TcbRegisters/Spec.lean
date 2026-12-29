-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.UserContext.Spec
import SeLe4n.Kernel.Architecture.SyscallArgDecode
import SeLe4n.Kernel.IPC.CrossCore.Restart
import SeLe4n.Kernel.IPC.CrossCore.LongSendInPlace

/-!
# Reading and writing another thread's registers (WS-SX SX74.1)

seL4's `seL4_TCB_ReadRegisters`, `seL4_TCB_WriteRegisters` and
`seL4_TCB_CopyRegisters` (17.0.0 `tcb.c`, labels 2 to 4), on the registers in
seL4's order (`Architecture.UserContext`).

**Where a thread's registers are.**  In its saved context.  A thread current
or resident on another core `d` has its live registers in `d`'s in-flight
frame, so the syscall entry first stalls `d` and runs `d`'s save on the
captured frame (`Architecture.StalledFrameSave`, seL4's `remoteTCBStall`):
the thread leaves `d` and its frame is in its saved context before the
operation runs.  A thread another core still holds here is refused
`.illegalState` (`heldElsewhere`), fail-closed: the entry's stall leaves none,
and a write to a context another core is about to resume would be lost.  The
caller is held by no other core, and the entry saved its registers.

**The reply.**  `ReadRegisters` answers in seL4's message: the badge register
`0`, the message info's length the registers written, user register `i` in
message register `i`, the first four in `x2`-`x5` and the rest in the
caller's IPC buffer (`ipcBuffer[i + 1]`, the overflow slot `i - 4`); with no
IPC buffer only the first four.  All of it only for a caller that trapped with
`Call` (seL4's `if (call)`).
-/

namespace SeLe4n.Kernel.Lifecycle.TcbRegisters

open SeLe4n.Model
open SeLe4n.Kernel.Architecture.UserContext
open SeLe4n.Kernel.Architecture.SyscallArgDecode
open SeLe4n.Kernel.Concurrency (CoreId)

/-- Whether a core of `cores` other than `c` holds thread `tid`: it is current
there, or that core's bank still holds it.  Read off the cores' thread codes,
so nothing is built. -/
def heldElsewhereOver (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) :
    List CoreId → Bool
  | [] => false
  | d :: ds =>
    (d != c && (SeLe4n.ThreadId.linkIs (st.scheduler.currentCode.get d) tid ||
      SeLe4n.ThreadId.linkIs (st.machine.residentCode.get d) tid)) ||
    heldElsewhereOver st c tid ds

/-- **Whether a core other than `c` holds `tid`'s registers**: the thread is
current on it, or its bank still holds the thread. -/
@[inline] def heldElsewhere (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId) : Bool :=
  heldElsewhereOver st c tid Concurrency.allCores

/-- **A thread's saved registers** (the default file for a key that holds no
thread, which no caller passes: each operation checks its threads first). -/
def contextOf (st : SystemState) (tid : SeLe4n.ThreadId) : SeLe4n.RegisterFile :=
  match st.getTcb? tid with
  | some t => t.registerContext
  | none => default

/-- **A thread's saved registers rewritten by `f`.** -/
noncomputable def writeContext (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) : SystemState :=
  st.updateTcb tid fun t => { t with registerContext := f t.registerContext }

/-- **Message word `k` of the caller's message** (seL4's `getSyscallArg`): the
first four in `x2`-`x5` of its saved context, the rest in its IPC buffer's
overflow slots (`0` where the buffer does not resolve, which the length clamp
at entry already rules out). -/
noncomputable def messageWordOf (st : SystemState) (caller : SeLe4n.ThreadId) (k : Nat) : UInt64 :=
  if k < 4 then
    match st.getTcb? caller with
    | some t => t.registerContext.word (2 + k)
    | none => 0
  else overflowWordAt st caller (k - 4)

/-- **The length of the caller's message as seL4 reads it**
(`handleInvocation`): `len`, clamped to the four inline message registers
when the caller has no IPC buffer to hold the rest (`lookupIPCBuffer`, read
in continuation form so nothing is built). -/
def messageLengthOf (st : SystemState) (caller : SeLe4n.ThreadId) (len : Nat) : Nat :=
  match st.getTcb? caller with
  | some t =>
    Architecture.IpcBufferRead.bufferFrameBaseK st false t.ipcBufferCap t.ipcBuffer
      (fun _ => min len 4) (fun _ => len)
  | none => min len 4

/-- The message-info word of a kernel reply of `len` registers, no
capabilities, label `0` (seL4's `seL4_MessageInfo_new(0, 0, 0, len)`): the
length field alone, `len` being at most the 36 user registers. -/
@[inline] def replyInfoWord (len : Nat) : UInt64 := len.toUInt64

/-- **The caller's registers after `ReadRegisters`'s reply** of the first `n`
user registers of `src`, `len` of them delivered: `x0` zeroed, the message
info in `x1`, user register `i < min n 4` in `x2 + i` (seL4's frame registers
`FaultIP`, `SP_EL0`, `SPSR_EL1` and `X0` come first). -/
@[inline] def readRegistersReplyFile (rf : SeLe4n.RegisterFile) (n len : Nat)
    (src : SeLe4n.RegisterFile) : SeLe4n.RegisterFile :=
  { rf with x0 := 0, x1 := replyInfoWord len,
            x2 := if 0 < n then src.faultIp else rf.x2,
            x3 := if 1 < n then src.sp else rf.x3,
            x4 := if 2 < n then src.pstate else rf.x4,
            x5 := if 3 < n then src.x0 else rf.x5 }

/-- **The reply's overflow words**: user register `i + 4` of `src` recorded as
a user-word store at overflow slot `i` of thread `r`'s buffer, word by word,
for `n` slots from `i`, up to the first slot that does not resolve. -/
noncomputable def readOverflowStore (S : SystemState) (r : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) : Nat → Nat → SystemState
  | _, 0 => S
  | i, n + 1 =>
    match overflowSlotOf S r i with
    | some pa => readOverflowStore
        (S.recordPhysicalWrite (.storeUserWord pa (userRegister src (i + 4)))) r src (i + 1) n
    | none => S

/-- **`ReadRegisters`'s reply** to `caller` of the first `n` registers of
`src` (see the module docstring). -/
noncomputable def readRegistersReply (st : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) : SystemState :=
  match st.getTcb? caller with
  | none => st
  | some t =>
    if !t.trappedCall then st
    else
      let hasBuffer := (Architecture.IpcBufferRead.lookupIPCBuffer true st t).isSome
      let len := if hasBuffer then n else min n 4
      let st1 := readOverflowStore st caller src 0 (n - 4)
      st1.updateTcb caller fun t' =>
        { t' with registerContext := readRegistersReplyFile t'.registerContext n len src }

/-- **seL4's `suspend`, as an option**: the thread suspended when `b` holds, the
state as it is otherwise.  The suspend never refuses a thread
(`suspendThreadOnCore_total`); a refusal would leave the state. -/
noncomputable def suspendIf (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : CoreId) : SystemState :=
  if b then
    match Lifecycle.Suspend.suspendThreadOnCore st vtid c with
    | .ok (st', _) => st'
    | .error _ => st
  else st

/-- **seL4's `restart`, as an option** (`Lifecycle.Suspend.restartThreadOnCore`). -/
noncomputable def restartIf (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : CoreId) : SystemState :=
  if b then
    match Lifecycle.Suspend.restartThreadOnCore st vtid c with
    | .ok (st', _) => st'
    | .error _ => st
  else st

/-- **seL4's `ReadRegisters`** of thread `vtid` on the executing core `c`
(`decodeReadRegisters`, `invokeTCB_ReadRegisters`): refused
`.illegalState` when the thread is the caller; the source suspended first
when the flag asks; then the reply.  A core with no current thread has no
caller (`.illegalState`); a target that is no thread `.invalidCapability 0`. -/
noncomputable def readRegistersOnCore (vtid : SeLe4n.ValidThreadId) (args : ReadRegistersArgs)
    (c : CoreId) (st : SystemState) : Except KernelError SystemState :=
  match st.scheduler.currentOnCore c with
  | none => .error .illegalState
  | some caller =>
    match st.getTcb? vtid.val with
    | none => .error (.invalidCapability 0)
    | some _ =>
      if vtid.val = caller then .error .illegalState
      else if heldElsewhere st c vtid.val then .error .illegalState
      else
        let st1 := suspendIf args.suspendSource st vtid c
        .ok (readRegistersReply st1 caller (contextOf st1 vtid.val) args.count.toNat)

/-- **seL4's `WriteRegisters`** of thread `vtid` on the executing core `c`
(`decodeWriteRegisters`, `invokeTCB_WriteRegisters`): refused
`.illegalState` when the thread is the caller; its first
`count` registers (at most 36, `decodeWriteRegistersArgs`) set from message words `2, 3, …` with `SPSR_EL1`
sanitised and its program counter set to the restart PC written
(`writeUserRegisters`); then restarted when the flag asks. -/
noncomputable def writeRegistersOnCore (vtid : SeLe4n.ValidThreadId) (args : WriteRegistersArgs)
    (c : CoreId) (st : SystemState) : Except KernelError SystemState :=
  match st.scheduler.currentOnCore c with
  | none => .error .illegalState
  | some caller =>
    match st.getTcb? vtid.val with
    | none => .error (.invalidCapability 0)
    | some _ =>
      if vtid.val = caller then .error .illegalState
      else if heldElsewhere st c vtid.val then .error .illegalState
      else
        let n := args.count.toNat
        let st1 := writeContext st vtid.val fun rf =>
          writeUserRegisters rf n fun i => messageWordOf st caller (i + 2)
        .ok (restartIf args.resumeTarget st1 vtid c)

/-- **The register bank of core `c`, rewritten by `f` when `tid` runs there.**
The running thread's registers live in its core's bank until the core saves
them, so a write to a running thread's saved context reaches the bank too, or
the commit, which stages only the return window, would resume the thread from
the registers it had before the write. -/
noncomputable def writeRunningBank (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) : SystemState :=
  if st.scheduler.currentOnCore c = some tid then
    { st with machine := st.machine.modifyRegsOnCore c f }
  else st

/-- **seL4's `CopyRegisters`** from thread `src` to thread `dest` on the
executing core `c` (`decodeCopyRegisters`, `invokeTCB_CopyRegisters`): the
source suspended and the target restarted when the flags ask, in that order;
then the frame registers copied (and the target's program counter set to its
restart PC) and the general-purpose ones, as the flags ask, into the target's
saved context and, while the target runs on `c`, into `c`'s bank
(`writeRunningBank`).  The target may be the caller, whose core is then marked
to reschedule (seL4's `rescheduleRequired`). -/
noncomputable def copyRegistersOnCore (dest src : SeLe4n.ValidThreadId) (args : CopyRegistersArgs)
    (c : CoreId) (st : SystemState) : Except KernelError SystemState :=
  match st.scheduler.currentOnCore c with
  | none => .error .illegalState
  | some caller =>
    match st.getTcb? dest.val, st.getTcb? src.val with
    | none, _ => .error (.invalidCapability 0)
    | some _, none => .error (.invalidCapability 1)
    | some _, some _ =>
      if heldElsewhere st c src.val || heldElsewhere st c dest.val then
        .error .illegalState
      else
        let st2 := restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c
        let f := fun rf =>
          copyUserRegisters (contextOf st2 src.val) rf args.transferFrame args.transferInteger
        let st3 := writeContext (writeRunningBank st2 c dest.val f) dest.val f
        .ok (if dest.val = caller then st3.markReschedulePendingOnCore c else st3)

end SeLe4n.Kernel.Lifecycle.TcbRegisters
