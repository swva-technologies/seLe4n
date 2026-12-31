-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.Object.CapArray

namespace SeLe4n.Model

structure TCB where
  tid : SeLe4n.ThreadId
  priority : SeLe4n.Priority
  domain : SeLe4n.DomainId
  /-- The thread's five capability slots, seL4-MCS's `tcbCTable`,
      `tcbVTable`, `tcbBuffer`, `tcbFaultHandler` and `tcbTimeoutHandler`:
      slot 0 holds the capability to its CSpace root, slot 1 the capability to
      its VSpace root (`TCB.cspaceRootSlot`, `TCB.vspaceRootSlot`), read
      through `TCB.cspaceRoot` and `TCB.vspaceRoot`, slot 2 the capability to
      the frame of its IPC buffer (`TCB.ipcBufferSlot`), slot 3 the capability
      to the endpoint its faults are sent to (`TCB.faultHandlerSlot`), which
      `TCB_SetSpace` copies in, and which fault delivery reads, and slot 4 the
      capability to the endpoint its timeout faults are sent to
      (`TCB.timeoutHandlerSlot`), which `TCB_SetTimeoutEndpoint` copies in.
      Held as a CNode's slots are (`CNode.caps`): five slots of eight machine
      words, read through the `TCB.spaceCells` view and written in place, so
      filling, emptying or copying a slot builds nothing.  An empty root slot
      reads as the sentinel root, an empty handler slot as no handler. -/
  spaceCaps : CapArray 5 := CapArray.empty 5 (SeLe4n.WordArray.fits_of_lt (by decide))
  /-- The derivation links of the five slots, `slotLinkWords` words per slot in
      the layout of a CNode's `links` (parent, first child, next and previous
      sibling, each an object word and a slot word, a word of 0 meaning no
      link), unboxed (`WordArray`).  The default is made at its full size by
      the carve's zero fill (`WordArray.zerosW`). -/
  spaceLinks : {a : WordArray // a.bytes.size = 8 * (slotLinkWords * 5)} :=
    ⟨WordArray.zerosW 320 320 SeLe4n.WordArray.fits_320, WordArray.zerosW_spaceLinks_size⟩
  ipcBuffer : SeLe4n.VAddr
  /-- WS-ZA ZA4.7: the object word of the thread's IPC state, read with
      `ipcStateCode` through `TCB.ipcState` and written with it through
      `TCB.setIpcState` (`ThreadIpcState.objectCode`).  Two words rather than
      a `ThreadIpcState` field, so a block or a rendezvous writes scalars
      instead of a fresh constructor cell. -/
  ipcObjectCode : UInt32 := 0
  /-- V8-G1: Explicit lifecycle state. Default `.Inactive` for freshly created
      threads; set to `.Ready` when enqueued, `.Running` when dispatched. -/
  threadState : ThreadState := .Inactive
  /-- M-04/WS-E6: Remaining time-slice ticks before preemption. Reset to the
      scheduler's own `configDefaultTimeSlice` on expiry. Default value matches seL4's CONFIG_TIMER_TICK_MS-based
      quantum.  A machine word, as seL4's `tcbTimeSlice`. -/
  timeSlice : UInt64 := 5
  /-- WS-F1: Pending IPC message for transfer during endpoint rendezvous.
      Stored in the sender's TCB while blocked; transferred to the receiver
      on handshake/dequeue. `none` = no pending message. -/
  pendingMessage : Option IpcMessage := none
  /-- WS-H12c/H-03: Per-TCB register save area. The scheduler saves the
      outgoing thread's machine registers here on dispatch and restores
      the incoming thread's context from here. Zero-initialized by default.
      See `contextMatchesCurrent` in `Scheduler/Invariant.lean`. -/
  registerContext : SeLe4n.RegisterFile := default
  /-- R7-D/L-06: Object ID of the bound notification object.
      In seL4, a thread may bind one notification object. Signals on the bound
      notification can wake the thread when it is waiting on an endpoint.
      `none` = no bound notification.  WS-ZA ZA5.2: stored as one word, as
      seL4 stores the pointer: the notification's id, `0` for none (the
      reserved id names no object; a bind refuses it), read through the view
      `TCB.boundNotification` (`SeLe4n.ObjId.ofLinkCode`), so a bind writes no
      `some` cell and a read makes no arithmetic. -/
  boundNotificationCode : UInt32 := 0
  /-- WS-Z Z1-J: Scheduling context binding. Determines whether this thread
      uses legacy TCB scheduling fields or a first-class SchedContext object.
      Default `.unbound` preserves backward compatibility.  WS-ZA ZA5.2: stored
      as its two scalar codes (`SchedContextBinding.scCode`, `.ownerCode`) and
      read through the view `TCB.schedContextBinding`, so a bind or a donation
      writes no constructor cell. -/
  scBindingScCode : UInt32 := 0
  /-- The owner word of the binding's code (`SchedContextBinding.ownerCode`). -/
  scBindingOwnerCode : UInt32 := 0
  /-- D2-A: Maximum Controlled Priority (MCP) ceiling. The maximum priority this
      thread can assign to other threads (or itself) via `setPriority`. seL4
      convention: `setPriority newPrio` requires `newPrio ≤ caller.mcp`.
      Default is maximum priority (0xFF = no restriction).

      L-12/AH5-C: **Design rationale — maximally permissive MCP default**.
      Default `0xFF` (255) allows any priority to be assigned without MCP
      restriction. This is safe because `setPriorityOnCore` (PriorityManagementPerCore.lean)
      enforces `newPrio ≤ caller.mcp` at the operation level — the target's own
      MCP is irrelevant to the authority check.

      seL4 divergence: seL4 uses a restrictive default (0), requiring explicit
      MCP elevation before priority assignment. seLe4n's permissive default
      simplifies boot configuration: all threads can be assigned any priority
      without a separate MCP initialization step.

      Production recommendation: set explicit MCP values during system
      initialization to enforce least-privilege priority assignment. -/
  maxControlledPriority : SeLe4n.Priority := ⟨0xFF⟩
  /-- WS-SM SM5.B.4 (WS-SM SM5
      §3.2 / §5 SM5.B.4): CPU affinity — the core this thread is bound to.
      `none` means *unbound*: the thread is homed on the boot core
      (`determineTargetCore`), where the placement invariant keeps it; `some c`
      pins the thread to core `c`.

      Default `none` is the pre-SMP-compatible value: every thread constructed
      without an explicit affinity is unbound, so the per-core
      `switchToThreadOnCore` reject-remote gate (SM5.B.4) never fires for it
      and the single-core boot trace stays byte-identical.

      `switchToThreadOnCore` (`Scheduler/Operations/Selection.lean`) rejects a
      switch onto any core other than this affinity with
      `KernelError.threadOnDifferentCore` (Theorem 3.2.3): migration is a
      separate, explicit operation, never implicit in a context switch.  The
      field is introduced at SM5.B (rather than the plan's nominal SM5.C.7
      slot) because SM5.B.4's reject-remote semantics structurally requires a
      per-thread core binding — it cannot be expressed as a non-vacuous
      theorem without it.  SM5.C will add the `setThreadCpuAffinity` capability
      operation (SM5.C.8) and the boot-time default-affinity wiring
      (SM5.C.9). -/
  cpuAffinity : Option SeLe4n.Kernel.Concurrency.CoreId := none
  /-- WS-SM Reply objects (seL4-MCS): link to the first-class `Reply` object
      that records this thread's outstanding `Call`.  Mirrors seL4's
      `tcb->tcbReply`.  Set when the thread issues a `Call` (carried unchanged
      through the `blockedOnCall → blockedOnReply` transition); cleared when the
      reply is delivered/consumed.

      Stored on the TCB rather than inside the `blockedOnReply` `ipcState`
      payload so the `ThreadIpcState` arity is unchanged — the dozens of
      exhaustive `match`/`cases` over `ThreadIpcState` stay byte-for-byte intact,
      and `{ tcb with … }` record updates that touch `ipcState` do not have to
      thread a reply id.  This is also the seL4-faithful layout (the kernel links
      a thread to its reply via `tcb->tcbReply`, not via the blocking-state word).

      `none` = no outstanding reply object.  The default keeps every existing TCB
      construction and the boot trace byte-identical.

      WS-ZA ZA4.7: stored as a scalar code (`SeLe4n.ReplyId.linkCode`) and read
      through the derived view `TCB.replyObject`, so linking a reply builds no
      cell. -/
  replyObjectCode : UInt32 := 0
  /-- WS-SM SM6.D (faithful seL4-MCS, server-first receive): the Reply object a
      *server* supplied on its `Recv` while no caller was yet queued.  Stashed here
      when the server blocks on receive (`.blockedOnReceive`) so that a later `Call`
      that rendezvouses with this waiting server can be linked to the reply object
      (`linkCallerReply caller rid`), then cleared.  Distinct from `replyObject`
      (this thread's *own* outstanding-Call reply): `pendingReceiveReply` is the
      reply object this thread, acting as a server, will hand to the *next* caller.
      `none` = the server provided no reply object (a plain receive that cannot
      answer a Call).  Default keeps every existing construction + boot trace
      byte-identical.

      WS-ZA ZA4.7: stored as a scalar code and read through the derived view
      `TCB.pendingReceiveReply`. -/
  pendingReceiveReplyCode : UInt32 := 0
  /-- WS-RR RR4: **the fault this thread is blocked on** — seL4's `tcbFault`.

      Set by the fault-delivery transition (`Kernel.faultDeliverOnCore`) at the
      moment the faulting thread blocks on its handler's endpoint, and cleared
      by the fault reply that answers it, exactly as seL4 sets `tcbFault` in
      `sendFaultIPC` and clears it in `doReplyTransfer`.

      It has to be on the TCB, not a parameter, because the reply arrives as a
      *separate syscall made by the handler*: nothing on that path knows which
      fault it is answering unless the faulted thread carries it.  And the
      answer decides the semantics — seL4's `handleFaultReply` switches on
      `receiver->tcbFault` to choose between a bare resume (VM and cap faults),
      a register-installing restart (unknown syscall, user exception) and
      leaving the thread `.Inactive`.

      `none` = the thread has no outstanding fault, seL4's
      `seL4_Fault_NullFault`.  The default keeps every existing TCB
      construction and the boot trace byte-identical.

      WS-ZA ZA6.31: stored as plain words (`ThreadFaultWords`), one scalar
      field each, and read through the decoded view `TCB.pendingFault`, so a
      fault entry records the fault and a resume or reply retires it without
      building a cell.  The kind code (`0`: no fault): -/
  faultKind : Nat := 0
  /-- The fault's flag word (`ThreadFaultWords.flag`). -/
  faultFlag : Bool := false
  /-- The fault's first word (`ThreadFaultWords.word0`). -/
  faultWord0 : UInt64 := 0
  /-- The fault's second word (`ThreadFaultWords.word1`). -/
  faultWord1 : UInt64 := 0
  /-- A capability fault's lookup failure's first word
      (`ThreadFaultWords.lookup`); `faultWord1` is its second. -/
  faultLookup : UInt64 := 0
  /-- **WS-BP BP7.9: the thread's saved FP/SIMD context** — `v0`–`v31`, `FPCR`,
      `FPSR`.  Authoritative whenever no core's registers hold the thread's live
      values (`MachineState.fpOwner`); while one does, this copy may be stale and
      is brought up to date when that core releases the thread
      (`Architecture.fpReleaseOnCore`).  Erased by `projectKernelObject`, like
      `registerContext`: it is the thread's own state, and the lazy switch is
      what keeps any other thread from reading it.  Zero for a fresh thread. -/
  fpContext : SeLe4n.FpContext := default
  /-- The predecessor in the wait queue this thread is on, as a link word (the
      thread's id, `SeLe4n.ThreadId.linkCode`), read through `TCB.waitPrev`
      (WS-WQ).  A wait queue is a ring in priority order, first come within a
      priority (seL4-MCS's `tcbAppend`): its owner keeps one word, the first
      waiter, and the first waiter's predecessor is the last.  Meaningful only
      while the thread's IPC state names the queue it is on. -/
  waitPrevWord : UInt32 := 0
  /-- The successor in the wait queue (see `waitPrevCode`); the last waiter's
      successor is the first. -/
  waitNextWord : UInt32 := 0
  /-- WS-ZA ZA4.5: the run queue this thread is on, as a word: core `c`'s
      index `c.val` while it is on `c`'s queue, and `numCores` (one past the
      last core) on none.  Core 0 is a core, so the word for none lies past
      the cores rather than at 0, and no reading adds or subtracts to decode
      it.  A thread is on at most one run queue, as in seL4, where `tcbQueued`
      is one flag and the links below are one set; the core word is what
      keeps one core's queue from reading another core's links. -/
  runCoreCode : Nat := SeLe4n.Kernel.Concurrency.numCores
  /-- The priority the thread is queued at.  Meaningful only while
      `runCoreCode` names a core; a thread leaving the queue keeps its last
      value. -/
  runPrio : SeLe4n.Priority := ⟨0⟩
  /-- WS-ZA ZA4.7: the state word of the thread's IPC state
      (`ThreadIpcState.stateCode`); see `ipcObjectCode`. -/
  ipcStateCode : UInt64 := 0
  /-- WS-ZA ZA4.7: the badge of the capability a blocked sender sent through,
      as a machine word (seL4's `blockingIPCBadge`); meaningful while
      `ipcBadged`.  A blocked sender keeps its message words in its saved
      registers and IPC buffer, read at the rendezvous
      (`blockedSenderMessage`), so what its capability contributed has to be
      kept on the thread: the capability is gone by then.  Read through
      `TCB.ipcBadgeView`. -/
  ipcBadge : UInt64 := 0
  /-- Whether the sending capability carried a badge. -/
  ipcBadged : Bool := false
  /-- WS-ZA ZA4.7: may a blocked sender's extra capabilities be transferred —
      its endpoint capability had the `Grant` right (seL4's
      `blockingIPCCanGrant`). -/
  ipcCanGrant : Bool := false
  /-- WS-ZA ZA4.7: a blocked sender's message is its fault (`pendingFault`)
      rather than its registers: set by fault delivery, cleared by every user
      send or call that blocks.  seL4 decides the same question at the
      rendezvous from `tcbFault`. -/
  ipcFaultSend : Bool := false
  /-- WS-ZA ZA5.11: **the thread's declassification provenance**, as plain
      words: eight tag words, the count of those in use and the saturated bit,
      read through `TCB.taintWords` (`SeLe4n.Kernel.TaintWords`) and written in
      place by the taint step.  A carved thread starts with scalar zeros, the
      empty taint, so a reused id names no provenance. -/
  taintTag0 : UInt64 := 0
  taintTag1 : UInt64 := 0
  taintTag2 : UInt64 := 0
  taintTag3 : UInt64 := 0
  taintTag4 : UInt64 := 0
  taintTag5 : UInt64 := 0
  taintTag6 : UInt64 := 0
  taintTag7 : UInt64 := 0
  /-- How many of the tag words are in use. -/
  taintCount : UInt64 := 0
  /-- Tainted by everything. -/
  taintSaturated : Bool := false
  /-- WS-ZA ZA6.6: **the scheduling context this thread has yielded to**,
      seL4-MCS's `tcb->tcbYieldTo`: the context's id itself, `0` for none (as
      seL4's `NULL`; id `0` is the reserved sentinel, so no link names it).
      The context names the thread back
      (`SchedContext.yieldFromCode`, `sc->scYieldFrom`); the two ends agree
      kernel-wide (`SystemState.yieldLinksAgree`).  A plain number in the
      thread's own record, as the binding codes are, so a write of the link
      allocates nothing.  A carved thread starts at `0`. -/
  yieldToCode : UInt32 := 0
  /-- May a blocked caller be linked to the receiver's reply object: its
      endpoint capability had the `GrantReply` right (seL4's
      `blockingIPCCanGrantReply`).  A call links its reply only under `Grant`
      or `GrantReply`; a fault sender records its handler capability's
      `Grant || GrantReply` here. -/
  ipcCanGrantReply : Bool := false
  /-- The previous run leader in the wait queue this thread is on, as a link
      word: the queue's waiters of one priority form a run, the first waiter
      of each run is its leader, and the leaders are linked in a ring of their
      own so an insert walks at most one leader a priority (WS-WQ,
      `WaitRing.insert`).  Meaningful only while the thread leads a run. -/
  runLeadPrevWord : UInt32 := 0
  /-- The next run leader in the wait queue (see `runLeadPrevCode`). -/
  runLeadNextWord : UInt32 := 0

/-! ### The wait-queue links as words

WS-WQ WQ3.2: each wait-queue link is stored as a 32-bit thread code, so a
prev/next pair fills one 8-byte slot of the TCB record.  The kernel reads a
link as the 64-bit word every queue routine works in: the code widened.  A
code is a thread id, and every thread id is below `maxObjects` (`2^16`), well
inside 32 bits, so the narrowing write loses nothing for a thread the store
holds (`TCB.waitWord_roundTrip`). -/

/-- The wait-queue predecessor's code, as a word. -/
@[inline] def TCB.waitPrevCode (t : TCB) : UInt32 := t.waitPrevWord
/-- The wait-queue successor's code, as a word. -/
@[inline] def TCB.waitNextCode (t : TCB) : UInt32 := t.waitNextWord
/-- The previous run leader's code, as a word. -/
@[inline] def TCB.runLeadPrevCode (t : TCB) : UInt32 := t.runLeadPrevWord
/-- The next run leader's code, as a word. -/
@[inline] def TCB.runLeadNextCode (t : TCB) : UInt32 := t.runLeadNextWord

/-- WS-WQ WQ3.3: **the run queue shares the wait pair**, as seL4-MCS's
`tcbSchedPrev`/`tcbSchedNext` are `tcbEPPrev`/`tcbEPNext`: a thread queued to
run is ready, a thread on a wait ring is blocked, so no thread is on both, and
one pair serves whichever queue the thread is on.  The thread before it in its
ready queue, read while `runCoreCode` names a core. -/
@[inline] def TCB.runPrevCode (t : TCB) : UInt32 := t.waitPrevCode
/-- The thread after it in its ready queue (see `TCB.runPrevCode`). -/
@[inline] def TCB.runNextCode (t : TCB) : UInt32 := t.waitNextCode

/-- A word below `2^32` narrowed to a code and widened back is itself. -/
theorem TCB.waitWord_roundTrip {v : UInt64} (h : v.toNat < 2 ^ 32) :
    v.toUInt32.toUInt64 = v := by
  apply UInt64.toNat_inj.mp
  simp [Nat.mod_eq_of_lt h]

/-- WS-SX SX74.1: **the restart PC a fault records** — the thread's `FaultIP`
register, word 35 of its saved context.  seL4 keeps no fault IP beside the
register: its fault message and its fault reply read `getRestartPC`, so the
fault record reads the register rather than a copy taken when the fault was
recorded. -/
@[reducible, inline] def TCB.faultIp (t : TCB) : UInt64 := t.registerContext.faultIp

/-- WS-SX SX74.1: **the stack pointer a fault records** — the thread's `SP_EL0`
register, read rather than copied, as `TCB.faultIp`. -/
@[reducible, inline] def TCB.faultSp (t : TCB) : UInt64 := t.registerContext.sp

/-- WS-SX SX74.1: **the link register a fault records** — the thread's `x30`,
read rather than copied, as `TCB.faultIp`. -/
@[reducible, inline] def TCB.faultLr (t : TCB) : UInt64 := t.registerContext.x30

/-- WS-SX SX74.1: **the saved PSTATE and argument registers a fault records**
— the thread's `SPSR_EL1` and `x0`-`x7` registers, read rather than copied, as
`TCB.faultIp`.  seL4's fault message and its fault reply read the registers, so
a register written after the fault (`WriteRegisters`) is the one a resume or a
fault reply restarts with. -/
@[reducible, inline] def TCB.faultSpsr (t : TCB) : UInt64 := t.registerContext.pstate
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX0 (t : TCB) : UInt64 := t.registerContext.x0
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX1 (t : TCB) : UInt64 := t.registerContext.x1
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX2 (t : TCB) : UInt64 := t.registerContext.x2
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX3 (t : TCB) : UInt64 := t.registerContext.x3
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX4 (t : TCB) : UInt64 := t.registerContext.x4
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX5 (t : TCB) : UInt64 := t.registerContext.x5
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX6 (t : TCB) : UInt64 := t.registerContext.x6
@[reducible, inline, inherit_doc TCB.faultSpsr] def TCB.faultX7 (t : TCB) : UInt64 := t.registerContext.x7

/-- WS-ZA ZA6.31: **the thread's fault record, as the words it stores**.
Reducible, so a record update that leaves the fault
fields alone reads the old record by `rfl`. -/
@[reducible, inline] def TCB.faultWords (t : TCB) : ThreadFaultWords :=
  { kind := t.faultKind, flag := t.faultFlag, word0 := t.faultWord0, word1 := t.faultWord1,
    lookup := t.faultLookup, ip := t.faultIp, sp := t.faultSp, lr := t.faultLr,
    spsr := t.faultSpsr, x0 := t.faultX0, x1 := t.faultX1, x2 := t.faultX2,
    x3 := t.faultX3, x4 := t.faultX4, x5 := t.faultX5, x6 := t.faultX6, x7 := t.faultX7 }

/-- WS-ZA ZA6.31: the thread with its fault record's words written, each in
its own field.  Only the fault's own words are written: its context (`w.ip`,
`w.sp`, `w.lr`, `w.spsr`, `w.x0`-`w.x7`) is the thread's registers
(`TCB.faultIp` …), which the entry saved (WS-SX SX74.1). -/
@[reducible, inline] def TCB.withFaultWords (t : TCB) (w : ThreadFaultWords) : TCB :=
  { t with faultKind := w.kind, faultFlag := w.flag, faultWord0 := w.word0,
           faultWord1 := w.word1, faultLookup := w.lookup }

/-- WS-RR RR4 / WS-ZA ZA6.31: **the fault this thread is blocked on** —
seL4's `tcbFault`, decoded from the words the thread stores
(`TCB.faultWords`).  `none` is seL4's `seL4_Fault_NullFault`. -/
@[reducible] def TCB.pendingFault (t : TCB) : Option ThreadFault := t.faultWords.decode

/-- WS-ZA ZA6.31: the thread with its fault record written: the words of the
fault and its context, or, for no fault, the kind code cleared alone — the
other words are read only under a nonzero kind (`TCB.pendingFault_eq_none_iff`),
so clearing a record already clear rewrites nothing
(`TCB.setPendingFault_none_of_none`). -/
@[reducible, inline] def TCB.setPendingFault (t : TCB) : Option ThreadFault → TCB
  | none => { t with faultKind := 0 }
  | some tf => t.withFaultWords (ThreadFaultWords.ofFault tf.fault tf.context)

/-- The record written reads back its words, its context excepted: that is the
thread's registers (`TCB.faultIp` …), which the record does not write. -/
@[simp] theorem TCB.faultWords_withFaultWords (t : TCB) (w : ThreadFaultWords) :
    (t.withFaultWords w).faultWords =
      { w with ip := t.faultIp, sp := t.faultSp, lr := t.faultLr, spsr := t.faultSpsr,
               x0 := t.faultX0, x1 := t.faultX1, x2 := t.faultX2, x3 := t.faultX3,
               x4 := t.faultX4, x5 := t.faultX5, x6 := t.faultX6, x7 := t.faultX7 } :=
  rfl

@[simp] theorem TCB.withFaultWords_faultWords (t : TCB) : t.withFaultWords t.faultWords = t := rfl

/-- WS-ZA ZA6.31: **whether a thread carries a fault, asked of its kind code**
— the test an executable guard makes, so asking builds no decoded record. -/
theorem TCB.pendingFault_isNone (t : TCB) : t.pendingFault.isNone = !t.faultWords.isFault :=
  ThreadFaultWords.decode_isNone _

theorem TCB.pendingFault_isSome (t : TCB) : t.pendingFault.isSome = t.faultWords.isFault :=
  ThreadFaultWords.decode_isSome _

theorem TCB.pendingFault_eq_none_of_not_isFault {t : TCB} (h : t.faultWords.isFault = false) :
    t.pendingFault = none := by
  have := TCB.pendingFault_isNone t
  rw [h] at this
  exact Option.isNone_iff_eq_none.mp this

/-- **The fault context a thread's registers record** — its `FaultIP`,
`SP_EL0`, `x30`, `SPSR_EL1` and `x0`-`x7` (WS-SX SX74.1). -/
@[reducible] noncomputable def TCB.faultContext (t : TCB) : FaultContext :=
  { faultIP := t.faultIp, sp := t.faultSp, lr := t.faultLr, spsr := t.faultSpsr,
    x0 := t.faultX0, x1 := t.faultX1, x2 := t.faultX2, x3 := t.faultX3,
    x4 := t.faultX4, x5 := t.faultX5, x6 := t.faultX6, x7 := t.faultX7 }

/-- **A fault record written reads back**, with its context the thread's
registers (`TCB.faultContext`), which the record reads rather than stores
(WS-SX SX74.1). -/
@[simp] theorem TCB.pendingFault_setPendingFault (t : TCB) (x : Option ThreadFault) :
    (t.setPendingFault x).pendingFault =
      x.map fun tf => { tf with context := t.faultContext } := by
  cases x with
  | none => rfl
  | some tf =>
    obtain ⟨f, ctx⟩ := tf
    have h := ThreadFaultWords.decode_ofFault f t.faultContext
    cases f <;> exact h

/-- A thread holds no fault exactly when its kind code is `0`. -/
theorem TCB.pendingFault_eq_none_iff (t : TCB) : t.pendingFault = none ↔ t.faultKind = 0 :=
  ThreadFaultWords.decode_eq_none_iff_kind t.faultWords

/-- **Clearing a record already clear is the identity.** -/
theorem TCB.setPendingFault_none_of_none {t : TCB} (h : t.pendingFault = none) :
    t.setPendingFault none = t := by
  have hk := (TCB.pendingFault_eq_none_iff t).1 h
  cases t; simp only [TCB.setPendingFault] at hk ⊢; rw [hk]

/-- WS-ZA ZA5.11: the thread's taint words. -/
@[inline] def TCB.taintWords (t : TCB) : SeLe4n.Kernel.TaintWords :=
  { tag0 := t.taintTag0, tag1 := t.taintTag1, tag2 := t.taintTag2, tag3 := t.taintTag3,
    tag4 := t.taintTag4, tag5 := t.taintTag5, tag6 := t.taintTag6, tag7 := t.taintTag7,
    count := t.taintCount, saturated := t.taintSaturated }

/-- WS-ZA ZA5.11: the thread with its taint words written. -/
@[inline] def TCB.withTaintWords (t : TCB) (w : SeLe4n.Kernel.TaintWords) : TCB :=
  { t with taintTag0 := w.tag0, taintTag1 := w.tag1, taintTag2 := w.tag2,
           taintTag3 := w.tag3, taintTag4 := w.tag4, taintTag5 := w.tag5,
           taintTag6 := w.tag6, taintTag7 := w.tag7, taintCount := w.count,
           taintSaturated := w.saturated }

@[simp] theorem TCB.taintWords_withTaintWords (t : TCB) (w : SeLe4n.Kernel.TaintWords) :
    (t.withTaintWords w).taintWords = w := rfl

@[simp] theorem TCB.withTaintWords_taintWords (t : TCB) : t.withTaintWords t.taintWords = t := rfl

/-- WS-ZA ZA5.11: **discharges "this write keeps the thread's taint words"** —
the obligation every thread write that is not the taint step owes, since a
thread's taint words are one of its table back-links
(`KernelObject.tableBackLinks`).  A record update leaving them alone closes by
`rfl`; a generic update closes by the hypothesis its own caller supplied. -/
macro "taint_words_kept" : tactic =>
  `(tactic| first
    | rfl
    | (intro _; rfl)
    | assumption
    | (intro _; split <;> rfl)
    | (intro _; dsimp only; split <;> rfl)
    | (simp_all [TCB.taintWords, Notification.taintWords]; done)
    | (intro _; simp_all [TCB.taintWords, Notification.taintWords]; done))

/-- Closes `(f x).yieldToCode = x.yieldToCode` (or its `∀ x` form) for a TCB
update that writes no yield link (WS-ZA ZA6.6): by definition, by assumption,
through a case split of the update, or by simplification. -/
macro "yield_code_kept" : tactic =>
  `(tactic| first
    | rfl
    | (intro _; rfl)
    | assumption
    | (intro _; split <;> rfl)
    | (intro _; dsimp only; split <;> rfl)
    | (simp_all; done)
    | (intro _; simp_all; done))

/-! ### A thread's slots (seL4's `tcbCTable`, `tcbVTable`, `tcbBuffer`, `tcbFaultHandler` and `tcbTimeoutHandler`)

A thread holds its CSpace and VSpace roots as capabilities in two slots of its
own (`TCB.spaceCells`), slot 0 the CSpace root and slot 1 the VSpace root, in
slot 2 the capability to its IPC buffer's frame, in slot 3 the capability
to its fault-handler endpoint (seL4-MCS's `tcbFaultHandler`) and in slot 4 the
capability to its timeout-handler endpoint (seL4-MCS's `tcbTimeoutHandler`).  The roots are
reads of those slots: the object the capability names, or the sentinel when the
slot is empty (an unconfigured thread). -/

/-- The slot index of a thread's CSpace root capability. -/
@[inline] def TCB.cspaceRootSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 0

/-- The slot index of a thread's VSpace root capability. -/
@[inline] def TCB.vspaceRootSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 1

/-- The slot index of the capability to a thread's IPC-buffer frame, seL4's
`tcbBuffer`.  Empty on every thread but the root task, whose buffer the boot
builds (`create_ipcbuf_frame_cap`, `create_initial_thread`). -/
@[inline] def TCB.ipcBufferSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 2

/-- The slot index of the capability to a thread's fault-handler endpoint,
seL4-MCS's `tcbFaultHandler`: `TCB_SetSpace` copies the endpoint capability
in (`invokeTCB_ThreadControlCaps`), and fault delivery sends to the endpoint it
names (`handleFault`, `sendFaultIPC`).  Empty on a thread with no handler. -/
@[inline] def TCB.faultHandlerSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 3

/-- The slot index of the capability to a thread's timeout-handler endpoint,
seL4-MCS's `tcbTimeoutHandler`: `TCB_SetTimeoutEndpoint` copies the endpoint
capability in (`decodeSetTimeoutEndpoint`, `installTCBCap`).  Empty on a
thread with no timeout handler.  The tick that uses up a thread's context
reads it (`timeoutHandlerAdmitted`, seL4-MCS's `validTimeoutHandler`) and sends
the timeout fault to the endpoint it names (`handleTimeout`). -/
@[inline] def TCB.timeoutHandlerSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 4

/-- The rights of the slot a fault-handler capability is copied into: every
right, so the copy keeps the rights of the capability it is derived from, as
seL4's `deriveCap` of an endpoint capability does. -/
def TCB.faultHandlerRights : AccessRightSet :=
  AccessRightSet.ofList [.read, .write, .grant, .grantReply, .retype]

/-- The rights of the capability a CSpace root slot holds when written from a
root's id: read, write and grant.  A copy from a source capability takes the
intersection with these (`spaceCopyOf`), so it keeps the source's rights and
never gains one.  Not inlined: a constant, built once, so a write of the slot
builds no rights list. -/
def TCB.cspaceRootRights : AccessRightSet := AccessRightSet.ofList [.read, .write, .grant]

/-- The rights of the capability a VSpace root slot holds when written from a
root's id: read and write.  A copy from a source capability keeps the
source's rights within these, as for `cspaceRootRights`.  A constant, as
`cspaceRootRights` is. -/
def TCB.vspaceRootRights : AccessRightSet := AccessRightSet.ofList [.read, .write]

/-- The object a space slot's capability names; the sentinel when the slot is
empty or its capability names no object. -/
@[inline] def TCB.spaceCellObject (o : Option Capability) : SeLe4n.ObjId :=
  match o with
  | some c =>
    match c.target with
    | .object id => id
    | _ => SeLe4n.ObjId.sentinel
  | none => SeLe4n.ObjId.sentinel

/-- The space slot naming object `id` with `rights`: empty for the sentinel (a
thread with no root), else the capability to `id` with those rights alone. -/
@[inline] def TCB.spaceCellOf (id : SeLe4n.ObjId) (rights : AccessRightSet) : Option Capability :=
  if id.isReserved then none
  else some (Capability.of (.object id) rights)

@[simp] theorem TCB.spaceCellObject_spaceCellOf (id : SeLe4n.ObjId) (rights : AccessRightSet) :
    TCB.spaceCellObject (TCB.spaceCellOf id rights) = id := by
  unfold TCB.spaceCellObject TCB.spaceCellOf
  by_cases h : id.isReserved
  · simp only [h, ite_true]
    cases id with
    | mk v => simp only [SeLe4n.ObjId.isReserved, beq_iff_eq] at h; subst h; rfl
  · simp only [h, Bool.false_eq_true, ite_false, Capability.of_target]

/-- The CSpace root slot naming CNode `id` with seL4's root-capability guard
`guard` of `guardSize` bits (`cnodeGuard`, `cnodeGuardSize`): empty for the
sentinel, as `spaceCellOf` is.  seL4's root convention (`create_root_cnode`)
is a zero guard of `64 - radix` bits, so a one-level root resolves a whole
64-bit address and a capability address is its slot number. -/
@[inline] def TCB.cspaceCellOf (id : SeLe4n.ObjId) (guard : UInt64) (guardSize : UInt8) : Option Capability :=
  if id.isReserved then none
  else some ((Capability.of (.object id) TCB.cspaceRootRights).withCNodeGuard guard guardSize)

@[simp] theorem TCB.spaceCellObject_cspaceCellOf (id : SeLe4n.ObjId) (guard : UInt64) (guardSize : UInt8) :
    TCB.spaceCellObject (TCB.cspaceCellOf id guard guardSize) = id := by
  unfold TCB.spaceCellObject TCB.cspaceCellOf
  by_cases h : id.isReserved
  · simp only [h, ite_true]
    cases id with
    | mk v => simp only [SeLe4n.ObjId.isReserved, beq_iff_eq] at h; subst h; rfl
  · simp only [h, Bool.false_eq_true, ite_false, Capability.withCNodeGuard_target,
      Capability.of_target]

/-- The five slots of a thread whose CSpace root is CNode `c`, named with
the root guard `guard` of `guardSize` bits (`cspaceCellOf`), and whose VSpace
root is `v`, its buffer and handler slots empty. -/
@[inline] def TCB.spaceCellsOfRoot (c : SeLe4n.ObjId) (guard : UInt64) (guardSize : UInt8)
    (v : SeLe4n.ObjId) : Vector (Option Capability) 5 :=
  #v[TCB.cspaceCellOf c guard guardSize, TCB.spaceCellOf v TCB.vspaceRootRights, none, none, none]

/-- The five slots of a thread whose CSpace root is `c` and VSpace root
`v`, each root slot the capability the root implies (`spaceCellOf`), its buffer
and handler slots empty. -/
@[inline] def TCB.spaceCellsOf (c v : SeLe4n.ObjId) : Vector (Option Capability) 5 :=
  #v[TCB.spaceCellOf c TCB.cspaceRootRights, TCB.spaceCellOf v TCB.vspaceRootRights, none, none,
    none]

/-- **What the thread's five slots hold**, the view of their words. -/
@[reducible] noncomputable def TCB.spaceCells (t : TCB) : Vector (Option Capability) 5 :=
  ⟨t.spaceCaps.view, CapArray.size_view _⟩

/-- `TCB.spaceCells` as compiled, for the host suites; the kernel reads one slot
at a time (`TCB.cspaceRootCap` and its siblings, `TCB.spaceSlotCap`). -/
def TCB.spaceCellsImpl (t : TCB) : Vector (Option Capability) 5 :=
  ⟨t.spaceCaps.viewImpl, by rw [← CapArray.view_eq_impl]; exact CapArray.size_view _⟩

@[csimp] theorem TCB.spaceCells_eq_impl : @TCB.spaceCells = @TCB.spaceCellsImpl := by
  funext t; simp only [TCB.spaceCells, TCB.spaceCellsImpl, CapArray.view_eq_impl]

/-- Slot `s` of a thread, decoded from its words: inlined, so a caller that
matches it builds neither the `some` nor the capability. -/
theorem TCB.capAtSlot_spaceCaps (t : TCB) (s : SeLe4n.Slot) (h : s.toNat < 5) :
    capAtSlot t.spaceCaps.words s = t.spaceCells[s.toNat] := by
  rw [capAtSlot_eq]; exact (CapArray.getElem_view t.spaceCaps s.toNat (by simpa using h)).symm

/-- **The thread's CSpace root capability**, what its slot 0 holds (seL4's
`tcbCTable`). -/
@[reducible] noncomputable def TCB.cspaceRootCap (t : TCB) : Option Capability :=
  t.spaceCells[0]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `TCB.cspaceRootCap` as compiled: the slot's words decoded. -/
@[inline] def TCB.cspaceRootCapW (t : TCB) : Option Capability :=
  capAtSlot t.spaceCaps.words TCB.cspaceRootSlot

@[csimp] theorem TCB.cspaceRootCap_eq_w : @TCB.cspaceRootCap = @TCB.cspaceRootCapW :=
  funext fun t => (t.capAtSlot_spaceCaps TCB.cspaceRootSlot (by decide)).symm

/-- **The thread's VSpace root capability**, what its slot 1 holds (seL4's
`tcbVTable`). -/
@[reducible] noncomputable def TCB.vspaceRootCap (t : TCB) : Option Capability :=
  t.spaceCells[1]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `TCB.vspaceRootCap` as compiled: the slot's words decoded. -/
@[inline] def TCB.vspaceRootCapW (t : TCB) : Option Capability :=
  capAtSlot t.spaceCaps.words TCB.vspaceRootSlot

@[csimp] theorem TCB.vspaceRootCap_eq_w : @TCB.vspaceRootCap = @TCB.vspaceRootCapW :=
  funext fun t => (t.capAtSlot_spaceCaps TCB.vspaceRootSlot (by decide)).symm

/-- **The capability to the thread's IPC buffer's frame**, what its slot 2 holds
(seL4's `tcbBuffer`). -/
@[reducible] noncomputable def TCB.ipcBufferCap (t : TCB) : Option Capability :=
  t.spaceCells[2]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `TCB.ipcBufferCap` as compiled: the slot's words decoded. -/
@[inline] def TCB.ipcBufferCapW (t : TCB) : Option Capability :=
  capAtSlot t.spaceCaps.words TCB.ipcBufferSlot

@[csimp] theorem TCB.ipcBufferCap_eq_w : @TCB.ipcBufferCap = @TCB.ipcBufferCapW :=
  funext fun t => (t.capAtSlot_spaceCaps TCB.ipcBufferSlot (by decide)).symm

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The thread's CSpace root**: the object its CSpace root slot names. -/
@[reducible, inline] def TCB.cspaceRoot (t : TCB) : SeLe4n.ObjId :=
  TCB.spaceCellObject t.cspaceRootCap

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The thread's VSpace root**: the object its VSpace root slot names. -/
@[reducible, inline] def TCB.vspaceRoot (t : TCB) : SeLe4n.ObjId :=
  TCB.spaceCellObject t.vspaceRootCap

@[simp] theorem TCB.spaceCellsOf_get_zero (c v : SeLe4n.ObjId) :
    (TCB.spaceCellsOf c v)[0] = TCB.spaceCellOf c TCB.cspaceRootRights := rfl

@[simp] theorem TCB.spaceCellsOf_get_one (c v : SeLe4n.ObjId) :
    (TCB.spaceCellsOf c v)[1] = TCB.spaceCellOf v TCB.vspaceRootRights := rfl

/-- WS-ZA ZA4.7: the badge a blocked sender sent under. -/
@[inline] def TCB.ipcBadgeView (t : TCB) : Option SeLe4n.Badge :=
  if t.ipcBadged then some (SeLe4n.Badge.ofWord t.ipcBadge) else none

/-- The view is the badge the word and flag stand for. -/
theorem TCB.ipcBadgeView_eq_opt (t : TCB) :
    t.ipcBadgeView = SeLe4n.Badge.opt (SeLe4n.Badge.ofWord t.ipcBadge) t.ipcBadged := rfl

/-- WS-ZA ZA4.7: record what a sender's capability contributed to the message
it blocks with: its badge and its grant right. -/
@[inline] def TCB.setSendCap (t : TCB) (badge : Option SeLe4n.Badge) (grant grantReply : Bool) : TCB :=
  { t with ipcBadge := (match badge with | some b => b.word | none => 0),
           ipcBadged := badge.isSome, ipcCanGrant := grant, ipcCanGrantReply := grantReply,
           ipcFaultSend := false }

@[simp] theorem TCB.setSendCap_ipcBadgeView (t : TCB) (badge : Option SeLe4n.Badge)
    (grant grantReply : Bool) : (t.setSendCap badge grant grantReply).ipcBadgeView = badge := by
  cases badge <;> rfl

@[simp] theorem TCB.setSendCap_ipcCanGrant (t : TCB) (badge : Option SeLe4n.Badge)
    (grant grantReply : Bool) : (t.setSendCap badge grant grantReply).ipcCanGrant = grant := rfl

@[simp] theorem TCB.setSendCap_ipcCanGrantReply (t : TCB) (badge : Option SeLe4n.Badge)
    (grant grantReply : Bool) :
    (t.setSendCap badge grant grantReply).ipcCanGrantReply = grantReply := rfl

@[simp] theorem TCB.setSendCap_ipcFaultSend (t : TCB) (badge : Option SeLe4n.Badge)
    (grant grantReply : Bool) : (t.setSendCap badge grant grantReply).ipcFaultSend = false := rfl

/-- WS-ZA ZA4.5: where a thread runs — its home core, its domain and its place
in a run queue.  The affinity setter and the scheduler's run-queue writes are the
only writes to these fields (no kernel operation writes a domain); every other TCB write is a record update of fields
outside them, so one frame over this projection carries both the home core
(`determineTargetCore`) and the run queue's links (`runQueueRefined`) across
it. -/
structure TcbPlacement where
  cpuAffinity : Option SeLe4n.Kernel.Concurrency.CoreId
  domain : SeLe4n.DomainId
  runCoreCode : Nat
  runPrio : SeLe4n.Priority
  runPrevCode : UInt32
  runNextCode : UInt32

/-- A thread's placement fields (`TcbPlacement`).  WS-WQ WQ3.3: the run links
are the shared pair, read only while the thread is queued, so a wait-ring write
to a thread on no run queue leaves its placement as it was. -/
noncomputable def TCB.placement (t : TCB) : TcbPlacement :=
  ⟨t.cpuAffinity, t.domain, t.runCoreCode, t.runPrio,
    if t.runCoreCode < SeLe4n.Kernel.Concurrency.numCores then t.runPrevCode else 0,
    if t.runCoreCode < SeLe4n.Kernel.Concurrency.numCores then t.runNextCode else 0⟩

/-- A placement frame is an affinity frame. -/
theorem TCB.map_cpuAffinity_of_placement {o o' : Option TCB}
    (h : o.map TCB.placement = o'.map TCB.placement) :
    o.map (·.cpuAffinity) = o'.map (·.cpuAffinity) := by
  cases o <;> cases o' <;> simp_all [TCB.placement]

/-- WS-ZA ZA4.7: the reply object of this thread's outstanding call, read from
its code.  Reducible, as `TCB.ipcState` is, so a record update that leaves the
code alone reads the old value by `rfl`.  Written as
`replyObjectCode := SeLe4n.ReplyId.linkCode r`. -/
@[reducible, inline] def TCB.replyObject (t : TCB) : Option SeLe4n.ReplyId :=
  SeLe4n.ReplyId.ofLinkCode t.replyObjectCode

/-- A thread's reply link never names the reserved reply id. -/
theorem TCB.replyObject_ne_reserved {t : TCB} {r : SeLe4n.ReplyId} (h : t.replyObject = some r) :
    r ≠ ⟨0⟩ := by
  rintro rfl; exact SeLe4n.ReplyId.ofLinkCode_ne_reserved _ h

/-- **The thread's fault-handler capability**, the one its fault-handler slot
holds (`TCB.faultHandlerSlot`, seL4-MCS's `tcbFaultHandler`), `none` when the
slot is empty. -/
@[reducible] noncomputable def TCB.faultHandlerCap (t : TCB) : Option Capability :=
  t.spaceCells[3]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `TCB.faultHandlerCap` as compiled: the slot's words decoded. -/
@[inline] def TCB.faultHandlerCapW (t : TCB) : Option Capability :=
  capAtSlot t.spaceCaps.words TCB.faultHandlerSlot

@[csimp] theorem TCB.faultHandlerCap_eq_w : @TCB.faultHandlerCap = @TCB.faultHandlerCapW :=
  funext fun t => (t.capAtSlot_spaceCaps TCB.faultHandlerSlot (by decide)).symm

/-- **The thread's timeout-handler capability**, the one its timeout-handler
slot holds (`TCB.timeoutHandlerSlot`, seL4-MCS's `tcbTimeoutHandler`), `none`
when the slot is empty. -/
@[reducible] noncomputable def TCB.timeoutHandlerCap (t : TCB) : Option Capability :=
  t.spaceCells[4]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `TCB.timeoutHandlerCap` as compiled: the slot's words decoded. -/
@[inline] def TCB.timeoutHandlerCapW (t : TCB) : Option Capability :=
  capAtSlot t.spaceCaps.words TCB.timeoutHandlerSlot

@[csimp] theorem TCB.timeoutHandlerCap_eq_w : @TCB.timeoutHandlerCap = @TCB.timeoutHandlerCapW :=
  funext fun t => (t.capAtSlot_spaceCaps TCB.timeoutHandlerSlot (by decide)).symm

/-- WS-ZA ZA5.2: the bound notification, read from its code.  Reducible, so a
record update that leaves the code alone reads the old value by `rfl`.  Written
as `boundNotificationCode := n.word` (`0` for none). -/
@[reducible, inline] def TCB.boundNotification (t : TCB) : Option SeLe4n.ObjId :=
  SeLe4n.ObjId.ofLinkCode t.boundNotificationCode

/-- WS-ZA ZA5.2: the thread's scheduling-context binding, read from its two
codes.  Reducible, so a record update that leaves both codes alone reads the old
binding by `rfl`.  Written as `scBindingScCode := SchedContextBinding.scCode b,
scBindingOwnerCode := SchedContextBinding.ownerCode b`. -/
@[reducible, inline] def TCB.schedContextBinding (t : TCB) :
    SeLe4n.Kernel.SchedContextBinding :=
  SeLe4n.Kernel.SchedContextBinding.ofCodes t.scBindingScCode t.scBindingOwnerCode

/-- WS-ZA ZA4.7: the reply object a server stashed on its receive, read from its
code.  Written as `pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode r`. -/
@[reducible, inline] def TCB.pendingReceiveReply (t : TCB) : Option SeLe4n.ReplyId :=
  SeLe4n.ReplyId.ofLinkCode t.pendingReceiveReplyCode

/-- WS-ZA ZA4.7: the thread's IPC state, read from its two codes.  Reducible,
so a record update that leaves both codes alone reads the old state by `rfl`
at every transparency, as it did when the state was a field. -/
@[reducible, inline] def TCB.ipcState (t : TCB) : ThreadIpcState :=
  ThreadIpcState.ofCodes t.ipcObjectCode t.ipcStateCode

/-- The record with its IPC state set to `s`: the one write of the two codes.
Reducible, so `simp` and `rfl` read every other field of the result as the
record's, as they did through a record update; `simp` leaves it folded, so a
hypothesis naming a stored record stays in normal form as written. -/
@[reducible, inline] def TCB.setIpcState (t : TCB) (s : ThreadIpcState) : TCB :=
  { t with ipcObjectCode := s.objectCodeOr t.ipcObjectCode, ipcStateCode := s.stateCode }

/-! The fields of a record with its state set: the two codes are the state's,
every other field is the record's. -/

@[simp] theorem TCB.setIpcState_ipcObjectCode (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).ipcObjectCode = s.objectCodeOr t.ipcObjectCode := rfl

@[simp] theorem TCB.setIpcState_ipcStateCode (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).ipcStateCode = s.stateCode := rfl

@[simp] theorem TCB.ipcState_setIpcState (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).ipcState = s :=
  ThreadIpcState.ofCodes_codesOr s _

/-- Marking a `.ready` thread `.ready` writes nothing: the tag is already `0`,
and `.ready` writes no other word. -/
theorem TCB.setIpcState_ready_of_ready {t : TCB} (h : t.ipcState = .ready) :
    t.setIpcState .ready = t := by
  have h0 : t.ipcStateCode = 0 := by
    simpa [ThreadIpcState.codesAre] using (ThreadIpcState.ofCodes_eq_iff _ _ .ready).mp h
  cases t
  simp_all [TCB.setIpcState, ThreadIpcState.objectCodeOr,
    ThreadIpcState.stateCode]

@[simp] theorem TCB.setIpcState_tid (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).tid = t.tid := rfl

@[simp] theorem TCB.setIpcState_priority (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).priority = t.priority := rfl

@[simp] theorem TCB.setIpcState_domain (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).domain = t.domain := rfl

@[simp] theorem TCB.setIpcState_cspaceRoot (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).cspaceRoot = t.cspaceRoot := rfl

@[simp] theorem TCB.setIpcState_vspaceRoot (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).vspaceRoot = t.vspaceRoot := rfl

@[simp] theorem TCB.setIpcState_spaceCaps (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).spaceCaps = t.spaceCaps := rfl

@[simp] theorem TCB.setIpcState_spaceCells (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).spaceCells = t.spaceCells := rfl

@[simp] theorem TCB.setIpcState_spaceLinks (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).spaceLinks = t.spaceLinks := rfl

@[simp] theorem TCB.setIpcState_ipcBuffer (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).ipcBuffer = t.ipcBuffer := rfl

@[simp] theorem TCB.setIpcState_threadState (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).threadState = t.threadState := rfl

/-- A time slice above one stays positive when one tick is taken off it. -/
theorem TCB.timeSlice_sub_one_pos {t : UInt64} (h : ¬ t ≤ 1) : 0 < t - 1 := by
  have h1 : 1 < t.toNat := by
    rw [UInt64.le_iff_toNat_le] at h
    simpa using h
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le t 1
    (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  simp
  omega

@[simp] theorem TCB.setIpcState_timeSlice (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).timeSlice = t.timeSlice := rfl

@[simp] theorem TCB.setIpcState_pendingMessage (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).pendingMessage = t.pendingMessage := rfl

@[simp] theorem TCB.setIpcState_registerContext (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).registerContext = t.registerContext := rfl

@[simp] theorem TCB.setIpcState_faultHandlerCap (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).faultHandlerCap = t.faultHandlerCap := rfl

@[simp] theorem TCB.setIpcState_boundNotification (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).boundNotification = t.boundNotification := rfl

@[simp] theorem TCB.setIpcState_schedContextBinding (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).schedContextBinding = t.schedContextBinding := rfl

@[simp] theorem TCB.setIpcState_maxControlledPriority (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).maxControlledPriority = t.maxControlledPriority := rfl

@[simp] theorem TCB.setIpcState_cpuAffinity (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).cpuAffinity = t.cpuAffinity := rfl

@[simp] theorem TCB.setIpcState_replyObject (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).replyObject = t.replyObject := rfl

@[simp] theorem TCB.setIpcState_pendingReceiveReply (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).pendingReceiveReply = t.pendingReceiveReply := rfl

@[simp] theorem TCB.setIpcState_pendingFault (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).pendingFault = t.pendingFault := rfl

@[simp] theorem TCB.setIpcState_fpContext (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).fpContext = t.fpContext := rfl

@[simp] theorem TCB.setIpcState_waitPrevCode (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).waitPrevCode = t.waitPrevCode := rfl

@[simp] theorem TCB.setIpcState_waitNextCode (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).waitNextCode = t.waitNextCode := rfl

@[simp] theorem TCB.setIpcState_runCoreCode (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).runCoreCode = t.runCoreCode := rfl

@[simp] theorem TCB.setIpcState_runPrio (t : TCB) (s : ThreadIpcState) :
    (t.setIpcState s).runPrio = t.runPrio := rfl

/-- WS-ZA ZA5.2: the binding of a constructed TCB is the one its two code fields
stand for, so a record update writing a binding's codes reads back that binding
(`SchedContextBinding.ofCodes_codes`). -/
@[simp] theorem TCB.schedContextBinding_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).schedContextBinding =
      SeLe4n.Kernel.SchedContextBinding.ofCodes f17 f18 := rfl

/-- The roots of a constructed TCB are the objects its first two space slots name, so a
record update leaving the slots alone reads the old roots. -/
@[simp] theorem TCB.cspaceRoot_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).cspaceRoot =
      TCB.spaceCellObject (f4.view[0]'(by simp)) := rfl

@[simp] theorem TCB.vspaceRoot_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).vspaceRoot =
      TCB.spaceCellObject (f4.view[1]'(by simp)) := rfl

@[simp] theorem TCB.ipcState_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).ipcState = ThreadIpcState.ofCodes f7 f56 := rfl

@[simp] theorem TCB.replyObject_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).replyObject = SeLe4n.ReplyId.ofLinkCode f24 := rfl

@[simp] theorem TCB.pendingReceiveReply_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).pendingReceiveReply = SeLe4n.ReplyId.ofLinkCode f25 := rfl

theorem TCB.ofCodes_ipcCodes (t : TCB) :
    ThreadIpcState.ofCodes t.ipcObjectCode t.ipcStateCode = t.ipcState := rfl

/-- A record's state is `s` exactly when its codes stand for `s`
(`ThreadIpcState.codesAre`). -/
theorem TCB.ipcState_eq_iff_codes (t : TCB) (s : ThreadIpcState) :
    t.ipcState = s ↔ ThreadIpcState.codesAre t.ipcObjectCode t.ipcStateCode s = true :=
  ThreadIpcState.ofCodes_eq_iff _ _ s

/-- A record is ready exactly when its state word is `0`. -/
theorem TCB.ipcState_eq_ready_iff (t : TCB) : t.ipcState = .ready ↔ t.ipcStateCode = 0 := by
  rw [TCB.ipcState_eq_iff_codes]; simp [ThreadIpcState.codesAre]

/-- A record waits to receive exactly when its state word is `1`. -/
theorem TCB.ipcStateCode_eq_one_iff (t : TCB) :
    t.ipcStateCode = 1 ↔ ∃ e, t.ipcState = .blockedOnReceive e :=
  ⟨fun h => ⟨⟨t.ipcObjectCode⟩, by simp [TCB.ipcState, ThreadIpcState.ofCodes, h]⟩,
   fun ⟨e, h⟩ => by
     have := (TCB.ipcState_eq_iff_codes t _).mp h
     simp only [ThreadIpcState.codesAre, Bool.and_eq_true, beq_iff_eq] at this
     exact this.1⟩

/-! The views through a record built field by field, and the fold back to a
view when a code is copied from another record: together they let `simp` read
a written link as the value written and an untouched link as the old view. -/

/-- The notification-queue predecessor, read from its scalar code. -/
@[inline] def TCB.waitPrev (t : TCB) : Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofLinkCode t.waitPrevCode

/-- The notification-queue successor, read from its scalar code. -/
@[inline] def TCB.waitNext (t : TCB) : Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofLinkCode t.waitNextCode

@[simp] theorem TCB.waitPrev_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).waitPrev = SeLe4n.ThreadId.ofLinkCode f44 := rfl

@[simp] theorem TCB.waitNext_mk (f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75) :
    (TCB.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f14 f15 f16 f17 f18 f20 f23 f24 f25 f26 f27 f28 f29 f30 f43 f44 f45 f46 f47 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65 f66 f67 f68 f69 f70 f71 f72 f74 f75).waitNext = SeLe4n.ThreadId.ofLinkCode f45 := rfl

/-- WS-WQ: the threads a ring write relinks beside the thread it moves: its two
neighbours in the ring of waiters and its two in the ring of run leaders.  A
removal relinks the leaving thread's own four (`TCB.ringNeighbours`); an
insertion relinks the waiter it joins before, that waiter's predecessor and,
when the newcomer starts a run, the run leader before it.  The SMP footprints
declare a TCB write lock for each. -/
structure RingNeighbours where
  /-- The predecessor in the ring of waiters. -/
  waitPrev : Option SeLe4n.ThreadId := none
  /-- The successor in the ring of waiters. -/
  waitNext : Option SeLe4n.ThreadId := none
  /-- The previous run leader. -/
  leadPrev : Option SeLe4n.ThreadId := none
  /-- The next run leader. -/
  leadNext : Option SeLe4n.ThreadId := none

/-- WS-WQ: `t` is one of the neighbours `r` names. -/
def RingNeighbours.Names (r : RingNeighbours) (t : SeLe4n.ThreadId) : Prop :=
  r.waitPrev = some t ∨ r.waitNext = some t ∨ r.leadPrev = some t ∨ r.leadNext = some t

/-- WS-WQ: a nonzero key that no thread a link word names lives at is not
that word. -/
theorem SeLe4n.ThreadId.word_ne_of_ofLinkCode {w : UInt32} {k : SeLe4n.ObjId}
    (hk0 : k.word ≠ 0) (h : ∀ t, SeLe4n.ThreadId.ofLinkCode w = some t → t.toObjId ≠ k) :
    k.word ≠ w := by
  intro e
  have hw0 : w ≠ 0 := fun h0 => hk0 (e.trans h0)
  refine h ⟨w⟩ (by unfold SeLe4n.ThreadId.ofLinkCode; rw [ite_eq_right hw0]) ?_
  cases k; cases e; rfl

/-- WS-WQ: the four ring neighbours a thread's own links name.  A thread on no
queue names none (a removal clears all four), and a waiter that leads no run
names no run leader. -/
@[inline] def TCB.ringNeighbours (t : TCB) : RingNeighbours :=
  ⟨SeLe4n.ThreadId.ofLinkCode t.waitPrevCode, SeLe4n.ThreadId.ofLinkCode t.waitNextCode,
   SeLe4n.ThreadId.ofLinkCode t.runLeadPrevCode, SeLe4n.ThreadId.ofLinkCode t.runLeadNextCode⟩

@[simp] theorem TCB.ofLinkCode_waitPrevCode (t : TCB) :
    SeLe4n.ThreadId.ofLinkCode t.waitPrevCode = t.waitPrev := rfl

@[simp] theorem TCB.ofLinkCode_waitNextCode (t : TCB) :
    SeLe4n.ThreadId.ofLinkCode t.waitNextCode = t.waitNext := rfl

@[simp] theorem TCB.linkCode_waitPrev (t : TCB) :
    SeLe4n.ThreadId.linkCode t.waitPrev = t.waitPrevCode :=
  SeLe4n.ThreadId.linkCode_ofLinkCode _

@[simp] theorem TCB.linkCode_waitNext (t : TCB) :
    SeLe4n.ThreadId.linkCode t.waitNext = t.waitNextCode :=
  SeLe4n.ThreadId.linkCode_ofLinkCode _

@[simp] theorem TCB.waitNext_ne_reserved (t : TCB) : t.waitNext ≠ some ⟨0⟩ :=
  SeLe4n.ThreadId.ofLinkCode_ne_reserved _

/-- Slot `i` of a thread written: the same write to the view. -/
theorem TCB.spaceCells_put (t : TCB) (i : Nat) (o : Option Capability) :
    ({ t with spaceCaps := t.spaceCaps.put i o } : TCB).spaceCells =
      t.spaceCells.setIfInBounds i o :=
  Vector.toArray_inj.mp (t.spaceCaps.view_put i o)

/-- The record with only its CSpace root slot written (`spaceCellOf c`). -/
@[reducible] noncomputable def TCB.withCSpaceRoot (t : TCB) (c : SeLe4n.ObjId) : TCB :=
  { t with spaceCaps := t.spaceCaps.put 0 (TCB.spaceCellOf c TCB.cspaceRootRights) }

/-- The record with only its VSpace root slot written (`spaceCellOf v`). -/
@[reducible] noncomputable def TCB.withVSpaceRoot (t : TCB) (v : SeLe4n.ObjId) : TCB :=
  { t with spaceCaps := t.spaceCaps.put 1 (TCB.spaceCellOf v TCB.vspaceRootRights) }

/-! Reading a record after one of its space slots is written: that root is the
one written, and the other root is the record's. -/

@[simp] theorem TCB.withCSpaceRoot_cspaceRoot (t : TCB) (c : SeLe4n.ObjId) :
    (t.withCSpaceRoot c).cspaceRoot = c := by
  simp [TCB.cspaceRoot, TCB.withCSpaceRoot]

@[simp] theorem TCB.withCSpaceRoot_vspaceRoot (t : TCB) (c : SeLe4n.ObjId) :
    (t.withCSpaceRoot c).vspaceRoot = t.vspaceRoot := by
  simp [TCB.vspaceRoot, TCB.withCSpaceRoot]

@[simp] theorem TCB.withVSpaceRoot_vspaceRoot (t : TCB) (v : SeLe4n.ObjId) :
    (t.withVSpaceRoot v).vspaceRoot = v := by
  simp [TCB.vspaceRoot, TCB.withVSpaceRoot]

@[simp] theorem TCB.withVSpaceRoot_cspaceRoot (t : TCB) (v : SeLe4n.ObjId) :
    (t.withVSpaceRoot v).cspaceRoot = t.cspaceRoot := by
  simp [TCB.cspaceRoot, TCB.withVSpaceRoot]

/-- WS-H12c: Manual `BEq` for `TCB`: field-wise comparison, the saved
`registerContext` by `RegisterFile`'s decidable equality.  Proofs that need
propositional equality of TCBs use `TCB.ext`. -/
noncomputable instance : BEq TCB where
  beq a b :=
    a.tid == b.tid && a.priority == b.priority && a.domain == b.domain &&
    a.spaceCells == b.spaceCells && a.spaceLinks == b.spaceLinks &&
    a.ipcBuffer == b.ipcBuffer && a.ipcState == b.ipcState &&
    a.threadState == b.threadState &&
    a.timeSlice == b.timeSlice &&
    a.pendingMessage == b.pendingMessage &&
    a.registerContext == b.registerContext &&
    a.boundNotification == b.boundNotification &&
    a.schedContextBinding == b.schedContextBinding &&
    a.maxControlledPriority == b.maxControlledPriority &&
    -- WS-SM SM5.B.4: per-TCB CPU affinity participates in structural equality.
    -- `Option CoreId` (`CoreId = Fin numCores`) derives `DecidableEq`, so its
    -- `==` agrees with `=`.
    a.cpuAffinity == b.cpuAffinity &&
    -- WS-SM Reply objects: per-TCB reply-object links participate in structural
    -- equality.  `Option ReplyId` derives `DecidableEq`, so its `==` agrees
    -- with `=`.
    a.replyObject == b.replyObject &&
    a.pendingReceiveReply == b.pendingReceiveReply &&
    -- WS-RR RR4: the outstanding fault participates in structural equality,
    -- compared as the words the thread stores (WS-ZA ZA6.31).
    a.faultWords == b.faultWords &&
    -- WS-BP BP7.9: the saved FP/SIMD context participates in structural
    -- equality.  `FpContext` derives `DecidableEq`, so its `==` agrees with `=`.
    a.fpContext == b.fpContext &&
    -- WS-ZA ZA4.4: the notification-queue links participate in structural
    -- equality, compared as their scalar codes.
    a.waitPrevCode == b.waitPrevCode && a.waitNextCode == b.waitNextCode &&
    -- WS-WQ: and the run-leader links the insert walks.
    a.runLeadPrevCode == b.runLeadPrevCode && a.runLeadNextCode == b.runLeadNextCode &&
    -- WS-ZA ZA4.5: and the run-queue links.
    a.runCoreCode == b.runCoreCode && a.runPrio == b.runPrio &&
    -- WS-ZA ZA4.7: and what a blocked sender's capability contributed.
    a.ipcBadge == b.ipcBadge && a.ipcBadged == b.ipcBadged &&
    a.ipcCanGrant == b.ipcCanGrant && a.ipcCanGrantReply == b.ipcCanGrantReply &&
    a.ipcFaultSend == b.ipcFaultSend &&
    -- WS-ZA ZA6.6: and the yield link, compared as its code.
    a.yieldToCode == b.yieldToCode

/-- **A thread a core may run**: ready in IPC and not suspended — seL4's
`isRunnable`.  The one test every placement that admits a thread no IPC step
just readied asks: the bind's parked-thread placement and the replenishment
wake. -/
@[inline] def TCB.isRunnable (tcb : TCB) : Bool :=
  decide (tcb.ipcState = .ready) && tcb.threadState != .Inactive

/-- A thread's four notification-ring links: its neighbours in the ring of
waiters (`waitPrevCode`, `waitNextCode`) and in the ring of run leaders
(`runLeadPrevCode`, `runLeadNextCode`). -/
noncomputable def TCB.ringLinks (t : TCB) : UInt32 × UInt32 × UInt32 × UInt32 :=
  (t.waitPrevCode, t.waitNextCode, t.runLeadPrevCode, t.runLeadNextCode)

/-- WS-ZA ZA4.4, WS-WQ: `a` is `b` with (only) its wait-queue links rewritten —
the two ring links and the two run-leader links: every write a wait queue
makes to a TCB beyond the waiter's own state (an insert's splice, a removal's
neighbours).  Every other field, the endpoint-queue links and the priority
included, is `b`'s. -/
def tcbNtfnLinkRewrite (a b : TCB) : Prop :=
  ∃ np nn lp ln,
    a = { b with waitPrevWord := np, waitNextWord := nn, runLeadPrevWord := lp, runLeadNextWord := ln }

theorem tcbNtfnLinkRewrite.refl (a : TCB) : tcbNtfnLinkRewrite a a :=
  ⟨a.waitPrevWord, a.waitNextWord, a.runLeadPrevWord, a.runLeadNextWord, rfl⟩

/-- WS-WQ WQ3.3: a link rewrite of a thread on no run queue keeps its placement:
the pair it rewrites is read as a run link only while the thread is queued. -/
theorem TCB.placement_of_linkRewrite {a b : TCB} (h : tcbNtfnLinkRewrite a b)
    (hNQ : SeLe4n.Kernel.Concurrency.numCores ≤ b.runCoreCode) : a.placement = b.placement := by
  obtain ⟨np, nn, lp, ln, rfl⟩ := h
  have : ¬ b.runCoreCode < SeLe4n.Kernel.Concurrency.numCores := by omega
  simp only [TCB.placement, this, ite_false]

/-- Every field the ring links do not carry agrees across a ring-link rewrite. -/
theorem tcbNtfnLinkRewrite.field {α : Type} (f : TCB → α)
    (hf : ∀ (t : TCB) np nn lp ln,
      f { t with
        waitPrevWord := np, waitNextWord := nn, runLeadPrevWord := lp, runLeadNextWord := ln } = f t)
    {a b : TCB} (h : tcbNtfnLinkRewrite a b) : f a = f b := by
  obtain ⟨np, nn, lp, ln, rfl⟩ := h
  exact hf b np nn lp ln

theorem tcbNtfnLinkRewrite.trans {a b c : TCB}
    (h1 : tcbNtfnLinkRewrite a b) (h2 : tcbNtfnLinkRewrite b c) :
    tcbNtfnLinkRewrite a c := by
  obtain ⟨p1, n1, l1, m1, rfl⟩ := h1
  obtain ⟨p2, n2, l2, m2, rfl⟩ := h2
  exact ⟨p1, n1, l1, m1, rfl⟩

/-- **A thread restored to the runnable shape** -- the field clear performed on a
thread whose blocking IPC ends, as a function of the record.

The live `restoreToReadyStaging` (`Lifecycle/Suspend.lean`) spelled this inline
inside `updateTcb`'s lambda, so it had no name and no second surface could call
it: `frozenResumeThread` cleared `ipcState` alone and left the three intrusive
queue links and the stashed receive Reply set, which is this project's
*one question answered in two places* with one of the places four fields short.
The stashed Reply is the sharper half -- `replyIsStashed` then keeps that Reply
permanently in use, so lifecycle cleanup of it answers `revocationRequired` with
no receive pending, which is the very defect PR #822's review added the clear
for.  Both surfaces call this now, so a field added to the restore reaches both
by construction rather than by whoever remembers the other one.

What it deliberately does **not** touch is `threadState` or
`registerContext`.  The first is the caller's, and the callers disagree: a
resume writes `.Ready`, a cancellation does not.  The second is what `restoreToReadyStaging`'s frame
argument stages on top, which is why that helper takes one and this does not.

WS-ZA ZA6.22: it also retires the thread's fault record (`pendingFault`), as
seL4's `cancelIPC` resets `tcbFault` to `NullFault`.  (`ipcFaultSend` is left:
it is read only with the record, by a blocked sender's message, and the send
that next blocks the thread rewrites it, `TCB.setSendCap`.)  A fault-blocked
thread whose fault IPC is cancelled is no longer awaiting its handler, so it
must not return to `.ready` still carrying the fault: its next ordinary Call
would be answered through the reply seam's fault branch
(`threadHasPendingFault`), letting the server it called set its PC and stack
pointer or abandon it, and a later resume would rewind it to the old fault
window (`retirePendingFaultForResume`).  A resume runs that retire before this
clear, so on its path the clear changes nothing. -/
@[inline] def TCB.restoredToReady (tcb : TCB) : TCB :=
  TCB.setIpcState
    (TCB.setPendingFault
      { tcb with
          pendingReceiveReplyCode := 0 } none) .ready

/-- Transparent to `simp`, as a proof
that unfolded the inline record update reduces this exactly as it reduced
that, so single-sourcing the clear costs no existing proof. -/
@[simp] theorem TCB.restoredToReady_eq (tcb : TCB) :
    tcb.restoredToReady =
      TCB.setIpcState
        (TCB.setPendingFault
          { tcb with
              pendingReceiveReplyCode := 0 } none) .ready := rfl

/-- WS-SX SX4: **the restart PC of a thread blocked in the kernel** — seL4's
`getRestartPC`, the `FaultIP` register, which is word 35 of the saved context
(WS-SX SX74.1).  The HAL writes it at every entry as seL4's `traps.S` does:
`ELR - 4` on an `SVC`, so a thread blocked in a system call restarts at the
`SVC` itself, and `ELR` on an exception, so a thread blocked on its fault
handler restarts at the faulting instruction.  `suspend` (`updateRestartPC`)
and `WriteRegisters` set it, as seL4's do; it was derived from the program
counter and the fault record until SX74.1 made it the register seL4 keeps. -/
@[inline] def TCB.restartPc (t : TCB) : UInt64 :=
  t.registerContext.faultIp

/-- WS-SX SX4: **the state a cancel leaves a thread in** — `.Restart`, unless the
thread is already `.Inactive`, which it stays (seL4 queues no `Inactive` thread,
so no cancel reaches one; the guard keeps every cancel a write that wakes no
suspended thread). -/
@[inline] def TCB.restartState (t : TCB) : ThreadState :=
  if t.threadState = .Inactive then .Inactive else .Restart

/-- A cancel leaves a thread suspended exactly when it was. -/
theorem TCB.restartState_ne_inactive_iff (t : TCB) :
    t.restartState ≠ .Inactive ↔ t.threadState ≠ .Inactive := by
  unfold TCB.restartState; split <;> simp_all

/-- WS-SX SX4: **a thread whose blocked IPC was cancelled, set to restart** —
seL4's `cancelIPC` / `cancelAllIPC` then `setThreadState(Restart)`: the IPC
fields cleared as `restoredToReady` clears them (the fault record among them,
as seL4-MCS's `cancelIPC` resets `tcbFault`), its saved program counter moved to
its restart PC (`restartPc`, read before the clear), and its state `.Restart`.
seL4's `activateThread` later sets the next PC to the restart PC; the model has
one program counter and writes it here, so the thread resumes at the `SVC` and
re-issues the system call, and its user-visible PC is seL4's `FaultIP` the
whole time.

A thread already `.Inactive` keeps that state: seL4 queues no `Inactive` thread
on an endpoint or notification, so no cancel reaches one, and the restore stays a
write that wakes no suspended thread (`RefillViewsKept.updateTcb`). -/
@[inline] def TCB.restoredToRestart (t : TCB) : TCB :=
  -- Both scalars are read before the clear consumes `t`, so the record is
  -- its only reference there and every write lands in place.
  let p := t.restartPc
  let s := t.restartState
  let c := t.restoredToReady
  { c with registerContext := { c.registerContext with pc := p }, threadState := s }

/-- A restarted thread is `.ready` in IPC, as a restored one is. -/
@[simp] theorem TCB.restoredToRestart_ipcState (t : TCB) :
    t.restoredToRestart.ipcState = .ready := by
  simp [TCB.restoredToRestart]

/-- WS-SX SX45: **a caller its system call left `Inactive` with no answer** —
seL4-MCS's `sendIPC` and `receiveIPC` on a call that links no reply
(`setThreadState(thread, ThreadState_Inactive)`, `src/object/endpoint.c`).
seL4 writes neither the caller's `FaultIP` nor its `NextIP` there, so its
restart PC stays where `lel_syscall` (`src/arch/arm/64/traps.S`) put it, the
`SVC` itself; a later `TCB_Resume` (`restart`, then `activateThread`'s
`Restart` arm, `setNextPC(getRestartPC)`, `src/kernel/thread.c`) resumes the
thread there, with the request registers it trapped with, and it re-issues the
call.  The model has one program counter, so with `rewind` it is moved to the
restart PC here (`TCB.restartPc`), as `restoredToRestart` moves it for a
cancelled IPC.

A fault sender is written without `rewind` (`SendPayload.rewindsCaller`): its
restart PC is the fault record's (`FaultContext.faultIP`, which the delivery
records after the call and a resume installs), so its program counter is left
as the fault found it, exactly the plain `Inactive` write
(`TCB.inactiveAfterCall_false`).  A queued sender the receive completes already
carries its fault record, so its restart PC reads it.

A thread that suspends itself is neither: seL4's `suspend` calls
`updateRestartPC` on a `Running` target (`FaultIP := NextIP`), so it resumes
past its `SVC`, and the suspend leaves its program counter alone. -/
@[inline] def TCB.inactiveAfterCall (rewind : Bool) (t : TCB) : TCB :=
  -- The scalar is read before the update consumes `t`, as in `restoredToRestart`.
  let p := if rewind then t.restartPc else t.registerContext.pc
  { t with registerContext := { t.registerContext with pc := p }, threadState := .Inactive }

/-- The caller left with no answer is `Inactive`. -/
@[simp] theorem TCB.inactiveAfterCall_threadState (b : Bool) (t : TCB) :
    (t.inactiveAfterCall b).threadState = .Inactive := rfl

/-- Rewound, its saved program counter is its restart PC. -/
@[simp] theorem TCB.inactiveAfterCall_true_pc (t : TCB) :
    (t.inactiveAfterCall true).registerContext.pc = t.restartPc := rfl

/-- Unrewound, it is the plain `Inactive` write: the saved context is kept. -/
theorem TCB.inactiveAfterCall_false (t : TCB) :
    t.inactiveAfterCall false = { t with threadState := .Inactive } := rfl

/-- WS-SX SX74.1: **seL4's `updateRestartPC` on a context of a thread in state
`s`** — on a `Running` thread (seL4's `ThreadState_Running`, which this model
splits into `.Running` and `.Ready`) the restart PC (`faultIp`) becomes the
program counter, so a later restart resumes the thread where it was rather than
re-issuing the system call it last made; any other context is kept, and so is
a context another core holds (`held`): that core's live frame is the thread's
registers, and its next entry saves it (`Architecture.saveVacatedFrameOnCore`)
with `faultIp` the program counter of the interrupt that took it, or rewound
to the `SVC` it was waiting to run, which seL4's stall makes `Restart`.  Out
of line, so the record it updates is its own and is written in place. -/
@[noinline] def RegisterFile.restartPcAtSuspend (held : Bool) (s : ThreadState)
    (rf : SeLe4n.RegisterFile) : SeLe4n.RegisterFile :=
  if held then rf else
  match s with
  | .Running | .Ready => { rf with faultIp := rf.pc }
  | _ => rf

/-- WS-SX SX74.1: **the record `suspend` leaves** — seL4's `suspend` after its
`cancelIPC`: `updateRestartPC` when the thread is running
(`RegisterFile.restartPcAtSuspend`), then `setThreadState(Inactive)`.  The
cancel before it leaves a blocked thread blocked or `.Restart`, never running,
so the state read here is the one seL4's `suspend` tests.  `held` says another
core holds the thread's registers, whose save then writes them. -/
@[inline] def TCB.suspended (held : Bool) (t : TCB) : TCB :=
  { t with registerContext := RegisterFile.restartPcAtSuspend held t.threadState t.registerContext,
           threadState := .Inactive }

/-- A suspended thread is `Inactive`. -/
@[simp] theorem TCB.suspended_threadState (held : Bool) (t : TCB) :
    (t.suspended held).threadState = .Inactive := rfl

/-- AK7-G (F-M05 / MEDIUM): Sanctioned extensionality lemma for `TCB`.

Use this lemma instead of `==` in any proof that requires propositional
equality of TCBs. `TCB.ext` requires each structural field to match,
`registerContext` included.  Companion to `RegisterFile.ext` (Machine.lean). -/
theorem TCB.ext {a b : TCB}
    (hTid : a.tid = b.tid) (hPrio : a.priority = b.priority) (hDom : a.domain = b.domain)
    (hCells : a.spaceCaps = b.spaceCaps) (hLinks : a.spaceLinks = b.spaceLinks)
    (hBuf : a.ipcBuffer = b.ipcBuffer)
    (hIpcO : a.ipcObjectCode = b.ipcObjectCode) (hIpcS : a.ipcStateCode = b.ipcStateCode)
    (hTs : a.threadState = b.threadState)
    (hSlice : a.timeSlice = b.timeSlice)
    (hPend : a.pendingMessage = b.pendingMessage)
    (hRC : a.registerContext = b.registerContext)
    (hBn : a.boundNotification = b.boundNotification)
    (hScC : a.scBindingScCode = b.scBindingScCode)
    (hScO : a.scBindingOwnerCode = b.scBindingOwnerCode)
    (hMcp : a.maxControlledPriority = b.maxControlledPriority)
    -- WS-SM SM5.B.4: extensionality covers the per-TCB CPU-affinity field.
    (hCpuAff : a.cpuAffinity = b.cpuAffinity)
    -- WS-SM Reply objects: extensionality covers the per-TCB reply-object links.
    (hReply : a.replyObject = b.replyObject)
    (hPendReply : a.pendingReceiveReply = b.pendingReceiveReply)
    -- WS-RR RR4 / WS-ZA ZA6.31: extensionality covers the fault record's words.
    (hPendFault : a.faultWords = b.faultWords)
    -- WS-BP BP7.9: extensionality covers the saved FP/SIMD context.
    (hFp : a.fpContext = b.fpContext)
    -- WS-ZA ZA4.4: and the notification-queue links.
    (hNPrev : a.waitPrev = b.waitPrev)
    (hNNext : a.waitNext = b.waitNext)
    -- WS-ZA ZA4.5: and the run-queue links.
    (hRCore : a.runCoreCode = b.runCoreCode) (hRPrio : a.runPrio = b.runPrio)
    -- WS-ZA ZA4.7: and what a blocked sender's capability contributed.
    (hIBadge : a.ipcBadge = b.ipcBadge) (hIBadged : a.ipcBadged = b.ipcBadged)
    (hIGrant : a.ipcCanGrant = b.ipcCanGrant)
    (hIGrantReply : a.ipcCanGrantReply = b.ipcCanGrantReply)
    (hIFault : a.ipcFaultSend = b.ipcFaultSend)
    -- WS-ZA ZA5.11: and its taint words.
    (hTaint : a.taintWords = b.taintWords)
    -- WS-ZA ZA6.6: and the context it has yielded to.
    (hYield : a.yieldToCode = b.yieldToCode)
    -- WS-WQ: and the run-leader links.
    (hLPrev : a.runLeadPrevCode = b.runLeadPrevCode)
    (hLNext : a.runLeadNextCode = b.runLeadNextCode) :
    a = b := by
  have hNPrevC : a.waitPrevWord = b.waitPrevWord := by
    show a.waitPrevCode = b.waitPrevCode
    rw [← TCB.linkCode_waitPrev a, ← TCB.linkCode_waitPrev b, hNPrev]
  have hNNextC : a.waitNextWord = b.waitNextWord := by
    show a.waitNextCode = b.waitNextCode
    rw [← TCB.linkCode_waitNext a, ← TCB.linkCode_waitNext b, hNNext]
  replace hLPrev : a.runLeadPrevWord = b.runLeadPrevWord := hLPrev
  replace hLNext : a.runLeadNextWord = b.runLeadNextWord := hLNext
  clear hNPrev hNNext
  have hReplyC : a.replyObjectCode = b.replyObjectCode := by
    rw [← SeLe4n.ReplyId.linkCode_ofLinkCode a.replyObjectCode,
      ← SeLe4n.ReplyId.linkCode_ofLinkCode b.replyObjectCode]
    exact congrArg _ hReply
  have hPendReplyC : a.pendingReceiveReplyCode = b.pendingReceiveReplyCode := by
    rw [← SeLe4n.ReplyId.linkCode_ofLinkCode a.pendingReceiveReplyCode,
      ← SeLe4n.ReplyId.linkCode_ofLinkCode b.pendingReceiveReplyCode]
    exact congrArg _ hPendReply
  have hBnC : a.boundNotificationCode = b.boundNotificationCode :=
    SeLe4n.ObjId.ofLinkCode_inj hBn
  clear hReply hPendReply hBn
  simp only [TCB.taintWords, SeLe4n.Kernel.TaintWords.mk.injEq] at hTaint
  obtain ⟨hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hTC, hTS⟩ := hTaint
  simp only [TCB.faultWords, ThreadFaultWords.mk.injEq] at hPendFault
  obtain ⟨hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14,
    hF15, hF16⟩ := hPendFault
  cases a; cases b
  simp at *
  exact ⟨hTid, hPrio, hDom, hCells, hLinks, hBuf, hIpcO, hTs, hSlice,
         hPend, hRC, hBnC, hScC, hScO, hMcp,
         hCpuAff, hReplyC, hPendReplyC, hF0, hF1, hF2, hF3, hF4, hFp, hNPrevC, hNNextC,
         hRCore, hRPrio,
         hIpcS, hIBadge, hIBadged, hIGrant, hIFault, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hTC, hTS, hYield, hIGrantReply,
         hLPrev, hLNext⟩

/-- Endpoint object model (WS-WQ, seL4 MCS's shape).

An endpoint is one wait queue and the side that waits on it, as seL4's
`endpoint_t` is a queue and a state (`EPState_Idle`, `EPState_Send`,
`EPState_Recv`).  The queue is a ring through the waiting threads' own links
(`TCB.waitPrev`, `TCB.waitNext`, the run-leader pair), held by priority and
first come within a priority (seL4 MCS's `tcbAppend`); the endpoint keeps only
its first waiter, as a link word (`0`: no thread waits, the idle state), and
whether the waiters are receivers.  Senders and callers wait on the send side.
Only one side waits at a time: a send on an endpoint receivers wait on meets
the first of them, and the other way round.

WS-LS LS3.1: the endpoint's lock is a key of the ghost lock table
(`Concurrency/Locks/LockState.lean`), not a field. -/
structure Endpoint where
  /-- The first waiter, as a link word (`SeLe4n.ThreadId.linkCode`); `0` when
      no thread waits.  The last waiter is the first one's predecessor. -/
  waitHeadCode : UInt32 := 0
  /-- Whether the waiters are receivers (seL4's `EPState_Recv`); otherwise
      senders and callers (`EPState_Send`).  Meaningless while no thread waits. -/
  receiversWait : Bool := false

/-- Equality of `Endpoint`s, decided field by field, for proofs only: no kernel
code compares two whole, so none is compiled (the suites run generated
copies). -/
noncomputable instance instDecidableEqEndpoint : DecidableEq Endpoint := fun x y =>
  decidable_of_iff (x.waitHeadCode = y.waitHeadCode ∧ x.receiversWait = y.receiversWait) (by
    cases x; cases y; simp)

namespace Endpoint

/-- The first waiter, whichever side waits. -/
@[inline] def waitHead (e : Endpoint) : Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofLinkCode e.waitHeadCode

/-- The first waiting sender or caller, if senders wait. -/
@[inline] def sendHead (e : Endpoint) : Option SeLe4n.ThreadId :=
  if e.receiversWait then none else e.waitHead

/-- The first waiting receiver, if receivers wait. -/
@[inline] def recvHead (e : Endpoint) : Option SeLe4n.ThreadId :=
  if e.receiversWait then e.waitHead else none

/-- The first waiter of one side: receivers when `isReceiveQ`, else senders. -/
@[inline] def headOf (e : Endpoint) (isReceiveQ : Bool) : Option SeLe4n.ThreadId :=
  if isReceiveQ then e.recvHead else e.sendHead

/-- The first-waiter word of one side: `0` when the other side waits. -/
@[inline] def headCodeOf (e : Endpoint) (isReceiveQ : Bool) : UInt32 :=
  if e.receiversWait == isReceiveQ then e.waitHeadCode else 0

@[simp] theorem waitHead_default : (({} : Endpoint)).waitHead = none := rfl
@[simp] theorem sendHead_default : (({} : Endpoint)).sendHead = none := rfl
@[simp] theorem recvHead_default : (({} : Endpoint)).recvHead = none := rfl

theorem headOf_eq (e : Endpoint) (isReceiveQ : Bool) :
    e.headOf isReceiveQ = SeLe4n.ThreadId.ofLinkCode (e.headCodeOf isReceiveQ) := by
  cases e with
  | mk w r => cases r <;> cases isReceiveQ <;> rfl

/-- A side's first waiter is the endpoint's word, a nonzero one, and that side
waits. -/
theorem headOf_some {e : Endpoint} {isReceiveQ : Bool} {hd : SeLe4n.ThreadId}
    (h : e.headOf isReceiveQ = some hd) :
    e.waitHeadCode = hd.word ∧ hd.word ≠ 0 ∧ e.receiversWait = isReceiveQ := by
  rcases e with ⟨w, r⟩
  rcases hd with ⟨k⟩
  have hw : SeLe4n.ThreadId.ofLinkCode w = some ⟨k⟩ ∧ r = isReceiveQ := by
    cases r <;> cases isReceiveQ <;>
      simp_all [headOf, sendHead, recvHead, waitHead]
  obtain ⟨h1, h2⟩ := hw
  unfold SeLe4n.ThreadId.ofLinkCode at h1
  by_cases h0 : w = 0
  · subst h0; simp at h1
  · rw [ite_eq_right h0] at h1; cases h1
    exact ⟨rfl, h0, h2⟩

/-- The side that waits names the endpoint's word as its first waiter. -/
theorem headOf_of_code {e : Endpoint} {isReceiveQ : Bool}
    (hr : e.receiversWait = isReceiveQ) :
    e.headOf isReceiveQ = SeLe4n.ThreadId.ofLinkCode e.waitHeadCode := by
  rw [headOf_eq]; simp [headCodeOf, hr]

end Endpoint

inductive NotificationState where
  | idle
  | waiting
  | active
  deriving DecidableEq

/-- Minimal notification object model for WS-B6.

`active` stores a single pending badge, while `waiting` tracks blocked receivers.

**The wait queue links through the waiting TCBs** (WS-ZA ZA4.4, WS-WQ).  The
notification holds the queue's first waiter as a link word (the thread's id,
`SeLe4n.ThreadId.linkCode`), and each waiter its predecessor and successor
(`TCB.waitPrev`, `TCB.waitNext`) in a ring.  Waiters are held by priority,
first come within a priority, as seL4-MCS's `tcbAppend`: a wait inserts after
walking at most one run leader a priority (`WaitRing.insert`), a signal wakes the
first waiter and a cancellation removes a waiter in constant time.  Nothing on
these paths allocates:
the list this replaced built a cell for every wait. -/
structure Notification where
  state : NotificationState
  /-- The wait queue's first waiter, as a scalar code; read through
      `Notification.waitHead`.  `0` when no thread waits.  The queue is a ring
      (WS-WQ): the last waiter is the first one's predecessor, so the
      notification keeps no second word for it. -/
  waitHeadCode : UInt32 := 0
  /-- Whether a badge is pending.  The pending badge is stored as a flag plus a
      machine word (`pendingWord`) rather than an `Option SeLe4n.Badge`: an
      `Option` around a 64-bit scalar is a heap cell, so every signal that left
      a badge pending allocated.  As fields of the notification the flag and
      the word live in its scalar area and a signal updates them in place.
      Read the pair through `Notification.pendingBadge`; write it through
      `hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero` (cleared) or
      `hasPendingBadge := true, pendingWord := b` (pending).  The word is zero
      whenever the flag is clear (`pendingWord_cleared`), so the pair and
      `Option SeLe4n.Badge` are in bijection on every notification. -/
  hasPendingBadge : Bool := false
  /-- The pending badge word; meaningful only when `hasPendingBadge`. -/
  pendingWord : SeLe4n.Badge := SeLe4n.Badge.zero
  /-- A clear flag carries the zero word, so no notification holds a word that
      its pending badge does not show (a boot configuration or any other
      constructor cannot hide content in the word).  A proof, erased at run
      time; a literal construction discharges it automatically. -/
  pendingWord_cleared : if hasPendingBadge then True else pendingWord = SeLe4n.Badge.zero := by
    first
      | exact trivial
      | exact rfl
      | assumption
  /-- WS-SM SM6.B (bound notification): the TCB bound to this notification, if
      any (the seL4 `NotificationBind` relation).  `bindNotification` sets it
      (and the dual `TCB.boundNotification`); `unbindNotification` clears it.
      When a notification with `boundTCB = some t` and *no* waiters is signalled
      while `t` is `BlockedOnReceive`, the signal is delivered directly to `t`
      (the bound-delivery path of `notificationSignalBound`) rather than stored as
      a pending badge.  Default `none` — a freshly-allocated notification is
      unbound, so every existing construction site is unaffected.  WS-ZA ZA5.2:
      stored as the thread's id (`SeLe4n.ThreadId.linkCode`, `0` for none) and read through
      the view `Notification.boundTCB`, so a bind writes no `some` cell. -/
  boundTCBCode : UInt32 := 0
  /-- WS-ZA ZA5.11: **the notification's declassification provenance**, as plain
      words: eight tag words, the count of those in use and the saturated bit,
      read through `TCB.taintWords` (`SeLe4n.Kernel.TaintWords`) and written in
      place by the taint step.  A carved notification starts with scalar zeros, the
      empty taint, so a reused id names no provenance. -/
  taintTag0 : UInt64 := 0
  taintTag1 : UInt64 := 0
  taintTag2 : UInt64 := 0
  taintTag3 : UInt64 := 0
  taintTag4 : UInt64 := 0
  taintTag5 : UInt64 := 0
  taintTag6 : UInt64 := 0
  taintTag7 : UInt64 := 0
  /-- How many of the tag words are in use. -/
  taintCount : UInt64 := 0
  /-- Tainted by everything. -/
  taintSaturated : Bool := false
  /-- **The scheduling context bound to this notification** (seL4-MCS's
      `ntfnSchedContext`), as the context's id (`0` is none), read through `Notification.schedContext`.  The context names
      the notification back (`SchedContext.notificationCode`, seL4-MCS's
      `scNotification`).  `SchedContext_Bind` on a notification capability sets
      both ends and `SchedContext_Unbind` (or finalising either object) clears
      both.  A thread with no scheduling context that takes the notification's
      word is lent the context (`maybeDonateSchedContext`), and a thread that
      blocks on it while running on that context hands it back
      (`maybeReturnSchedContext`), so a passive server bound to the
      notification runs on the context exactly while it handles a signal. -/
  schedContextCode : UInt32 := 0

/-- Equality of `Notification`s, decided field by field, for proofs only: no kernel
code compares two whole, so none is compiled (the suites run generated
copies). -/
noncomputable instance instDecidableEqNotification : DecidableEq Notification := fun x y =>
  decidable_of_iff (x.state = y.state ∧ x.waitHeadCode = y.waitHeadCode ∧
      x.hasPendingBadge = y.hasPendingBadge ∧ x.pendingWord = y.pendingWord ∧
      x.boundTCBCode = y.boundTCBCode ∧ x.taintTag0 = y.taintTag0 ∧
      x.taintTag1 = y.taintTag1 ∧ x.taintTag2 = y.taintTag2 ∧ x.taintTag3 = y.taintTag3 ∧
      x.taintTag4 = y.taintTag4 ∧ x.taintTag5 = y.taintTag5 ∧ x.taintTag6 = y.taintTag6 ∧
      x.taintTag7 = y.taintTag7 ∧ x.taintCount = y.taintCount ∧
      x.taintSaturated = y.taintSaturated ∧ x.schedContextCode = y.schedContextCode) (by
    cases x; cases y; simp)

/-- The scheduling context bound to the notification, read from its code.
Reducible, so a record update that leaves the code alone reads the old value by
`rfl`.  The code is the context's id, `0` for none (the reserved id is never
linked), written `schedContextCode := s.word`. -/
@[reducible, inline] def Notification.schedContext (n : Notification) :
    Option SeLe4n.SchedContextId :=
  SeLe4n.SchedContextId.ofLinkCode n.schedContextCode

/-- WS-ZA ZA5.11: the notification's taint words. -/
@[inline] def Notification.taintWords (n : Notification) : SeLe4n.Kernel.TaintWords :=
  { tag0 := n.taintTag0, tag1 := n.taintTag1, tag2 := n.taintTag2, tag3 := n.taintTag3,
    tag4 := n.taintTag4, tag5 := n.taintTag5, tag6 := n.taintTag6, tag7 := n.taintTag7,
    count := n.taintCount, saturated := n.taintSaturated }

/-- WS-ZA ZA5.11: the notification with its taint words written. -/
@[inline] def Notification.withTaintWords (n : Notification) (w : SeLe4n.Kernel.TaintWords) :
    Notification :=
  { n with taintTag0 := w.tag0, taintTag1 := w.tag1, taintTag2 := w.tag2,
           taintTag3 := w.tag3, taintTag4 := w.tag4, taintTag5 := w.tag5,
           taintTag6 := w.tag6, taintTag7 := w.tag7, taintCount := w.count,
           taintSaturated := w.saturated }

@[simp] theorem Notification.taintWords_withTaintWords (n : Notification)
    (w : SeLe4n.Kernel.TaintWords) : (n.withTaintWords w).taintWords = w := rfl

@[simp] theorem Notification.withTaintWords_taintWords (n : Notification) :
    n.withTaintWords n.taintWords = n := rfl

/-- WS-ZA ZA5.2: the bound thread, read from its code.  Reducible, so a record
update that leaves the code alone reads the old value by `rfl`.  Written as
`boundTCBCode := SeLe4n.ThreadId.linkCode t`. -/
@[reducible, inline] def Notification.boundTCB (n : Notification) :
    Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofLinkCode n.boundTCBCode

/-- The pending badge, if any: the `Option` view of the `hasPendingBadge` /
    `pendingWord` pair every specification and proof reads. -/
@[inline] def Notification.pendingBadge (n : Notification) : Option SeLe4n.Badge :=
  if n.hasPendingBadge then some n.pendingWord else none

@[simp] theorem Notification.pendingBadge_mk (s hd h p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc) :
    (Notification.mk s hd h p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc).pendingBadge = if h then some p else none := rfl

@[simp] theorem Notification.pendingBadge_mk_true (s hd p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc) :
    (Notification.mk s hd true p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc).pendingBadge = some p := rfl

@[simp] theorem Notification.pendingBadge_mk_false (s hd p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc) :
    (Notification.mk s hd false p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc).pendingBadge = none := rfl

/-- The first waiter, read from its scalar code. -/
@[inline] def Notification.waitHead (n : Notification) : Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofLinkCode n.waitHeadCode

@[simp] theorem Notification.waitHead_mk (s hd h p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc) :
    (Notification.mk s hd h p c b w0 w1 w2 w3 w4 w5 w6 w7 tc ts sc).waitHead = SeLe4n.ThreadId.ofLinkCode hd := rfl

@[simp] theorem Notification.ofLinkCode_waitHeadCode (n : Notification) :
    SeLe4n.ThreadId.ofLinkCode n.waitHeadCode = n.waitHead := rfl

@[simp] theorem Notification.linkCode_waitHead (n : Notification) :
    SeLe4n.ThreadId.linkCode n.waitHead = n.waitHeadCode :=
  SeLe4n.ThreadId.linkCode_ofLinkCode _

@[simp] theorem Notification.waitHead_ne_reserved (n : Notification) : n.waitHead ≠ some ⟨0⟩ :=
  SeLe4n.ThreadId.ofLinkCode_ne_reserved _

/-- WS-ZA ZA4.4, WS-WQ: the thread a notification names itself — its first
waiter.  The others are reached through the waiters' own links (`TCB.waitNext` /
`TCB.waitPrev`), not through the notification. -/
noncomputable def Notification.queueEnds (n : Notification) : List SeLe4n.ThreadId :=
  n.waitHead.toList

@[simp] theorem Notification.mem_queueEnds (n : Notification) (tid : SeLe4n.ThreadId) :
    tid ∈ n.queueEnds ↔ n.waitHead = some tid := by
  unfold Notification.queueEnds
  cases n.waitHead <;> simp [eq_comm]

/-- WS-WQ: the notification with `headCode` as its queue's first waiter: the one
write a wait, a wake and a cancellation make to it.  A queue with a first
waiter is waiting and an empty one idle; no badge is pending (a notification
with waiters holds none, and every caller writes it with the badge consumed or
absent), and the binding, the taint and the scheduling context are carried. -/
@[inline] def Notification.withWaitHead (n : Notification) (headCode : UInt32) : Notification :=
  { state := if headCode != 0 then .waiting else .idle
    waitHeadCode := headCode
    hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero
    boundTCBCode := n.boundTCBCode, taintTag0 := n.taintTag0, taintTag1 := n.taintTag1, taintTag2 := n.taintTag2, taintTag3 := n.taintTag3, taintTag4 := n.taintTag4, taintTag5 := n.taintTag5, taintTag6 := n.taintTag6, taintTag7 := n.taintTag7, taintCount := n.taintCount, taintSaturated := n.taintSaturated, schedContextCode := n.schedContextCode }

@[simp] theorem Notification.withWaitHead_waitHeadCode (n : Notification) (c : UInt32) :
    (n.withWaitHead c).waitHeadCode = c := rfl

@[simp] theorem Notification.withWaitHead_waitHead (n : Notification) (c : UInt32) :
    (n.withWaitHead c).waitHead = SeLe4n.ThreadId.ofLinkCode c := rfl

@[simp] theorem Notification.withWaitHead_state (n : Notification) (c : UInt32) :
    (n.withWaitHead c).state = if c != 0 then .waiting else .idle := rfl

@[simp] theorem Notification.withWaitHead_pendingBadge (n : Notification) (c : UInt32) :
    (n.withWaitHead c).pendingBadge = none := rfl

@[simp] theorem Notification.withWaitHead_boundTCB (n : Notification) (c : UInt32) :
    (n.withWaitHead c).boundTCB = n.boundTCB := rfl

@[simp] theorem Notification.withWaitHead_boundTCBCode (n : Notification) (c : UInt32) :
    (n.withWaitHead c).boundTCBCode = n.boundTCBCode := rfl

@[simp] theorem Notification.withWaitHead_schedContextCode (n : Notification) (c : UInt32) :
    (n.withWaitHead c).schedContextCode = n.schedContextCode := rfl

/-- The notification once a signal has woken its first waiter: `next`, the
waiter behind it, heads the queue (`none` when it waited alone).  The wake's one
write to the notification (`Notification.withWaitHead`). -/
@[inline] def Notification.withHeadPopped (n : Notification)
    (next : Option SeLe4n.ThreadId) : Notification :=
  n.withWaitHead (SeLe4n.ThreadId.linkCode next)

@[simp] theorem Notification.withHeadPopped_waitHead (n : Notification)
    (next : Option SeLe4n.ThreadId) (hNext : next ≠ some ⟨0⟩) :
    (n.withHeadPopped next).waitHead = next := by
  simp only [Notification.withHeadPopped, Notification.withWaitHead_waitHead]
  exact SeLe4n.ThreadId.ofLinkCode_linkCode _ hNext

@[simp] theorem Notification.withHeadPopped_pendingBadge (n : Notification)
    (next : Option SeLe4n.ThreadId) : (n.withHeadPopped next).pendingBadge = none := rfl

@[simp] theorem Notification.withHeadPopped_boundTCB (n : Notification)
    (next : Option SeLe4n.ThreadId) : (n.withHeadPopped next).boundTCB = n.boundTCB := rfl

/-- WS-ZA ZA5.3: the capability a CNode's slot array holds at `s`; `none` past
its end. -/
noncomputable def slotArrayGet (cells : Array (Option Capability)) (s : SeLe4n.Slot) :
    Option Capability :=
  if h : s.toNat < cells.size then cells[s.toNat] else none

/-- An index word below an array's size word is below its size. -/
theorem usize_lt_array_size {α : Type} {a : Array α} {i : USize} (h : i < a.usize) :
    i.toNat < a.size := by
  have := USize.lt_iff_toNat_lt.mp h
  simp only [Array.usize] at this
  exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)

/-- Whether slot `s` is one of `2 ^ rw` slots, decided by the specification at
the slot's number. -/
abbrev _root_.SeLe4n.Slot.decLtRadix (s : SeLe4n.Slot) (rw : Nat) :
    Decidable (s.toNat < 2 ^ rw) :=
  Nat.decLt s.toNat (2 ^ rw)

/-- The slot's bits above a radix of at most 63 are clear exactly when it is
below the radix's slot count. -/
theorem slot_shiftRight_eq_zero_iff (s : SeLe4n.Slot) {rw : Nat} (h : rw < 64) :
    s.word >>> rw.toUInt64 = 0 ↔ s.toNat < 2 ^ rw := by
  have hr : rw.toUInt64.toNat = rw := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, hr, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, UInt64.toNat_zero, Nat.div_eq_zero_iff]
  have : 0 < 2 ^ rw := Nat.two_pow_pos rw
  show _ ∨ s.toNat < _ ↔ _
  omega

/-- `Slot.decLtRadix` as compiled, for a radix below the word width: the slot's
word shifted down by the radix, so no word converts to a natural number. -/
@[inline] def _root_.SeLe4n.Slot.decLtRadixW (s : SeLe4n.Slot) (rw : Nat) (h : rw < 64) :
    Decidable (s.toNat < 2 ^ rw) :=
  decidable_of_iff (s.word >>> rw.toUInt64 = 0) (slot_shiftRight_eq_zero_iff s h)

/-- The capability a list of `(slot, capability)` pairs gives `s`: the last
pair at `s`, as inserting the pairs in order leaves it; `none` if no pair
names `s`. -/
def slotListGet (xs : List (SeLe4n.Slot × Capability)) (s : SeLe4n.Slot) :
    Option Capability :=
  xs.foldl (fun acc kv => if kv.1 = s then some kv.2 else acc) none

@[simp] theorem slotListGet_nil (s : SeLe4n.Slot) : slotListGet [] s = none := rfl

/-- A list whose slots all lie below `2 ^ rw` gives nothing at or past
`2 ^ rw`. -/
theorem slotListGet_of_bounded (rw : Nat) (xs : List (SeLe4n.Slot × Capability))
    (h : xs.all (fun p => decide (p.1.toNat < 2 ^ rw)) = true) :
    ∀ s : SeLe4n.Slot, 2 ^ rw ≤ s.toNat → slotListGet xs s = none := by
  intro s hs
  unfold slotListGet
  suffices ∀ acc : Option Capability, acc = none →
      xs.foldl (fun acc kv => if kv.1 = s then some kv.2 else acc) acc = none from
    this none rfl
  induction xs with
  | nil => intro acc hAcc; simpa using hAcc
  | cons x xs ih =>
    intro acc hAcc
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.foldl_cons]
    apply ih h.2
    have hNe : x.1 ≠ s := by intro e; subst e; omega
    simp [hNe, hAcc]

/-- WS-ZA ZA5.3: the `2 ^ rw`-entry slot array holding the capability `xs`
gives each slot below `2 ^ rw`. -/
def slotArrayOf (rw : Nat) (xs : List (SeLe4n.Slot × Capability)) :
    Array (Option Capability) :=
  Array.ofFn (n := 2 ^ rw) fun i => slotListGet xs (SeLe4n.Slot.ofNat i.val)

theorem slotArrayOf_size (rw : Nat) (xs : List (SeLe4n.Slot × Capability)) :
    (slotArrayOf rw xs).size = 2 ^ rw := by
  simp [slotArrayOf]

/-- WS-ZA ZA5.3: the slot array built from `xs` gives each slot below
`2 ^ rw` what `xs` gives it, and nothing past. -/
theorem slotArrayGet_slotArrayOf (rw : Nat) (xs : List (SeLe4n.Slot × Capability))
    (s : SeLe4n.Slot) :
    slotArrayGet (slotArrayOf rw xs) s =
      if s.toNat < 2 ^ rw then slotListGet xs s else none := by
  unfold slotArrayGet
  by_cases h : s.toNat < 2 ^ rw
  · simp [slotArrayOf, h, SeLe4n.Slot.ofNat_toNat]
  · simp [slotArrayOf, h]

theorem slotArrayGet_set (cells : Array (Option Capability)) (i : Nat) (v : Option Capability)
    (h : i < cells.size) (s : SeLe4n.Slot) :
    slotArrayGet (cells.set i v h) s = if s.toNat = i then v else slotArrayGet cells s := by
  unfold slotArrayGet
  by_cases hs : s.toNat = i
  · subst hs; simp [h]
  · simp [hs, Array.getElem_set, Ne.symm hs]

theorem slotArrayGet_setIfInBounds (cells : Array (Option Capability)) (i : Nat)
    (s : SeLe4n.Slot) :
    slotArrayGet (cells.setIfInBounds i none) s =
      if s.toNat = i then none else slotArrayGet cells s := by
  unfold slotArrayGet
  by_cases hs : s.toNat = i
  · subst hs; by_cases h : s.toNat < cells.size <;> simp [h]
  · by_cases h : s.toNat < cells.size
    · simp [h, hs, Array.getElem_setIfInBounds]; intro e; exact absurd e.symm hs
    · simp [h]

theorem slotArrayGet_mapIdx (cells : Array (Option Capability))
    (g : Nat → Option Capability → Option Capability) (s : SeLe4n.Slot) :
    slotArrayGet (cells.mapIdx g) s =
      if s.toNat < cells.size then g s.toNat (slotArrayGet cells s) else none := by
  unfold slotArrayGet
  by_cases h : s.toNat < cells.size <;> simp [h]

/-- A CNode: seL4's `cte_t` array, holding slots only.

WS-SX SX2: the guard a resolution checks at a CNode is the **capability's**
(`Capability.cnodeGuard`, `Capability.cnodeGuardSize`), as seL4's
`cnode_cap` holds it; the object holds its radix and its slots.  Each
resolution step consumes the capability's guard width plus the CNode's
`radixWidth` bits (`resolveAddressBits`).

The slots the kernel reads and writes are `caps`, eight machine words for each
of the `2 ^ radixWidth` slots, made with the CNode (seL4's `cte_t` array), so an
insert or a removal stores words in place and nothing is allocated.  The
theorems read them decoded, as an array of optional capabilities (`CNode.cells`).
The slot map the theorems state
their claims over (`CNode.slots`) is read from the array: a plain function of
the slot, so a slot at or past `2 ^ radixWidth` holds nothing, and no
uniqueness or well-formedness predicate rides along.  A CNode is built with
`CNode.ofSlots`. -/
structure CNode where
  radixWidth : Nat          -- width of slot index in bits (2^radixWidth slots)
  caps       : CapArray (2 ^ radixWidth)
  /-- No CNode is wider than `2 ^ 57` slots (seL4 bounds the radix below the
  word width too): every cell is some slot word's, and a CNode's link bytes
  (64 per slot) are counted by a word. -/
  radixWidth_le : radixWidth ≤ 57
  /-- WS-ZA ZA5.3 part 4: each slot's derivation links (seL4's mapping-database
  words in `cte_t`), `slotLinkWords` words per slot: parent, first child, next
  and previous sibling, each a CNode word and a slot word, a word of 0 meaning
  no link and any other the object's id (seL4's null pointer; no object sits at
  id 0), with the slot word beside it.  Unboxed words (`WordArray`), so a link
  is written in place and nothing is allocated. -/
  links      : WordArray
  links_size : links.bytes.size = 8 * (slotLinkWords * 2 ^ radixWidth)
  /-- WS-ZA ZA5.4 part 26: **the occupied slots, linked through the slots**:
  two words per slot, its next and its previous occupied slot (`0` for none,
  `j + 1` for slot `j`), written in place when a slot is filled or emptied, so
  a walk of the occupied slots (the zombie loop of a final delete) visits no
  empty slot and nothing is allocated (`SlotOccupancy`). -/
  occ        : WordArray
  occ_size   : occ.bytes.size = 8 * (2 * 2 ^ radixWidth)
  /-- WS-ZA ZA5.4 part 26: the first occupied slot's code (`0` for none). -/
  occHead    : UInt64
  /-- WS-ZA ZA5.4 part 26: **the links list exactly the occupied slots**, each
  once, from the head (`SlotOccupancy.Encodes`, over the words read as numbers);
  the list itself is a ghost (`CNode.occupiedList`). -/
  occ_agree  : ∃ L, SlotOccupancy.Encodes caps.view (SlotOccupancy.view occ) occHead.toNat L

/-- **The CNode's slots, decoded**: the array of optional capabilities the
theorems read (`CapArray.view`).  Proof-only: compiled code reads the words. -/
noncomputable def CNode.cells (cn : CNode) : Array (Option Capability) := cn.caps.view

theorem CNode.cells_size (cn : CNode) : cn.cells.size = 2 ^ cn.radixWidth :=
  cn.caps.size_view

/-- A CNode's slots fit the machine's address space, eight words each: its
capability words are a `WordArray`, whose bytes do. -/
theorem CNode.fits (cn : CNode) : 64 * 2 ^ cn.radixWidth < USize.size := by
  have := cn.caps.fits; omega

/-- Every slot below a CNode's width is a slot word. -/
theorem CNode.lt_word_of_lt_slots (cn : CNode) {i : Nat} (h : i < 2 ^ cn.radixWidth) :
    i < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := cn.radixWidth_le; omega))

/-- Every cell index of a CNode is a slot word. -/
theorem CNode.lt_word_of_lt_cells (cn : CNode) {i : Nat} (h : i < cn.cells.size) :
    i < 2 ^ 64 :=
  cn.lt_word_of_lt_slots (cn.cells_size ▸ h)

/-- WS-ZA ZA5.3: the slot map the theorems read: the slot array's capability at
each slot (`slotArrayGet`), so nothing at or past `2 ^ radixWidth`. -/
noncomputable def CNode.slots (cn : CNode) : SeLe4n.GhostMap SeLe4n.Slot Capability :=
  fun s => slotArrayGet cn.cells s

/-- The slot map answers every lookup as the slot array does. -/
theorem CNode.slots_agree (cn : CNode) (s : SeLe4n.Slot) :
    cn.slots.get? s = slotArrayGet cn.cells s := rfl

/-- The byte count of `2 ^ r` slots, eight words each, as the word shift
compiled code computes it. -/
theorem cnodeSlotBytes_toNat (r : Nat) (h : r ≤ 57) :
    ((64 : UInt64) <<< r.toUInt64).toNat = 64 * 2 ^ r := by
  have hr : r.toUInt64.toNat = r := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_shiftLeft, hr, Nat.mod_eq_of_lt (by omega : r < 64), Nat.shiftLeft_eq]
  have : 2 ^ r ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) h
  show 64 * 2 ^ r % 2 ^ 64 = 64 * 2 ^ r
  exact Nat.mod_eq_of_lt (by omega)

/-- **The radix a CNode takes on this machine**: the one asked for, no wider than a
slot word reaches (57 bits) and no wider than the machine's address space holds
its slots, eight words each.  On a 64-bit machine every radix up to 57 fits
(`64 * 2 ^ 57 = 2 ^ 63` bytes), so the radix is `min radix 57` there; a 32-bit
machine holds at most `2 ^ 25` slots.  A radix up to 25 fits every machine, which
the first test says without reading the address space. -/
noncomputable def cnodeRadixFor (radix : Nat) : Nat :=
  if radix ≤ 25 then radix
  else if 64 * 2 ^ min radix 57 < USize.size then min radix 57 else 25

/-- `cnodeRadixFor` as compiled: the address-space test is a word converted to the
platform's index word and back (`WordArray.roundtrip_iff`), so it makes no
number and reads no platform constant. -/
def cnodeRadixForImpl (radix : Nat) : Nat :=
  if radix ≤ 25 then radix
  else
    let r := min radix 57
    let b : UInt64 := (64 : UInt64) <<< r.toUInt64
    if b.toUSize.toUInt64 = b then r else 25

@[csimp] theorem cnodeRadixFor_eq_impl : @cnodeRadixFor = @cnodeRadixForImpl := by
  funext radix
  unfold cnodeRadixFor cnodeRadixForImpl
  split
  · rfl
  · simp only [SeLe4n.WordArray.roundtrip_iff, cnodeSlotBytes_toNat _ (Nat.min_le_right _ _)]

/-- A carved radix reaches no further than a slot word. -/
theorem cnodeRadixFor_le (radix : Nat) : cnodeRadixFor radix ≤ 57 := by
  unfold cnodeRadixFor
  split
  · omega
  · split
    · exact Nat.min_le_right _ _
    · decide

/-- A carved radix's slots fit the machine's address space. -/
theorem cnodeRadixFor_fits (radix : Nat) : 64 * 2 ^ cnodeRadixFor radix < USize.size := by
  unfold cnodeRadixFor
  split
  · rename_i h
    exact SeLe4n.WordArray.fits_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) h))
        (by decide))
  · split
    · assumption
    · exact SeLe4n.WordArray.fits_of_lt (by decide)

/-- A radix up to 25 is taken as asked. -/
theorem cnodeRadixFor_of_le {radix : Nat} (h : radix ≤ 25) : cnodeRadixFor radix = radix := by
  unfold cnodeRadixFor; rw [ite_eq_left h]

/-- On a 64-bit machine the radix is the one asked for, up to 57. -/
theorem cnodeRadixFor_of_numBits (h : System.Platform.numBits = 64) (radix : Nat) :
    cnodeRadixFor radix = min radix 57 := by
  unfold cnodeRadixFor
  have hs : 64 * 2 ^ min radix 57 < USize.size := by
    rw [USize.size, h]
    have : 2 ^ min radix 57 ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
    omega
  by_cases hSmall : radix ≤ 25
  · rw [ite_eq_left hSmall]; omega
  · rw [ite_eq_right hSmall, ite_eq_left hs]

/-- WS-ZA ZA5.3: the CNode of the given geometry holding, at each slot below
`2 ^ rw`, the capability `xs` gives it (the last pair at a repeated slot); a
slot at or past it holds nothing. -/
def CNode.ofSlots (radix : Nat)
    (xs : List (SeLe4n.Slot × Capability)) : CNode :=
  let radixWidth := cnodeRadixFor radix
  have hf : 64 * 2 ^ radixWidth < USize.size := cnodeRadixFor_fits radix
  { radixWidth := radixWidth
    caps := CapArray.ofCells (slotArrayOf radixWidth xs) (slotArrayOf_size _ _) (by omega)
    radixWidth_le := cnodeRadixFor_le radix
    links := WordArray.zeros (slotLinkWords * 2 ^ radixWidth) (by unfold slotLinkWords; omega)
    links_size := WordArray.bytes_size_zeros _ _
    occ := SlotOccupancy.buildWordsW (slotArrayOf radixWidth xs) (slotArrayOf radixWidth xs).size
      (WordArray.zeros (2 * 2 ^ radixWidth) (by omega)) 0
    occ_size := by rw [SlotOccupancy.bytes_size_buildWordsW, WordArray.bytes_size_zeros]
    occHead := SlotOccupancy.buildHeadW (slotArrayOf radixWidth xs)
      (slotArrayOf radixWidth xs).size 0
    occ_agree := by
      have hlt : (slotArrayOf radixWidth xs).size < 2 ^ 63 := by
        rw [slotArrayOf_size]
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (cnodeRadixFor_le radix))
          (by decide)
      have hb := SlotOccupancy.buildWordsW_view (slotArrayOf radixWidth xs)
        (slotArrayOf radixWidth xs).size (WordArray.zeros (2 * 2 ^ radixWidth) (by omega)) 0 hlt
        (by rw [WordArray.bytes_size_zeros]; omega)
      rw [hb.1, hb.2, SlotOccupancy.view_zeros, CapArray.view_ofCells]
      exact SlotOccupancy.build_encodes _ _ (by rw [Array.size_replicate, slotArrayOf_size]) }

/-- The built CNode's radix: the one asked for, no wider than a slot word
reaches. -/
@[simp] theorem CNode.ofSlots_radixWidth (rw : Nat) (xs : List (SeLe4n.Slot × Capability)) :
    (CNode.ofSlots rw xs).radixWidth = cnodeRadixFor rw := rfl

/-- The built CNode's slot map: what `xs` gives each slot below `2 ^ rw`, and
nothing past. -/
theorem CNode.slots_ofSlots (rw : Nat) (xs : List (SeLe4n.Slot × Capability)) (s : SeLe4n.Slot) :
    (CNode.ofSlots rw xs).slots.get? s =
      if s.toNat < 2 ^ cnodeRadixFor rw then slotListGet xs s else none := by
  show slotArrayGet (CapArray.ofCells (slotArrayOf (cnodeRadixFor rw) xs) (slotArrayOf_size _ _)
    (by have := cnodeRadixFor_fits rw; omega)).view s = _
  rw [CapArray.view_ofCells]
  exact slotArrayGet_slotArrayOf (cnodeRadixFor rw) xs s

/-- Maximum CSpace address width (matching ARM64 word size). -/
def maxCSpaceDepth : Nat := 64

/-- WS-F2: Child allocation record within an untyped memory region.
Each child records the object identity, its byte offset within the parent
untyped region, and its allocation size. -/
structure UntypedChild where
  objId : SeLe4n.ObjId
  offset : Nat
  size : Nat

/-- WS-F2: Untyped memory object — the foundational seL4 memory safety mechanism.

Models a contiguous region of physical memory `[regionBase, regionBase + regionSize)`
from which typed kernel objects are carved by `untypedRetypeObject`.

**WS-ZA ZA5.4 part 13: the free index is not the object's.**  As in seL4, where
the free pointer is the capability's `capFreeIndex`, the offset of the next carve
is each untyped capability's own word (`Capability.freeIndex`): a carve starts at
the invoked capability's index and advances it in that capability's slot.  The
object keeps what every capability to it shares: its region and its memory kind,
as `Untyped_D` in seL4's abstract specification.  What was carved from it is
proof state, kept with the derivation tree (`CapDerivationTree.carves`). -/
structure UntypedObject where
  /-- Base physical address of the untyped region. -/
  regionBase : SeLe4n.PAddr
  /-- Total size of the region in bytes, a machine word (seL4's untyped holds
      its size as `capBlockSize` bits of a word).  Read through the `regionSize`
      view. -/
  regionSizeWord : UInt64
  /-- Whether this untyped covers device memory (MMIO). Device untypeds
      cannot back TCBs, CNodes, or other kernel objects. -/
  isDevice : Bool := false

/-- Equality of `UntypedObject`s, decided field by field, for proofs only: no kernel
code compares two whole, so none is compiled (the suites run generated
copies). -/
noncomputable instance instDecidableEqUntypedObject : DecidableEq UntypedObject := fun x y =>
  decidable_of_iff (x.regionBase = y.regionBase ∧ x.regionSizeWord = y.regionSizeWord ∧
      x.isDevice = y.isDevice) (by
    cases x; cases y; simp)

namespace UntypedObject

/-- **The region's size in bytes**, the `Nat` view of its word. -/
@[inline] def regionSize (ut : UntypedObject) : Nat := ut.regionSizeWord.toNat

theorem regionSize_lt (ut : UntypedObject) : ut.regionSize < 2 ^ 64 :=
  ut.regionSizeWord.toNat_lt_size

/-- The word's `Nat` reading is the view, so a structure update's size reads as
the view of the record it updates. -/
@[simp] theorem regionSizeWord_toNat (ut : UntypedObject) :
    ut.regionSizeWord.toNat = ut.regionSize := rfl

@[simp] theorem regionSize_mk (b : SeLe4n.PAddr) (w : UInt64) (d : Bool) :
    ({ regionBase := b, regionSizeWord := w, isDevice := d } : UntypedObject).regionSize =
      w.toNat := rfl

/-- Check whether an allocation of `size` bytes at free index `idx` fits within
the region. -/
noncomputable def canAllocate (ut : UntypedObject) (idx size : Nat) : Bool :=
  size > 0 && idx + size ≤ ut.regionSize

/-- WS-ZA ZA5.4 part 13: a free index is within the region's bounds. -/
def freeIndexValid (ut : UntypedObject) (idx : Nat) : Prop :=
  idx ≤ ut.regionSize

end UntypedObject

namespace UntypedChild

/-- WS-ZA ZA5.4 part 13: every child of the list lies below free index `idx`:
what a capability's index promises, that nothing carved lies at or after it. -/
def Below (l : List UntypedChild) (idx : Nat) : Prop :=
  ∀ c ∈ l, c.offset + c.size ≤ idx

/-- No two children of the list overlap in the region they are carved from. -/
def NonOverlap (l : List UntypedChild) : Prop :=
  ∀ c₁ c₂, c₁ ∈ l → c₂ ∈ l →
    c₁ ≠ c₂ → c₁.offset + c₁.size ≤ c₂.offset ∨ c₂.offset + c₂.size ≤ c₁.offset

/-- The children of the list have distinct object identities. -/
def UniqueIds (l : List UntypedChild) : Prop :=
  ∀ c₁ c₂, c₁ ∈ l → c₂ ∈ l → c₁.objId = c₂.objId → c₁ = c₂

theorem below_nil (idx : Nat) : Below [] idx := fun _ h => nomatch h

theorem nonOverlap_nil : NonOverlap [] := fun _ _ h => nomatch h

theorem uniqueIds_nil : UniqueIds [] := fun _ _ h => nomatch h

/-- WS-ZA ZA5.4 part 14: children below an index are below every later one,
what lets a carve at the index rounded up (`alignedCarveIndex`) reuse the
bound its capability's own index carries. -/
theorem Below.mono {l : List UntypedChild} {idx idx' : Nat} (h : Below l idx)
    (hLe : idx ≤ idx') : Below l idx' := fun c hc => Nat.le_trans (h c hc) hLe

/-- A child recorded at the index its siblings lie below leaves every child
below any index at or past the new child's end. -/
theorem Below.cons {l : List UntypedChild} {ch : UntypedChild} {bound : Nat}
    (h : Below l bound) (hCh : ch.offset + ch.size ≤ bound) : Below (ch :: l) bound := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hCh
  · exact h c hc

/-- WS-F2: a child recorded at the index its siblings lie below overlaps none
of them. -/
theorem NonOverlap.cons {l : List UntypedChild} {ch : UntypedChild} (h : NonOverlap l)
    (hB : Below l ch.offset) : NonOverlap (ch :: l) := by
  intro c₁ c₂ h₁ h₂ hNe
  rcases List.mem_cons.mp h₁ with rfl | m₁ <;> rcases List.mem_cons.mp h₂ with rfl | m₂
  · exact absurd rfl hNe
  · exact .inr (hB c₂ m₂)
  · exact .inl (hB c₁ m₁)
  · exact h c₁ c₂ m₁ m₂ hNe

/-- WS-F2: a child recorded with an identity none of its siblings has keeps the
identities distinct. -/
theorem UniqueIds.cons {l : List UntypedChild} {ch : UntypedChild} (h : UniqueIds l)
    (hF : ∀ c ∈ l, c.objId ≠ ch.objId) : UniqueIds (ch :: l) := by
  intro c₁ c₂ h₁ h₂ hE
  rcases List.mem_cons.mp h₁ with rfl | m₁ <;> rcases List.mem_cons.mp h₂ with rfl | m₂
  · rfl
  · exact absurd hE.symm (hF c₂ m₂)
  · exact absurd hE (hF c₁ m₁)
  · exact h c₁ c₂ m₁ m₂ hE

/-- **Child records moved one level up**: each offset moved by `b`, the offset
of the untyped that recorded them within its own recorder. -/
noncomputable def rebase (l : List UntypedChild) (b : Nat) : List UntypedChild :=
  l.map fun c => { c with offset := b + c.offset }

/-- **seL4's derivation splice on a child list**: each record of `x` replaced by
`xs`, `x`'s own children (less any record of `x` itself), moved by that
record's offset. -/
noncomputable def adopt (l : List UntypedChild) (x : SeLe4n.ObjId) (xs : List UntypedChild) :
    List UntypedChild :=
  l.flatMap fun ch =>
    if ch.objId = x then rebase (xs.filter (·.objId ≠ x)) ch.offset else [ch]

/-- What an adoption records: a record of the old list that is not `x`'s, or one
of `x`'s children moved by the offset of `x`'s record. -/
theorem mem_adopt {l xs : List UntypedChild} {x : SeLe4n.ObjId} {c : UntypedChild} :
    c ∈ adopt l x xs ↔ (c ∈ l ∧ c.objId ≠ x) ∨
      ∃ ch ∈ l, ch.objId = x ∧ ∃ k ∈ xs, k.objId ≠ x ∧
        c = { k with offset := ch.offset + k.offset } := by
  unfold adopt rebase
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨ch, hch, hc⟩
    by_cases e : ch.objId = x
    · rw [ite_eq_left e] at hc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hk, hn⟩ := List.mem_filter.mp hk
      exact .inr ⟨ch, hch, e, k, hk, by simpa using hn, rfl⟩
    · rw [ite_eq_right e, List.mem_singleton] at hc
      subst hc; exact .inl ⟨hch, e⟩
  · rintro (⟨hc, hn⟩ | ⟨ch, hch, e, k, hk, hn, rfl⟩)
    · exact ⟨c, hc, by rw [ite_eq_right hn]; exact List.mem_singleton_self c⟩
    · exact ⟨ch, hch, by
        rw [ite_eq_left e]
        exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hk, by simpa using hn⟩, rfl⟩⟩

end UntypedChild

-- ============================================================================
-- Syscall decode types — register-sourced syscall argument decoding
-- ============================================================================

/-- Typed syscall identifier covering the modeled syscall set.
    Maps to the syscall number register value (x7 on ARM64).
    Each variant corresponds to exactly one kernel API entry point. -/
inductive OperationId where
  | send
  | receive
  | call
  | reply
  | cspaceMint
  | cspaceCopy
  | cspaceMove
  | cspaceDelete
  -- 8: retired — the in-place `lifecycleRetype` (WS-ZA ZA5.4 part 14).  Every
  -- object is carved from an untyped by `.untypedRetype`, as in seL4; the
  -- number stays reserved (`retiredNumbers`) and is never reassigned.
  | vspaceMap
  | vspaceUnmap
  -- 11-13: retired — the service registry's register, revoke and query.  The
  -- kernel keeps no service registry: naming is user space's, as in seL4; the
  -- numbers stay reserved (`retiredNumbers`) and are never reassigned.
  | notificationSignal   -- V2-A: notification signal (badge merge / wake waiter)
  | notificationWait     -- V2-A: notification wait (consume badge / block)
  | replyRecv            -- V2-C: compound reply + receive in one transition
  | schedContextConfigure  -- Z5-D: configure SchedContext parameters
  | schedContextBind       -- Z5-D: bind thread to SchedContext
  | schedContextUnbind     -- Z5-D: unbind thread from SchedContext
  | tcbSuspend             -- D1-A: suspend a thread (transition to Inactive)
  | tcbResume              -- D1-A: resume a suspended thread (transition to Ready)
  | tcbSetPriority         -- D2-B: set thread scheduling priority (MCP-bounded)
  | tcbSetMCPriority       -- D2-B: set thread maximum controlled priority
  | tcbSetIPCBuffer        -- D3-A: set thread IPC buffer address
  | tcbSetAffinity         -- WS-SM SM5.H.4: set thread CPU affinity (+ migration)
  | tcbBindNotification    -- WS-SM SM6.B: bind a notification to a TCB (seL4 NotificationBind)
  | tcbUnbindNotification  -- WS-SM SM6.B: unbind a TCB's bound notification
  | mintReplyCap           -- WS-SM SM6.D / PR #822 Phase H: derive a `.replyCap` from an `.object` cap to a retyped Reply
  | vspaceUnifyInstruction -- WS-SM SM7.D: publish freshly-written code (seL4 Page_Unify_Instruction)
  | declassify             -- WS-SM SM8.C.9: authorize and audit a cross-domain downgrade
  | auditRead              -- WS-SM SM9.A.6: read one word of the declassification audit trail
  | auditDrain             -- WS-SM SM9.A.6: drain a prefix of the declassification audit trail
  | declassifySignal       -- WS-SM SM9.C.8: a notification signal whose badge crosses a
                           -- label boundary the base policy denies, audited per hop
  | cspaceRevoke           -- WS-RR RR8.16 (`v0.35.190`): revoke a capability's derivations
                           -- (seL4_CNode_Revoke), dispatched through `cspaceRevokeCdtFinalising`
  | untypedRetype          -- WS-BP BP7.1 (`v0.36.5`): carve a frame — or since slice 4
                           -- (`v0.36.8`) a child untyped — out of an untyped the caller
                           -- holds (seL4_Untyped_Retype), through `untypedRetypeObject`
  | tcbSetSpace            -- WS-BP BP7.1 (`v0.36.11`): set a suspended thread's CSpace and
                           -- VSpace roots (seL4_TCB_SetSpace), through `copyThreadSpaces`
  | pageTableMap           -- WS-BP BP7.1 (`v0.36.12`): install an intermediate page table
                           -- (seL4_ARM_PageTable_Map), through `pageTableMap`
  | pageTableUnmap         -- WS-BP BP7.1 (`v0.36.12`): take one out
                           -- (seL4_ARM_PageTable_Unmap), through `pageTableUnmap`
  | yield                  -- WS-ZA ZA4.3: give up the rest of the caller's budget or
                           -- time slice (seL4_Yield under MCS), through `yieldOnCore`;
                           -- invokes no capability
  | schedContextConsumed   -- WS-ZA ZA6.9: read and reset a scheduling context's
                           -- consumed time (seL4_SchedContext_Consumed), through
                           -- `schedContextConsumedOnCore`
  | schedContextYieldTo    -- WS-ZA ZA6.29: yield to the thread bound to a scheduling
                           -- context (seL4_SchedContext_YieldTo), through
                           -- `schedContextYieldToOnCore`
  | irqHandlerAck          -- WS-ZA ZA6.32: re-enable an interrupt line the kernel
                           -- masked when it delivered the line's interrupt
                           -- (seL4_IRQHandler_Ack), through `irqHandlerAck`
  | irqControlGet          -- WS-ZA ZA6.32: issue an interrupt line's handler
                           -- capability (seL4_IRQControl_Get), through
                           -- `irqControlGet`
  | irqHandlerSetNotification -- WS-ZA ZA6.32: bind an interrupt line to a
                           -- notification (seL4_IRQHandler_SetNotification),
                           -- through `irqHandlerSetNotification`
  | irqHandlerClear        -- WS-ZA ZA6.32: unbind an interrupt line's
                           -- notification (seL4_IRQHandler_Clear), through
                           -- `irqHandlerClear`
  | schedContextUnbindObject -- WS-SX SX8.3: unbind one object — the thread or the
                           -- notification extra capability 0 names — from a
                           -- scheduling context (seL4_SchedContext_UnbindObject),
                           -- through `schedContextUnbindThreadObjectOnCore` and
                           -- `schedContextUnbindNotificationObject`
  | asidPoolAssign         -- WS-SX SX53.2 part 3: assign a VSpace root an ASID
                           -- from the invoked pool (seL4_ARM_ASIDPool_Assign),
                           -- through `asidPoolAssign`
  | asidControlMakePool    -- WS-SX SX53.2 part 6: make an ASID pool from a
                           -- 8 KiB untyped (seL4_ARM_ASIDControl_MakePool),
                           -- through `asidControlMakePool`
  | vspaceCleanData        -- WS-SX SX77.1: clean a range of an address space
                           -- to the Point of Coherency (seL4_ARM_VSpace_Clean_Data),
                           -- through `Architecture.vspaceFlush .clean`
  | vspaceInvalidateData   -- WS-SX SX77.1: invalidate a range of an address
                           -- space (seL4_ARM_VSpace_Invalidate_Data), performed
                           -- as a clean and invalidate (`CacheFlushOp.dataWrite`)
  | vspaceCleanInvalidateData -- WS-SX SX77.1: clean and invalidate a range of an
                           -- address space (seL4_ARM_VSpace_CleanInvalidate_Data)
  | pageCleanData          -- WS-SX SX77.1: clean a range of a mapped frame
                           -- (seL4_ARM_Page_Clean_Data), through
                           -- `Architecture.pageFlush .clean`
  | pageInvalidateData     -- WS-SX SX77.1: invalidate a range of a mapped frame
                           -- (seL4_ARM_Page_Invalidate_Data), performed as a
                           -- clean and invalidate
  | pageCleanInvalidateData -- WS-SX SX77.1: clean and invalidate a range of a
                           -- mapped frame (seL4_ARM_Page_CleanInvalidate_Data)
  | pageUnifyInstruction   -- WS-SX SX77.1: make a range of a mapped frame's
                           -- instructions coherent with its data
                           -- (seL4_ARM_Page_Unify_Instruction)
  | pageGetAddress         -- WS-SX SX77.1: the physical address of a frame
                           -- (seL4_ARM_Page_GetAddress), one message register
  | tcbSetTimeoutEndpoint  -- WS-SX SX68.1: set a thread's timeout-fault endpoint,
                           -- extra capability 0 (seL4_TCB_SetTimeoutEndpoint),
                           -- through `setTimeoutEndpoint`
  | tcbReadRegisters       -- WS-SX SX74.1: a thread's registers in seL4's
                           -- order (seL4_TCB_ReadRegisters)
  | tcbWriteRegisters      -- WS-SX SX74.1: set a thread's registers
                           -- (seL4_TCB_WriteRegisters)
  | tcbCopyRegisters       -- WS-SX SX74.1: copy one thread's registers to
                           -- another (seL4_TCB_CopyRegisters)
  | untypedDescribe        -- WS-SX SX77.2: an untyped's start, size, device
                           -- flag and whether anything was carved from it (a
                           -- seLe4n extension)
  | cnodeSlotOccupied      -- WS-SX SX77.2: whether a slot of the invoked CNode
                           -- holds a capability (a seLe4n extension)
deriving DecidableEq

/- The kernel compares `OperationId`s: the derived index comparison is inlined at each
use, so none is compiled on its own. -/
attribute [inline] instDecidableEqOperationId

/-- `OperationId`'s default, for proofs only: no kernel code asks for one, so it
compiles to nothing (WS-KI KI2). -/
noncomputable instance : Inhabited OperationId := ⟨.send⟩

namespace OperationId

/-- **The operation's internal code.**  WS-SX SX7.1: no register holds it.  The
    syscall number register holds one of seL4-MCS's eleven syscalls
    (`Syscall`), and the kernel selects the operation from that syscall, the
    invoked capability's type and the message label (`Syscall.selectOperation`),
    as seL4's `handleInvocation`, `decodeInvocation` and `handleRecv` do.  The
    code is what the entry's router branches on.  Injective. -/
@[inline] def toNat : OperationId → Nat
  | .send            => 0
  | .receive         => 1
  | .call            => 2
  | .reply           => 3
  | .cspaceMint      => 4
  | .cspaceCopy      => 5
  | .cspaceMove      => 6
  | .cspaceDelete    => 7
  | .vspaceMap       => 9
  | .vspaceUnmap     => 10
  | .notificationSignal => 14
  | .notificationWait   => 15
  | .replyRecv          => 16
  | .schedContextConfigure => 17
  | .schedContextBind      => 18
  | .schedContextUnbind    => 19
  | .tcbSuspend            => 20
  | .tcbResume             => 21
  | .tcbSetPriority        => 22
  | .tcbSetMCPriority      => 23
  | .tcbSetIPCBuffer       => 24
  | .tcbSetAffinity        => 25
  | .tcbBindNotification   => 26
  | .tcbUnbindNotification => 27
  | .mintReplyCap          => 28
  | .vspaceUnifyInstruction => 29
  | .declassify            => 30
  | .auditRead             => 31
  | .auditDrain            => 32
  | .declassifySignal      => 33
  | .cspaceRevoke          => 35
  | .untypedRetype         => 36
  | .tcbSetSpace           => 38
  | .pageTableMap          => 39
  | .pageTableUnmap        => 40
  | .yield                 => 41
  | .schedContextConsumed  => 42
  | .schedContextYieldTo   => 43
  | .irqHandlerAck         => 44
  | .irqControlGet         => 45
  | .irqHandlerSetNotification => 46
  | .irqHandlerClear       => 47
  | .schedContextUnbindObject => 48
  | .asidPoolAssign        => 49
  | .asidControlMakePool   => 50
  | .vspaceCleanData => 51
  | .vspaceInvalidateData => 52
  | .vspaceCleanInvalidateData => 53
  | .pageCleanData => 54
  | .pageInvalidateData => 55
  | .pageCleanInvalidateData => 56
  | .pageUnifyInstruction => 57
  | .pageGetAddress => 58
  | .tcbSetTimeoutEndpoint => 59
  | .tcbReadRegisters => 60
  | .tcbWriteRegisters => 61
  | .tcbCopyRegisters => 62
  | .untypedDescribe => 63
  | .cnodeSlotOccupied => 64

/-- Total number of modeled syscalls (variants). -/
def count : Nat := 59

/-- One past the largest syscall number: every number below it is a variant's
    or a retired one. -/
def encodingBound : Nat := 65

/-- Retired operation codes, never reassigned: `8`, the in-place lifecycle
    retype (WS-ZA ZA5.4 part 14); `34`, the fault-handler configuration that
    `tcbSetSpace` now carries as its extra capability 0 (WS-SX SX6.5); and
    `37`, the untyped reset, which seL4 performs inside `Untyped_Retype`
    (`resetUntypedCap`), as the carve does (`retypeFreeIndex`) (WS-SX SX7.1);
    and `11` to `13`, the service registry's register, revoke and query: the
    kernel keeps no service registry, and naming is user space's, as in
    seL4. -/
noncomputable def retiredNumbers : List Nat := [8, 11, 12, 13, 34, 37]

/-- Decode a natural number to a syscall identifier.
    Returns `none` for values outside the modeled set. -/
@[inline] def ofNat? : Nat → Option OperationId
  | 0  => some .send
  | 1  => some .receive
  | 2  => some .call
  | 3  => some .reply
  | 4  => some .cspaceMint
  | 5  => some .cspaceCopy
  | 6  => some .cspaceMove
  | 7  => some .cspaceDelete
  | 9  => some .vspaceMap
  | 10 => some .vspaceUnmap
  | 14 => some .notificationSignal
  | 15 => some .notificationWait
  | 16 => some .replyRecv
  | 17 => some .schedContextConfigure
  | 18 => some .schedContextBind
  | 19 => some .schedContextUnbind
  | 20 => some .tcbSuspend
  | 21 => some .tcbResume
  | 22 => some .tcbSetPriority
  | 23 => some .tcbSetMCPriority
  | 24 => some .tcbSetIPCBuffer
  | 25 => some .tcbSetAffinity
  | 26 => some .tcbBindNotification
  | 27 => some .tcbUnbindNotification
  | 28 => some .mintReplyCap
  | 29 => some .vspaceUnifyInstruction
  | 30 => some .declassify
  | 31 => some .auditRead
  | 32 => some .auditDrain
  | 33 => some .declassifySignal
  | 35 => some .cspaceRevoke
  | 36 => some .untypedRetype
  | 38 => some .tcbSetSpace
  | 39 => some .pageTableMap
  | 40 => some .pageTableUnmap
  | 41 => some .yield
  | 42 => some .schedContextConsumed
  | 43 => some .schedContextYieldTo
  | 44 => some .irqHandlerAck
  | 45 => some .irqControlGet
  | 46 => some .irqHandlerSetNotification
  | 47 => some .irqHandlerClear
  | 48 => some .schedContextUnbindObject
  | 49 => some .asidPoolAssign
  | 50 => some .asidControlMakePool
  | 51 => some .vspaceCleanData
  | 52 => some .vspaceInvalidateData
  | 53 => some .vspaceCleanInvalidateData
  | 54 => some .pageCleanData
  | 55 => some .pageInvalidateData
  | 56 => some .pageCleanInvalidateData
  | 57 => some .pageUnifyInstruction
  | 58 => some .pageGetAddress
  | 59 => some .tcbSetTimeoutEndpoint
  | 60 => some .tcbReadRegisters
  | 61 => some .tcbWriteRegisters
  | 62 => some .tcbCopyRegisters
  | 63 => some .untypedDescribe
  | 64 => some .cnodeSlotOccupied
  | _  => none

/-- AC4-D/IF-01: Exhaustive list of all OperationId variants. Used by the enforcement
    boundary completeness witness to ensure every syscall is classified. The
    `all_length` theorem provides a compile-time check that this list stays in
    sync with the `count` constant. -/
noncomputable def all : List OperationId :=
  [ .send, .receive, .call, .reply
  , .cspaceMint, .cspaceCopy, .cspaceMove, .cspaceDelete
  , .vspaceMap, .vspaceUnmap
  , .notificationSignal, .notificationWait, .replyRecv
  , .schedContextConfigure, .schedContextBind, .schedContextUnbind
  , .tcbSuspend, .tcbResume, .tcbSetPriority, .tcbSetMCPriority
  , .tcbSetIPCBuffer, .tcbSetAffinity
  , .tcbBindNotification, .tcbUnbindNotification
  , .mintReplyCap, .vspaceUnifyInstruction, .declassify
  , .auditRead, .auditDrain, .declassifySignal
  , .cspaceRevoke, .untypedRetype, .tcbSetSpace
  , .pageTableMap, .pageTableUnmap, .yield, .schedContextConsumed
  , .schedContextYieldTo, .irqHandlerAck, .irqControlGet
  , .irqHandlerSetNotification, .irqHandlerClear, .schedContextUnbindObject
  , .asidPoolAssign, .asidControlMakePool
  , .vspaceCleanData, .vspaceInvalidateData, .vspaceCleanInvalidateData
  , .pageCleanData, .pageInvalidateData, .pageCleanInvalidateData, .pageUnifyInstruction
  , .pageGetAddress, .tcbSetTimeoutEndpoint
  , .tcbReadRegisters, .tcbWriteRegisters, .tcbCopyRegisters
  , .untypedDescribe, .cnodeSlotOccupied ]

/-- AC4-D: Compile-time check — `all` has exactly `count` elements.
    Fails at compile time if a variant is added to the inductive but not to `all`. -/
theorem all_length : all.length = count := by rfl

/-- AC4-D: Every OperationId is a member of `all`. -/
theorem all_complete (s : OperationId) : s ∈ all := by
  cases s <;> decide

/-- Round-trip: encoding then decoding a OperationId recovers the original. -/
theorem ofNat_toNat (s : OperationId) : OperationId.ofNat? s.toNat = some s := by
  cases s <;> rfl

/-- Round-trip: decoding then encoding preserves the numeric value.

S4-I: This proof uses a uniform `match`/`simp`/`subst` pattern for each of
the modeled syscall variants plus a wildcard case. The `cases s <;> rfl` approach
used for `ofNat_toNat` is not applicable here because the hypothesis is on `n`
(a `Nat`) rather than on a finite inductive type. A `decide`-based approach
would require `BEq`/`DecidableEq` on the `Option OperationId × Nat` pair and
scales poorly for larger enums. The current explicit case enumeration is the
most robust approach for Lean 4's pattern matching. -/
theorem toNat_ofNat {n : Nat} {s : OperationId} (h : OperationId.ofNat? n = some s) :
    s.toNat = n := by
  revert s
  match n with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6
  | 7  | 8  | 9  | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25
  | 26 | 27 | 28 | 29 | 30
  | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44
  | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58
  | 59 | 60 | 61 | 62 | 63 | 64 =>
    intro s h; simp [ofNat?] at h <;> (subst h; rfl)
  | n + 65 => intro s h; simp [ofNat?] at h

/-- Injectivity: the toNat encoding is injective. -/
theorem toNat_injective {a b : OperationId} (h : a.toNat = b.toNat) : a = b := by
  have ha := ofNat_toNat a
  have hb := ofNat_toNat b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

/-- Every number below `encodingBound` decodes to a syscall exactly when it is
    not retired, and none at or past it does. -/
theorem ofNat?_isSome_iff (n : Nat) :
    (ofNat? n).isSome = (decide (n < encodingBound) && !retiredNumbers.contains n) := by
  match n with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6
  | 7  | 8  | 9  | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25
  | 26 | 27 | 28 | 29 | 30
  | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44
  | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58
  | 59 | 60 | 61 | 62 | 63 | 64 => rfl
  | n + 65 => unfold encodingBound; simp [ofNat?, retiredNumbers]

/-- The retired in-place retype's number names no syscall. -/
theorem ofNat?_retired : ofNat? 8 = none := rfl

end OperationId

/-- **seL4-MCS's eleven syscalls** (`libsel4/include/api/syscall.xml`, the
`api-mcs` set, in its order).  WS-SX SX7.2: the syscall number register (`x7`)
holds one of these as seL4 numbers them, `-1` (`Call`) to `-11` (`Yield`) as a
two's-complement word (`Syscall.word`).  The operation a syscall performs is
selected from it, the invoked capability's type and the message label
(`Syscall.selectOperation`). -/
inductive Syscall where
  | call
  | replyRecv
  | nbSendRecv
  | nbSendWait
  | send
  | nbSend
  | recv
  | nbRecv
  | wait
  | nbWait
  | yield

/-- `Syscall`'s equality, for proofs only: no kernel code compares two of them,
so it compiles to nothing (WS-KI KI2). -/
noncomputable instance : DecidableEq Syscall :=
  decEqVia Syscall.ctorIdx fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

namespace Syscall

/-- The syscall's number negated: `Call` is 1, `Yield` 11, so the register holds
`2 ^ 64 - number` (`word`). -/
@[inline] def number : Syscall → Nat
  | .call => 1
  | .replyRecv => 2
  | .nbSendRecv => 3
  | .nbSendWait => 4
  | .send => 5
  | .nbSend => 6
  | .recv => 7
  | .nbRecv => 8
  | .wait => 9
  | .nbWait => 10
  | .yield => 11

/-- The syscall a negated number names. -/
@[inline] def ofNumber? : Nat → Option Syscall
  | 1 => some .call
  | 2 => some .replyRecv
  | 3 => some .nbSendRecv
  | 4 => some .nbSendWait
  | 5 => some .send
  | 6 => some .nbSend
  | 7 => some .recv
  | 8 => some .nbRecv
  | 9 => some .wait
  | 10 => some .nbWait
  | 11 => some .yield
  | _ => none

/-- The register word seL4 numbers the syscall with: `-number`. -/
@[inline] def word (s : Syscall) : UInt64 := 0 - s.number.toUInt64

/-- The register word of the syscall numbered `n`, the number the seam takes
(`word` at a syscall's own number, `word_eq_wordOfNumber`). -/
@[inline] def wordOfNumber (n : UInt32) : UInt64 := 0 - n.toUInt64

/-- The number a register word carries, as the seam takes it: the word
negated, narrowed (exact for every word `ofWord?` names a syscall by). -/
@[inline] def numberOfWord (w : UInt64) : UInt32 := (0 - w).toUInt32

/-- The syscall a register word names: the word negated, read as a number
only below `2 ^ 32` and through its low 32 bits, so a full-width word builds
no heap number. -/
@[inline] def ofWord? (w : UInt64) : Option Syscall :=
  if (0 - w) < 0x100000000 then ofNumber? (0 - w).toUInt32.toNat else none

theorem ofNumber?_number (s : Syscall) : ofNumber? s.number = some s := by
  cases s <;> rfl

theorem word_eq_wordOfNumber (s : Syscall) : s.word = wordOfNumber s.number.toUInt32 := by
  cases s <;> rfl

theorem numberOfWord_word (s : Syscall) : numberOfWord s.word = s.number.toUInt32 := by
  cases s <;> rfl

theorem ofWord?_word (s : Syscall) : ofWord? s.word = some s := by
  cases s <;> decide

/-- **Whether a register word names a syscall**, on the word alone: its
negation is one of the eleven numbers (`ofWord?`'s `isSome`,
`isSome_ofWord?`), read with no heap number. -/
@[inline] def wordNames (w : UInt64) : Bool := 0 - w - 1 < 11

private theorem isSome_ofNumber?_small :
    ∀ n, n < 12 → (ofNumber? n).isSome = decide (UInt64.ofNat n - 1 < 11) := by
  decide

theorem isSome_ofWord? (w : UInt64) : (ofWord? w).isSome = wordNames w := by
  unfold ofWord? wordNames
  generalize (0 - w) = v
  by_cases h : v < 0x100000000
  · rw [ite_eq_left h]
    have hv32 : v.toUInt32.toNat = v.toNat := by
      rw [UInt64.toNat_toUInt32]
      exact Nat.mod_eq_of_lt (by simpa [UInt64.lt_iff_toNat_lt] using h)
    rw [hv32]
    rcases Nat.lt_or_ge v.toNat 12 with hSmall | hSmall
    · have hv : v = UInt64.ofNat v.toNat := by simp
      rw [isSome_ofNumber?_small v.toNat hSmall, ← hv]
    · have hN : ofNumber? v.toNat = none := by
        unfold ofNumber?; split <;> first | rfl | omega
      rw [hN]
      symm; simp only [Option.isSome_none, decide_eq_false_iff_not]
      have h1 : (1 : UInt64) ≤ v := by rw [UInt64.le_iff_toNat_le]; simp; omega
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ h1]; simp; omega
  · rw [ite_eq_right h]
    symm; simp only [Option.isSome_none, decide_eq_false_iff_not]
    rw [UInt64.lt_iff_toNat_lt] at h; simp at h
    have h1 : (1 : UInt64) ≤ v := by rw [UInt64.le_iff_toNat_le]; simp; omega
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ h1]; simp; omega

theorem number_injective {a b : Syscall} (h : a.number = b.number) : a = b := by
  have ha := ofNumber?_number a
  rw [h, ofNumber?_number b] at ha
  exact (Option.some.inj ha).symm

/-- seL4's `handleInvocation` with `isCall`: only a `Call` is answered with an
error (`syscall.c`, `if (isCall) replyFromKernel_error`). -/
@[inline] def isCall : Syscall → Bool
  | .call => true
  | _ => false

/-- The syscalls that invoke a capability first (`handleInvocation`). -/
@[inline] def invokes : Syscall → Bool
  | .call | .send | .nbSend | .replyRecv | .nbSendRecv | .nbSendWait => true
  | _ => false

/-- The invocations seL4 runs with `isBlocking`: a failed lookup of the invoked
capability is delivered as a capability fault only on these
(`handleInvocation`, `if (isBlocking) handleFault`). -/
@[inline] def invocationBlocks : Syscall → Bool
  | .call | .send => true
  | _ => false

/-- **The invocations whose failed lookup is dropped**: seL4's `handleSyscall`
runs `handleInvocation` with `isBlocking = false` for `NBSend` and for the
invoke phase of `ReplyRecv`, `NBSendRecv` and `NBSendWait`, so a failed lookup
of the capability they invoke raises no fault (`if (isBlocking)
handleFault`).  A receive-phase lookup fault is never dropped (`handleRecv`
calls `handleFault` unconditionally). -/
@[inline] def dropsInvocationFault (s : Syscall) : Bool := s.invokes && !s.invocationBlocks

theorem dropsInvocationFault_iff (s : Syscall) :
    s.dropsInvocationFault = true ↔
      s = .nbSend ∨ s = .replyRecv ∨ s = .nbSendRecv ∨ s = .nbSendWait := by
  cases s <;> decide

/-- `dropsInvocationFault` of the syscall the seam's number names, tested on
the number itself; `false` for a number naming no syscall. -/
@[inline] def numberDropsInvocationFault (n : UInt32) : Bool :=
  n == 2 || n == 3 || n == 4 || n == 6

theorem numberDropsInvocationFault_number (s : Syscall) :
    numberDropsInvocationFault s.number.toUInt32 = s.dropsInvocationFault := by
  cases s <;> decide

/-- **The syscalls whose success writes no register of the caller**: `Send`
and `NBSend` (seL4's `handleInvocation` answers a completed invocation with
`replyFromKernel_success_empty` only `if (isCall)`, and an invocation that
returns a value writes it only for a `Call`, as `invokeTCB_ReadRegisters` and
`setConsumed` do), and `Yield` (`handleYield` writes no register).  Every other
syscall either replies to a `Call` or receives. -/
@[inline] def returnsNothing : Syscall → Bool
  | .send | .nbSend | .yield => true
  | _ => false

/-- `returnsNothing` of the syscall the seam's number names, tested on the
number itself; `false` for a number naming no syscall. -/
@[inline] def numberReturnsNothing (n : UInt32) : Bool :=
  n == 5 || n == 6 || n == 11

theorem numberReturnsNothing_number (s : Syscall) :
    numberReturnsNothing s.number.toUInt32 = s.returnsNothing := by
  cases s <;> decide

/-- The receives seL4 runs with `isBlocking` (`handleRecv`). -/
@[inline] def receiveBlocks : Syscall → Bool
  | .recv | .wait | .replyRecv | .nbSendRecv | .nbSendWait => true
  | _ => false

/-- **`sendIPC`'s `blocking`, read from the trapped syscall word**:
`handleInvocation`'s `isBlocking`, `true` only for `Send`'s and `Call`'s words
(`wordSendBlocks_word`), so the send of `NBSend` and the invoke phase of
`ReplyRecv`, `NBSendRecv` and `NBSendWait` never block.  A Bool test on the
word, so the entry builds no `Option Syscall` to ask it. -/
@[inline] def wordSendBlocks (w : UInt64) : Bool :=
  w == Syscall.send.word || w == Syscall.call.word

/-- **`receiveIPC`'s and `receiveSignal`'s `isBlocking`, read from the
trapped syscall word** (`handleRecv`): `false` only for `NBRecv`'s and
`NBWait`'s words; every other syscall's receive, and a word naming no
syscall, blocks (`wordReceiveBlocks_word`). -/
@[inline] def wordReceiveBlocks (w : UInt64) : Bool :=
  !(w == Syscall.nbRecv.word || w == Syscall.nbWait.word)

/-- At a syscall's own word, `wordSendBlocks` is `invocationBlocks`. -/
theorem wordSendBlocks_word (s : Syscall) : wordSendBlocks s.word = s.invocationBlocks := by
  cases s <;> decide

/-- At a receiving syscall's own word, `wordReceiveBlocks` is `receiveBlocks`. -/
theorem wordReceiveBlocks_word (s : Syscall)
    (h : s = .recv ∨ s = .nbRecv ∨ s = .wait ∨ s = .nbWait ∨ s = .replyRecv ∨
      s = .nbSendRecv ∨ s = .nbSendWait) :
    wordReceiveBlocks s.word = s.receiveBlocks := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The receives seL4 runs with `canReply` (`handleRecv(_, true)`): the reply
capability is read from `replyRegister`. -/
@[inline] def receiveCanReply : Syscall → Bool
  | .recv | .nbRecv | .replyRecv | .nbSendRecv => true
  | _ => false

/-- **`handleRecv`'s `canReply`, read from the trapped syscall word**: `true`
for the words of `Recv`, `NBRecv`, `ReplyRecv` and `NBSendRecv`
(`wordCanReply_word`), whose receive on an endpoint looks the reply capability
up from `replyRegister` (seL4-MCS `lookupReply`); `false` for `Wait`, `NBWait`,
`NBSendWait` and every other word, whose receive passes no reply capability.  A
Bool test on the word, so the entry builds no `Option Syscall` to ask it. -/
@[inline] def wordCanReply (w : UInt64) : Bool :=
  w == Syscall.recv.word || w == Syscall.nbRecv.word || w == Syscall.replyRecv.word ||
    w == Syscall.nbSendRecv.word

/-- At a syscall's own word, `wordCanReply` is `receiveCanReply`. -/
theorem wordCanReply_word (s : Syscall) : wordCanReply s.word = s.receiveCanReply := by
  cases s <;> decide

end Syscall

/-- **seL4's `isCall`, read from the thread's trapped syscall word**: the word
in the syscall-number register (`x7`) is `Call`'s.  seL4's `handleInvocation`
writes an invocation's reply only when `isCall` (`replyFromKernel` under
`if (isCall)`, and `setConsumed(.., call)`); a `Send` or an `NBSend` of the same
invocation writes nothing. -/
@[inline] def _root_.SeLe4n.Model.TCB.trappedCall (t : TCB) : Bool :=
  SeLe4n.readRegWord t.registerContext SeLe4n.arm64DefaultLayout.syscallNumReg ==
    SeLe4n.Model.Syscall.call.word

namespace OperationId

/-- **The invocation label of an operation**, seL4's generated
`invocation_label` for aarch64 with MCS and SMP (no hardware debug API, no
hypervisor, no SMMU), from `object-api.xml`, `object-api-sel4-arch.xml` and
`object-api-arch.xml` as `invocation_header_gen.py` numbers them.  The
model-only operations take labels after seL4's last (56,
`ARMIRQIssueIRQHandlerTriggerCore`).  `none` for the operations no label
selects: the IPC operations, which the capability's type selects, and the
yield, a syscall of its own.  Labels 67 to 90 are held for the hypervisor's
operations (WS-VZ VZ2), so the untyped description and the slot query take
91 and 92 (WS-SX SX77.2).  The VSpace map is invoked on the frame
capability (WS-SX SX6.3), under seL4's `ARMPageMap`; the unmap is invoked on
the VSpace root, under seL4's `ARMPageUnmap`. -/
noncomputable def label? : OperationId → Option Nat
  | .untypedRetype => some 1
  | .tcbReadRegisters => some 2
  | .tcbWriteRegisters => some 3
  | .tcbCopyRegisters => some 4
  | .tcbSetPriority => some 6
  | .tcbSetMCPriority => some 7
  | .tcbSetTimeoutEndpoint => some 9
  | .tcbSetIPCBuffer => some 10
  | .tcbSetSpace => some 11
  | .tcbSuspend => some 12
  | .tcbResume => some 13
  | .tcbBindNotification => some 14
  | .tcbUnbindNotification => some 15
  | .cspaceRevoke => some 18
  | .cspaceDelete => some 19
  | .cspaceCopy => some 21
  | .cspaceMint => some 22
  | .cspaceMove => some 23
  | .irqControlGet => some 26
  | .irqHandlerAck => some 27
  | .irqHandlerSetNotification => some 28
  | .irqHandlerClear => some 29
  | .schedContextConfigure => some 33
  | .schedContextBind => some 34
  | .schedContextUnbind => some 35
  | .schedContextUnbindObject => some 36
  | .schedContextConsumed => some 37
  | .schedContextYieldTo => some 38
  | .vspaceCleanData => some 39
  | .vspaceInvalidateData => some 40
  | .vspaceCleanInvalidateData => some 41
  | .vspaceUnifyInstruction => some 42
  | .pageTableMap => some 44
  | .pageTableUnmap => some 45
  | .vspaceMap => some 46
  | .vspaceUnmap => some 47
  | .pageCleanData => some 48
  | .pageInvalidateData => some 49
  | .pageCleanInvalidateData => some 50
  | .pageUnifyInstruction => some 51
  | .pageGetAddress => some 52
  | .asidControlMakePool => some 53
  | .asidPoolAssign => some 54
  | .mintReplyCap => some 60
  | .declassify => some 61
  | .auditRead => some 62
  | .auditDrain => some 63
  | .declassifySignal => some 64
  | .tcbSetAffinity => some 66
  | .untypedDescribe => some 91
  | .cnodeSlotOccupied => some 92
  | .send | .receive | .call | .reply | .notificationSignal | .notificationWait
  | .replyRecv | .yield => none

/-- **The syscall a user issues an operation with**, as libsel4's stubs do
(the Rust mirror is `sele4n_types::OperationId::syscall`): a labelled
invocation is a `Call`, its result and its error coming back; a send, a
signal and a reply through a reply capability are a `Send`; a wait is a
`Wait`, a receive a `Recv`. -/
noncomputable def syscall : OperationId → Syscall
  | .send | .reply | .notificationSignal => .send
  | .receive => .recv
  | .notificationWait => .wait
  | .replyRecv => .replyRecv
  | .yield => .yield
  | _ => .call

/-- The message-info word an operation is issued with: `msgInfo` with the
operation's label in seL4's label field (bits 12 and up), or unchanged for the
operations no label selects. -/
noncomputable def msgInfoWithLabel (sid : OperationId) (msgInfo : UInt64) : UInt64 :=
  match sid.label? with
  | some l => (msgInfo &&& (0xFFF : UInt64)) ||| (l.toUInt64 <<< (12 : UInt64))
  | none => msgInfo

/-- The operation an invocation label names, `label?`'s inverse. -/
noncomputable def ofLabel? : Nat → Option OperationId
  | 1 => some .untypedRetype
  | 2 => some .tcbReadRegisters
  | 3 => some .tcbWriteRegisters
  | 4 => some .tcbCopyRegisters
  | 6 => some .tcbSetPriority
  | 7 => some .tcbSetMCPriority
  | 9 => some .tcbSetTimeoutEndpoint
  | 10 => some .tcbSetIPCBuffer
  | 11 => some .tcbSetSpace
  | 12 => some .tcbSuspend
  | 13 => some .tcbResume
  | 14 => some .tcbBindNotification
  | 15 => some .tcbUnbindNotification
  | 18 => some .cspaceRevoke
  | 19 => some .cspaceDelete
  | 21 => some .cspaceCopy
  | 22 => some .cspaceMint
  | 23 => some .cspaceMove
  | 26 => some .irqControlGet
  | 27 => some .irqHandlerAck
  | 28 => some .irqHandlerSetNotification
  | 29 => some .irqHandlerClear
  | 33 => some .schedContextConfigure
  | 34 => some .schedContextBind
  | 35 => some .schedContextUnbind
  | 36 => some .schedContextUnbindObject
  | 37 => some .schedContextConsumed
  | 38 => some .schedContextYieldTo
  | 39 => some .vspaceCleanData
  | 40 => some .vspaceInvalidateData
  | 41 => some .vspaceCleanInvalidateData
  | 42 => some .vspaceUnifyInstruction
  | 44 => some .pageTableMap
  | 45 => some .pageTableUnmap
  | 46 => some .vspaceMap
  | 47 => some .vspaceUnmap
  | 48 => some .pageCleanData
  | 49 => some .pageInvalidateData
  | 50 => some .pageCleanInvalidateData
  | 51 => some .pageUnifyInstruction
  | 52 => some .pageGetAddress
  | 53 => some .asidControlMakePool
  | 54 => some .asidPoolAssign
  | 60 => some .mintReplyCap
  | 61 => some .declassify
  | 62 => some .auditRead
  | 63 => some .auditDrain
  | 64 => some .declassifySignal
  | 66 => some .tcbSetAffinity
  | 91 => some .untypedDescribe
  | 92 => some .cnodeSlotOccupied
  | _ => none

/-- The label round trip. -/
theorem ofLabel?_label? {sid : OperationId} {l : Nat} (h : sid.label? = some l) :
    ofLabel? l = some sid := by
  cases sid <;> simp [label?] at h <;> subst h <;> rfl

theorem label?_ofLabel? {l : Nat} {sid : OperationId} (h : ofLabel? l = some sid) :
    sid.label? = some l := by
  unfold ofLabel? at h
  split at h <;> (try simp at h) <;> (subst h; rfl)

end OperationId

/-- Decoded message-info word layout, matching seL4's `seL4_MessageInfo_t`.
    Encodes the metadata carried in the message-info register (x1 on ARM64):
    - `length`: number of message registers used (0..120)
    - `extraCaps`: number of extra capabilities transferred (0..3)
    - `capsUnwrapped`: which of the extra capabilities the transfer unwrapped
      to their badge (bit `i` for capability `i`, 0..7), seL4's
      `capsUnwrapped`; the kernel sets it on delivery and ignores a sender's
    - `label`: user-specified label/tag for message discrimination

AK7-D (F-M02 / MEDIUM): The raw constructor `MessageInfo.mk` bypasses the
`maxLabel` check and the `length`/`extraCaps` bounds. Construction sites
should prefer `MessageInfo.mkChecked` (below), which returns `none` if any
field exceeds its seL4 bound. `MessageInfo.mk` is retained for test
fixtures and decode-path success branches where bounds are already
established by context. -/
structure MessageInfo where
  length    : Nat
  extraCaps : Nat
  label     : Nat
  capsUnwrapped : Nat := 0

/-- Equality of `MessageInfo`s, decided field by field, for proofs only: no kernel
code compares two whole, so none is compiled (the suites run generated
copies). -/
noncomputable instance instDecidableEqMessageInfo : DecidableEq MessageInfo := fun x y =>
  decidable_of_iff (x.length = y.length ∧ x.extraCaps = y.extraCaps ∧ x.label = y.label ∧
      x.capsUnwrapped = y.capsUnwrapped) (by
    cases x; cases y; simp)

/-- The empty message info, every field 0.  Only specifications and proofs
name it, so it is never compiled. -/
noncomputable instance : Inhabited MessageInfo := ⟨{ length := 0, extraCaps := 0, label := 0 }⟩

namespace MessageInfo

/-- Maximum label value — 2^52 - 1 (52 bits): seL4's 64-bit
    `seL4_MessageInfo_t` puts the label in bits 12-63, the whole word above
    `capsUnwrapped`, so every label a register can hold is a label. -/
@[inline] def maxLabel : Nat := (1 <<< 52) - 1

/-- The largest `capsUnwrapped` field: one bit for each of the `maxExtraCaps`
    extra capabilities (seL4's 3-bit field). -/
def maxCapsUnwrapped : Nat := (1 <<< 3) - 1

/-- AK7-D (F-M02 / MEDIUM): Checked constructor that validates each field
against its seL4 bound before returning a `MessageInfo`.

Enforces:
- `length ≤ maxMessageRegisters` (120 registers)
- `extraCaps ≤ maxExtraCaps` (3 extra capabilities)
- `label ≤ maxLabel` (52-bit label, 2^52 − 1)

Returns `none` on any bound violation, matching the behavior of the
validating `decode` path. Prefer this over `MessageInfo.mk` anywhere the
caller constructs a message info from unvalidated input (IPC send,
test fixtures crossing bound boundaries). -/
@[inline] def mkChecked (length : Nat) (extraCaps : Nat) (label : Nat) :
    Option MessageInfo :=
  if length ≤ maxMessageRegisters ∧ extraCaps ≤ maxExtraCaps ∧ label ≤ maxLabel then
    some { length, extraCaps, label }
  else
    none

/-- AK7-D (F-M02): `mkChecked` returns `some` iff all bounds hold. -/
theorem mkChecked_isSome_iff (length extraCaps label : Nat) :
    (mkChecked length extraCaps label).isSome = true ↔
    length ≤ maxMessageRegisters ∧ extraCaps ≤ maxExtraCaps ∧ label ≤ maxLabel := by
  unfold mkChecked
  by_cases h : length ≤ maxMessageRegisters ∧ extraCaps ≤ maxExtraCaps ∧ label ≤ maxLabel
  · simp [h]
  · simp [h]

/-- AK7-D (F-M02): `mkChecked` output satisfies the bounds predicate. -/
theorem mkChecked_bounded {length extraCaps label : Nat} {mi : MessageInfo}
    (h : mkChecked length extraCaps label = some mi) :
    mi.length ≤ maxMessageRegisters ∧ mi.extraCaps ≤ maxExtraCaps ∧
    mi.label ≤ maxLabel := by
  unfold mkChecked at h
  split at h
  · rename_i hAll
    cases h
    exact hAll
  · cases h

/-- AK7-D (F-M02 / MEDIUM): Well-formedness predicate for a `MessageInfo`
value — `length ≤ maxMessageRegisters ∧ extraCaps ≤ maxExtraCaps ∧
label ≤ maxLabel`.

Rationale: `MessageInfo.mk` (the anonymous-braces constructor
`{ length := …, extraCaps := …, label := … }`) cannot be made `private`
without breaking every production and test construction site. The
`wellFormed` predicate is the Prop-level invariant that ABI dispatch and
IPC delivery paths must establish before delivering a message. Values
produced by `MessageInfo.decode` or `MessageInfo.mkChecked` satisfy
`wellFormed` by construction; callers that accept arbitrary fields must
verify the predicate explicitly. -/
def wellFormed (mi : MessageInfo) : Prop :=
  mi.length ≤ maxMessageRegisters ∧
  mi.extraCaps ≤ maxExtraCaps ∧
  mi.label ≤ maxLabel ∧
  mi.capsUnwrapped ≤ maxCapsUnwrapped
noncomputable instance (mi : MessageInfo) : Decidable mi.wellFormed :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- AK7-D (F-M02): Output of `mkChecked` is well-formed. -/
theorem mkChecked_wellFormed {length extraCaps label : Nat} {mi : MessageInfo}
    (h : mkChecked length extraCaps label = some mi) : mi.wellFormed := by
  unfold mkChecked at h
  split at h
  · rename_i hAll
    cases h
    exact ⟨hAll.1, hAll.2.1, hAll.2.2, Nat.zero_le _⟩
  · cases h

/-- Encode a MessageInfo into a single register word.
    Bit layout (seL4's `seL4_MessageInfo_t`):
    - bits  0..6  : length (7 bits, max 120)
    - bits  7..8  : extraCaps (2 bits, max 3)
    - bits  9..11 : capsUnwrapped (3 bits)
    - bits 12..63 : label (52 bits, max 2^52 - 1) -/
@[inline] def encode (mi : MessageInfo) : Nat :=
  mi.length ||| (mi.extraCaps <<< 7) ||| (mi.capsUnwrapped <<< 9) ||| (mi.label <<< 12)

/-- Decode a raw word into MessageInfo fields by extracting bit fields, as
    seL4's `messageInfoFromWord` (`include/api/types.h`) does: **a length
    field past `seL4_MsgMaxLength` (120) is clamped to 120**, never refused
    (WS-SX SX8.1, the conformance table's `messageInfoFromWord` row).  The
    two-bit extra-capability field cannot exceed 3.  Returns `none` only when
    the label exceeds the 52-bit maximum, which only a number past 64 bits
    can; every register word decodes.  The `capsUnwrapped` field is read as
    seL4 reads it; a send ignores it, since the transfer that delivers a
    message sets it. -/
@[inline] def decode (w : Nat) : Option MessageInfo :=
  let length    := min (w &&& 0x7F) maxMessageRegisters  -- bits 0..6, clamped
  let extraCaps := (w >>> 7) &&& 0x3   -- bits 7..8
  let capsUnwrapped := (w >>> 9) &&& 0x7 -- bits 9..11
  let label     := w >>> 12            -- bits 12+
  if label ≤ maxLabel then
    some { length, extraCaps, label, capsUnwrapped }
  else
    none

/-- `decode`'s fields as arithmetic on the word. -/
theorem decode_fields (w : Nat) :
    w &&& 0x7F = w % 128 ∧ (w >>> 7) &&& 0x3 = w / 128 % 4 ∧
      (w >>> 9) &&& 0x7 = w / 512 % 8 ∧ w >>> 12 = w / 4096 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.and_two_pow_sub_one_eq_mod w 7
  · rw [Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  · rw [Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  · exact Nat.shiftRight_eq_div_pow w 12

/-- AK7-D (F-M02): `decode` produces well-formed `MessageInfo` values —
any `MessageInfo` surfaced from a raw register word satisfies all four
seL4 bounds. -/
theorem decode_wellFormed {w : Nat} {mi : MessageInfo}
    (h : MessageInfo.decode w = some mi) : mi.wellFormed := by
  unfold MessageInfo.decode at h
  simp only at h
  split at h
  · rename_i hAll
    cases h
    refine ⟨Nat.min_le_right _ _, ?_, hAll, ?_⟩
    · show (w >>> 7) &&& 0x3 ≤ Model.maxExtraCaps
      rw [(decode_fields w).2.1]; unfold Model.maxExtraCaps; omega
    show (w >>> 9) &&& 0x7 ≤ maxCapsUnwrapped
    rw [(decode_fields w).2.2.1]; unfold maxCapsUnwrapped; omega
  · cases h

/-- A field below `2^k` and a field shifted past it are added, not overlapped. -/
private theorem or_shiftLeft_eq_add (x y k : Nat) (h : x < 2 ^ k) :
    x ||| (y <<< k) = x + y * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]; omega

/-- The encoded word as arithmetic, under the field bounds. -/
theorem encode_eq_arith (mi : MessageInfo) (hLen : mi.length < 128)
    (hCaps : mi.extraCaps < 4) (hUnw : mi.capsUnwrapped < 8) :
    encode mi = mi.length + mi.extraCaps * 128 + mi.capsUnwrapped * 512 + mi.label * 4096 := by
  unfold encode
  rw [or_shiftLeft_eq_add _ _ 7 (by omega), or_shiftLeft_eq_add _ _ 9 (by omega),
    or_shiftLeft_eq_add _ _ 12 (by omega)]

/-- Round-trip: encoding then decoding a MessageInfo recovers the original,
    provided the fields satisfy the seL4 message-info bounds.
    This completes the round-trip proof surface for all three register decode
    components (CPtr, OperationId, and MessageInfo). -/
theorem encode_decode_roundtrip (mi : MessageInfo)
    (hLen : mi.length ≤ maxMessageRegisters)
    (hCaps : mi.extraCaps ≤ maxExtraCaps)
    (hLabel : mi.label ≤ maxLabel := by omega)
    (hUnw : mi.capsUnwrapped ≤ maxCapsUnwrapped := by omega) :
    MessageInfo.decode (MessageInfo.encode mi) = some mi := by
  have hLen128 : mi.length < 128 := by unfold maxMessageRegisters at hLen; omega
  have hCaps4 : mi.extraCaps < 4 := by unfold maxExtraCaps at hCaps; omega
  have hUnw8 : mi.capsUnwrapped < 8 := by unfold maxCapsUnwrapped at hUnw; omega
  unfold decode
  rw [encode_eq_arith mi hLen128 hCaps4 hUnw8]
  obtain ⟨h1, h2, h3, h4⟩ :=
    decode_fields (mi.length + mi.extraCaps * 128 + mi.capsUnwrapped * 512 + mi.label * 4096)
  simp only [h1, h2, h3, h4]
  have e1 : (mi.length + mi.extraCaps * 128 + mi.capsUnwrapped * 512 + mi.label * 4096) % 128
      = mi.length := by omega
  have e2 : (mi.length + mi.extraCaps * 128 + mi.capsUnwrapped * 512 + mi.label * 4096) / 128 % 4
      = mi.extraCaps := by omega
  have e3 : (mi.length + mi.extraCaps * 128 + mi.capsUnwrapped * 512 + mi.label * 4096) / 512 % 8
      = mi.capsUnwrapped := by omega
  have e4 : (mi.length + mi.extraCaps * 128 + mi.capsUnwrapped * 512 + mi.label * 4096) / 4096
      = mi.label := by omega
  rw [e1, e2, e3, e4, Nat.min_eq_left hLen, ite_eq_left hLabel]

end MessageInfo

/-- Result of decoding raw register values into typed syscall arguments.
    Produced by the register decode layer; consumed by syscall dispatch.
    The `msgRegs` field carries raw values from the layout's message registers
    (x2–x5 on ARM64). Default `#[]` ensures backward compatibility with
    existing construction sites. Per-syscall argument decode (WS-K-B) extracts
    typed arguments from this array. -/
structure SyscallDecodeResult where
  capAddr      : SeLe4n.CPtr
  msgInfo      : MessageInfo
  operation    : OperationId
  msgRegs      : Array SeLe4n.RegValue := #[]
  /-- AK4-A.2 (R-ABI-C01): Number of message registers populated from inline
      GPRs (x2..x5 on ARM64 → 4). Both decoders
      (`decodeSyscallArgs`, `decodeSyscallArgsFromState`) set this to
      `layout.msgRegs.size` — the platform's inline register count (4 for
      `arm64DefaultLayout`) — on every successful decode. Combined
      invariant: `msgRegs.size = inlineCount + overflowCount`. -/
  inlineCount  : Nat := 0
  /-- AK4-A.2 (R-ABI-C01): Number of message registers read from the caller's
      IPC-buffer overflow area. Zero for all syscalls whose
      `msgInfo.length ≤ layout.msgRegs.size` and for the legacy
      `decodeSyscallArgs` path; equal to `msgInfo.length - layout.msgRegs.size`
      on the `decodeSyscallArgsFromState` overflow branch (e.g., 1 for the
      5-arg syscall `schedContextConfigure`). -/
  overflowCount : Nat := 0
  /-- WS-SX SX7.3: **`handleRecv`'s `canReply`**, `Syscall.wordCanReply` of
      the trapped syscall word: a receive on an endpoint looks its reply
      capability up at `replyCPtr` (seL4-MCS `lookupReply`) exactly when it is
      set (`Recv`, `NBRecv`, `ReplyRecv`, `NBSendRecv`), and passes none for
      `Wait`, `NBWait` and `NBSendWait`.  No message length decides it. -/
  canReply     : Bool := false
  /-- WS-SX SX7.3: **the reply capability's address**, the trapped
      `replyRegister` (x6 on ARM64, `SyscallRegisterLayout.replyReg`): the
      reply capability a receive passes and a reply-receive replies through. -/
  replyCPtr    : SeLe4n.CPtr := SeLe4n.CPtr.sentinel

/-! ### The interrupt nodes' reserved ids

WS-ZA ZA6.32: seL4's `interrupt_irq_node line`, a CNode of one slot per
interrupt line that the kernel owns; no user capability names one
(`SeLe4n.Kernel.capTargetsReservedKernelObject`). -/

/-- The first interrupt node's object id: just above the idle threads' reserved
range (`idleThreadIdBase`) and below the upper label's id range, so the
interrupt nodes are dense ids below `maxObjects` (WS-SX SX53.3 part 3.7.4.12). -/
def irqNodeIdBase : Nat := 0x7006

/-- **Line `line`'s interrupt node**, seL4's `interrupt_irq_node line`.  A line
whose node would lie past the 32-bit id space names the reserved id `0`, which
no object is: refused, never reduced into the id space, so no line aliases
another's node. -/
@[inline] def irqNodeId (line : Nat) : SeLe4n.ObjId :=
  if irqNodeIdBase + line < 2 ^ 32 then SeLe4n.ObjId.ofNat (irqNodeIdBase + line) else ⟨0⟩

/-- **Line word `line`'s interrupt node**, by word arithmetic, so a handler
capability's line names its node without a `Nat`.  A line whose node would lie
past the 32-bit id space names the reserved id, which no object is: it is
refused, never truncated, so no line word aliases another line's node (the
test is on the line word itself, so no addition wraps). -/
@[inline] def irqNodeIdW (line : UInt64) : SeLe4n.ObjId :=
  if line < 4294938618 then ⟨(0x7006 + line).toUInt32⟩ else ⟨0⟩

/-- **Whether `oid` is an interrupt node's id**, on a board of `count` lines:
the reserved range `[irqNodeIdBase, irqNodeIdBase + count)`. -/
@[inline] def isIrqNodeObjId (count : Nat) (oid : SeLe4n.ObjId) : Bool :=
  decide (irqNodeIdBase ≤ oid.toNat) && decide (oid.toNat < irqNodeIdBase + count)

/-- `irqNodeId` as it runs: the line's word added to the base word, with no
`Nat` addition. -/
@[inline] def irqNodeIdImpl (line : Nat) : SeLe4n.ObjId :=
  if line < 4294938618 then ⟨0x7006 + UInt32.ofNat line⟩ else ⟨0⟩

@[csimp] theorem irqNodeId_eq_impl : @irqNodeId = @irqNodeIdImpl := by
  funext line
  unfold irqNodeId irqNodeIdImpl SeLe4n.ObjId.ofNat irqNodeIdBase
  by_cases hl : line < 4294938618
  · rw [ite_eq_left (by omega), ite_eq_left hl]
    congr 1
    apply UInt32.toNat_inj.mp
    have h0 : (0x7006 : UInt32).toNat = 0x7006 := rfl
    simp only [UInt32.toNat_ofNat', UInt32.toNat_add, h0]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right hl]

/-- A line word's node is the node of the line's number: both refuse a line
whose node would lie past the 32-bit id space. -/
theorem irqNodeIdW_eq (line : UInt64) : irqNodeIdW line = irqNodeId line.toNat := by
  have h1 : (0x7006 : UInt64).toNat = 0x7006 := rfl
  rw [irqNodeId_eq_impl]; unfold irqNodeIdW irqNodeIdImpl
  by_cases hl : line < 4294938618
  · have hn : line.toNat < 4294938618 := by
      rw [UInt64.lt_iff_toNat_lt] at hl; simpa using hl
    have hs : (0x7006 + line).toNat = 0x7006 + line.toNat := by
      rw [UInt64.toNat_add, h1]; omega
    rw [ite_eq_left hl, ite_eq_left hn]
    congr 1
    apply UInt32.toNat_inj.mp
    have h0 : (0x7006 : UInt32).toNat = 0x7006 := rfl
    rw [UInt64.toNat_toUInt32, hs, UInt32.toNat_add, UInt32.toNat_ofNat', h0]
    omega
  · have hn : ¬ line.toNat < 4294938618 := by
      rw [UInt64.lt_iff_toNat_lt] at hl; simpa using hl
    rw [ite_eq_right hl, ite_eq_right hn]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `isIrqNodeObjId` as it runs: the id's word against the base, then its
offset from the base against the count, with no `Nat` made of the id. -/
@[inline] def isIrqNodeObjIdImpl (count : Nat) (oid : SeLe4n.ObjId) : Bool :=
  decide ((0x7006 : UInt64) ≤ oid.word64) && wordLtNat (oid.word64 - 0x7006) count

@[csimp] theorem isIrqNodeObjId_eq_impl : @isIrqNodeObjId = @isIrqNodeObjIdImpl := by
  funext count oid
  have hv : oid.toNat = oid.word64.toNat := by simp [SeLe4n.ObjId.toNat, SeLe4n.ObjId.val]
  unfold isIrqNodeObjId isIrqNodeObjIdImpl irqNodeIdBase
  by_cases h : (0x7006 : UInt64) ≤ oid.word64
  · have hn : 0x7006 ≤ oid.toNat := by
      rw [hv]; rw [UInt64.le_iff_toNat_le] at h; simpa using h
    have hs : (oid.word64 - 0x7006).toNat = oid.toNat - 0x7006 := by
      rw [hv]; exact UInt64.toNat_sub_of_le _ _ h
    have hw := wordLtNat_iff (oid.word64 - 0x7006) count
    rw [hs] at hw
    simp only [decide_eq_true hn, decide_eq_true h, Bool.true_and]
    cases hc : wordLtNat (oid.word64 - 0x7006) count
    · simp only [hc, Bool.false_eq_true, false_iff] at hw
      simp only [decide_eq_false_iff_not]; omega
    · simp only [hc, true_iff] at hw
      simp only [decide_eq_true_eq]; omega
  · have hn : ¬ 0x7006 ≤ oid.toNat := by
      rw [hv]; rw [UInt64.le_iff_toNat_le] at h; simpa using h
    simp only [decide_eq_false hn, decide_eq_false h, Bool.false_and]

/-- Distinct lines have distinct nodes (lines below `2^31`, as every board's
are: `InterruptLineSet.capacity`, so each node is inside the 32-bit id space). -/
theorem irqNodeId_injective {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : irqNodeId a = irqNodeId b) : a = b := by
  have := congrArg SeLe4n.ObjId.toNat h
  simp only [irqNodeId, irqNodeIdBase, show 0x7006 + a < 2 ^ 32 by omega,
    show 0x7006 + b < 2 ^ 32 by omega, ↓reduceIte, SeLe4n.ObjId.toNat] at this
  rw [SeLe4n.ObjId.val_ofNat (by omega), SeLe4n.ObjId.val_ofNat (by omega)] at this
  omega

/-- A line's node is in the reserved range of every board that has the line. -/
theorem isIrqNodeObjId_irqNodeId {count line : Nat} (h : line < count) (hc : count ≤ 2 ^ 31) :
    isIrqNodeObjId count (irqNodeId line) = true := by
  unfold isIrqNodeObjId irqNodeId
  rw [ite_eq_left (by unfold irqNodeIdBase; omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [SeLe4n.ObjId.toNat, SeLe4n.ObjId.val_ofNat (by unfold irqNodeIdBase; omega)]
  omega
