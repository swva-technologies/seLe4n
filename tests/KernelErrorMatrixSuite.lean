-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Machine
import SeLe4n.Model.Object
import SeLe4n.Model.State
import SeLe4n.Kernel.API
import SeLe4n.Kernel.RefusalCarryingDeclassification
import SeLe4n.Kernel.Architecture.RegisterDecode
import SeLe4n.Kernel.Architecture.SyscallArgDecode
import SeLe4n.Kernel.Architecture.IpcBufferValidation
import SeLe4n.Kernel.Architecture.ExceptionModel
import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.IPC.DualQueue.Transport
import SeLe4n.Kernel.IPC.DualQueue.WithCaps
import SeLe4n.Kernel.SchedContext.Operations
import SeLe4n.Kernel.SchedContext.PriorityManagement
import SeLe4n.Kernel.Service.Operations
import SeLe4n.Kernel.Lifecycle.Suspend
import SeLe4n.Kernel.Lifecycle.Operations
import SeLe4n.Kernel.InformationFlow.Policy
import SeLe4n.Platform.Boot
import SeLe4n.Testing.Helpers
import SeLe4n.Testing.BootCoreOps
import SeLe4n.Testing.StateBuilder

/-!
# AN11-A — KernelError variant cross-syscall coverage matrix (H-20)

WS-AN Phase AN11 closes audit finding H-20 (HIGH): the prior test surface
exercised many `KernelError` variants only inside large mixed-purpose
suites, leaving no canonical, machine-decidable index of which variant a
syscall path can produce.  This suite is that canonical index.

Each row of `errorMatrix` is a `KernelErrorRejection` record naming:

* the **operation / syscall path** that produces the error,
* the **expected `KernelError` variant** the path returns,
* a **scenarioTag** (short identifier) and **scenarioDesc** (one-sentence
  rationale) that document why the row exists,
* a **runScenario** thunk that constructs a deliberately-failing input
  state and invokes the operation.

The suite's `main` walks the matrix at runtime, asserting that each
`runScenario` returns the expected variant.  A regression — e.g. a
handler silently dropping an error or remapping it to a different
variant — fails the suite immediately and identifies the responsible
row by `scenarioTag`.

`errorMatrix_covers_at_least_35` is a `decide`-witness theorem that
locks the row count at the audit's recommended minimum.  The CI
`KERRORMATRIX_ROWS` monotonicity metric (in
`scripts/store_reader_hygiene_baseline.sh`) ensures the count cannot regress.

The matrix is partitioned into four logical bands matching the audit's
sub-task breakdown:

* **AN11-A.2 baseline** — variants already exercised elsewhere; rows
  here serve as the canonical index entry.
* **AN11-A.3 security-priority** — the variants the audit flags as
  security-critical (revocation, ASID, scheduler invariant, alignment,
  VM fault, slot occupancy, dependency violation, reply cap).
* **AN11-A.4 IPC / SchedContext / Lifecycle** — error paths in IPC
  bounds, SchedContext budget/period validation, Lifecycle retype.
* **AN11-A.5 Architecture / Capability / Service residual** — register
  decode, capability authority, service registration validation.
-/

set_option maxRecDepth 1024

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Testing

namespace SeLe4n.Testing.KernelErrorMatrix

/-- AN11-A.1 — schema for one matrix row.

* `syscall` is a free-form short string naming the operation under test
  (`"cspaceMint"`, `"validateSchedContextParams"`, ...).  It is *not*
  bound to `SyscallId.toString` because some rows exercise sub-helpers
  like `setIPCBufferFrom` that are not themselves syscalls.
* `expectedError` is the variant the path must return.
* `scenarioTag` is a stable identifier for the row (used in PASS/FAIL
  output and in any future cross-references).
* `scenarioDesc` is a one-sentence human-readable rationale.
* `runScenario` is a thunk because every body needs to construct fresh
  state; defining the matrix as `List KernelErrorRejection` keeps
  `errorMatrix.length` decidable for the witness theorem. -/
structure KernelErrorRejection where
  syscall       : String
  expectedError : KernelError
  scenarioTag   : String
  scenarioDesc  : String
  runScenario   : Unit → Except KernelError Unit
  /-- **The near miss**: the scenario with only the guarded condition made to
  hold, which must succeed.  A row that carries one is refused by the guard it
  names and not by an earlier one its fixture happens to trip. -/
  control       : Option (Unit → Except KernelError Unit) := none

-- ============================================================================
-- Helpers — minimal state constructors used across rows
-- ============================================================================

/-- Convert a `Kernel`/`Except KernelError α` result returning state pairs to
the unit-valued matrix shape.  Discards the success value and the post-state
(rows only assert the *error* variant; no row depends on the post-state). -/
@[inline] private def runUnit (e : Except KernelError α) : Except KernelError Unit :=
  match e with
  | .ok _ => .ok ()
  | .error err => .error err

/-- A bare TCB with the given thread id, default scheduling parameters, and
sentinel CSpace/VSpace roots.  Used as a building block for fixtures whose
test-failure path does not depend on TCB internals. -/
private def mkTcb (tid : Nat) : TCB :=
  { tid := ThreadId.ofNat tid
    priority := ⟨10⟩
    domain := ⟨0⟩
    spaceCells := SeLe4n.Model.TCB.spaceCellsOf (ObjId.ofNat 0) (ObjId.ofNat 0)
    ipcBuffer := SeLe4n.VAddr.ofNat 0 }

/-- A send or call from thread 1 to endpoint `ep` (absent when `present` is
false; a notification when `notification`), under a context that labels thread 1
`senderLabel` and everything else low. -/
private def ipcFixtureRun (sid : SyscallId) (ep : ObjId) (present notification : Bool)
    (senderLabel : SeLe4n.Kernel.SecurityLabel) : Except KernelError Unit :=
  let senderId : ThreadId := ThreadId.ofNat 1
  let low : SeLe4n.Kernel.SecurityLabel := { confidentiality := .low, integrity := .untrusted }
  let ctx : SeLe4n.Kernel.LabelingContext :=
    { objectLabels := SeLe4n.Kernel.LabelMap.const low
      threadLabels := SeLe4n.Kernel.LabelMap.ofFn SeLe4n.Testing.harnessLabelTableSize
        fun n => if n = senderId.toNat then senderLabel else low
      endpointLabels := SeLe4n.Kernel.LabelMap.const low }
  let obj : KernelObject :=
    if notification then .notification { state := .idle } else .endpoint {}
  let objs := (default : SystemState).objects.insert senderId.toObjId (.tcb (mkTcb 1))
  let st : SystemState := { (default : SystemState) with
    objects := if present then objs.insert ep obj else objs }
  match SeLe4n.Testing.ipcSendKernelUnder ctx sid ep senderId (.frame none false true) st with
  | .ok _ => .ok ()
  | .error e => .error e

/-- The low, untrusted label every other entity carries in `ipcFixtureRun`. -/
private def lowLabel : SeLe4n.Kernel.SecurityLabel := { confidentiality := .low, integrity := .untrusted }

/-- A reply from thread 60 through a capability to reply object 900, which links
target 61 (`linked`) or no caller; the target's state is `targetState`. -/
private def replyFixtureRun (linked : Bool) (targetState : ThreadIpcState) :
    Except KernelError Unit :=
  let replierId : ThreadId := ThreadId.ofNat 60
  let targetId  : ThreadId := ThreadId.ofNat 61
  let rid : SeLe4n.ReplyId := ⟨900⟩
  let targetTcb : TCB := { ((mkTcb 61).setIpcState targetState) with
    replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }
  let reply : Reply :=
    { replyId := rid, callerCode := SeLe4n.ThreadId.linkCode (if linked then some targetId else none) }
  let st : SystemState := { (default : SystemState) with
    objects := (((default : SystemState).objects.insert targetId.toObjId (.tcb targetTcb)).insert
      replierId.toObjId (.tcb (mkTcb 60))).insert rid.toObjId (.reply reply) }
  match SeLe4n.Testing.replyStateAsCurrent replierId rid IpcMessage.empty false
      SeLe4n.Kernel.Concurrency.bootCoreId st with
  | (_, .ok ()) => .ok ()
  | (_, .error e) => .error e

/-- A thread (90) and a CNode (91) whose slot 0 holds a capability to frame 92
(a device frame when `device`) and slot 1 one to endpoint 93: the sources
`setIPCBufferFrom` checks a buffer's capability against. -/
private def ipcBufferFrameState (device : Bool := false) : SystemState :=
  let st0 : SystemState := default
  let cn : CNode := CNode.ofList 3
    [(SeLe4n.Slot.ofNat 0, { target := .object (ObjId.ofNat 92),
                             rights := AccessRightSet.ofList [.read, .write] }),
     (SeLe4n.Slot.ofNat 1, { target := .object (ObjId.ofNat 93),
                             rights := AccessRightSet.ofList [.read] })]
  let frame : KernelObject := .frame { base := SeLe4n.PAddr.ofNat 0x10000, isDevice := device }
  let objs := (((st0.objects.insert (ObjId.ofNat 90) (.tcb (mkTcb 90))).insert
      (ObjId.ofNat 91) (.cnode cn)).insert (ObjId.ofNat 92) frame).insert
      (ObjId.ofNat 93) (.endpoint {})
  { st0 with objects := objs }

/-- `setIPCBufferFrom` on thread 90 from CNode 91's slot `slot`. -/
private def setIpcBufferFromSlot (st : SystemState) (slot addr : Nat) :
    Except KernelError Unit :=
  runUnit (SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferFrom
    SeLe4n.Kernel.Concurrency.bootCoreId st ⟨ThreadId.ofNat 90, by decide⟩ (ObjId.ofNat 91)
    (SeLe4n.Slot.ofNat slot) (SeLe4n.VAddr.ofNat addr))

/-- An empty CNode with radix sized for ABI-decoded slot indices: a
`radixWidth = 16` is large enough for every test's chosen slots. -/
private def mkEmptyCNode : CNode :=
  (SeLe4n.Model.CNode.ofSlots 16 [])

/-- Build a `SyscallDecodeResult` directly so decode-helper rows (rights >
0x1F, etc.) do not need a register file.  `inlineCount = msgRegs.size` keeps
the AK4-A invariant happy. -/
private def mkDecoded (msgRegs : Array RegValue) (label : Nat := 0)
    (capAddr : Nat := 0) (syscallId : SyscallId := SyscallId.cspaceMint)
    : SyscallDecodeResult :=
  { capAddr := CPtr.ofNat capAddr
    msgInfo := { length := msgRegs.size, extraCaps := 0, label := label }
    syscallId := syscallId
    msgRegs := msgRegs
    inlineCount := msgRegs.size
    overflowCount := 0 }

/-- A `RegValue` with the supplied raw value.  Wrapper to keep matrix rows
short. -/
@[inline] private def rv (n : Nat) : RegValue := SeLe4n.RegValue.ofNat n

-- ============================================================================
-- AN11-A.2 — Baseline coverage layer (already-tested variants)
--
-- The following variants are exercised elsewhere in the suite portfolio.
-- These rows are the canonical matrix entries: a regression that drops an
-- existing failure path will surface here even if the original suite is
-- silently mutated.
-- ============================================================================

/-- Row: `validateSchedContextParams` rejects period == 0 with seL4-MCS's
`seL4_RangeError` and the configure's bounds (`configureMinBudget`,
`configureMaxPeriod`). -/
private def row_rangeError_period_zero : KernelErrorRejection :=
  { syscall       := "validateSchedContextParams"
    expectedError := (.rangeError SeLe4n.Kernel.configureMinBudget
      SeLe4n.Kernel.configureMaxPeriod)
    scenarioTag   := "AN11A.2.rangeError.period_zero"
    scenarioDesc  := "SchedContext configure with period=0 must reject" ++
                     " (zero-period SC cannot make progress; would violate" ++
                     " replenishmentListWellFormed downstream)"
    runScenario   := fun _ =>
      SeLe4n.Kernel.SchedContextOps.validateSchedContextParams
        (budget := 100) (period := 0) }

/-- Row: `setIPCBufferFrom` rejects an unaligned address with
`.alignmentError`, seL4's `checkValidIPCBuffer`. -/
private def row_alignmentError_ipcBuffer : KernelErrorRejection :=
  { syscall       := "setIPCBufferFrom"
    expectedError := .alignmentError
    scenarioTag   := "AN11A.2.alignmentError.ipcBuffer"
    scenarioDesc  := "IPC buffer address must be 1024-byte aligned" ++
                     " (ipcBufferAlignment); a one-byte-offset address" ++
                     " with a frame capability is rejected before any state mutation"
    runScenario   := fun _ => setIpcBufferFromSlot (ipcBufferFrameState) 0 1 }

/-- Row: `setIPCBufferFrom` rejects missing TCB with
`.objectNotFound`. -/
private def row_objectNotFound_ipcBuffer_missing_tcb : KernelErrorRejection :=
  { syscall       := "setIPCBufferFrom"
    expectedError := .objectNotFound
    scenarioTag   := "AN11A.2.objectNotFound.ipcBuffer_missing_tcb"
    scenarioDesc  := "Validating IPC buffer for an absent TCB returns" ++
                     " .objectNotFound (the AL2-A typed-helper migration" ++
                     " collapses absent and wrong-variant into the same" ++
                     " variant)"
    runScenario   := fun _ =>
      -- 0x400 is aligned (multiple of 1024); no TCB exists at id 90 in the
      -- default state.
      setIpcBufferFromSlot (default : SystemState) 0 0x400 }

/-- Row: `decodeCSpaceMintArgs` refuses a five-word mint with
`.truncatedMessage`: seL4's `seL4_CNode_Mint` takes six words (the four slot
words, the rights and the badge), and its rights word is never refused. -/
private def row_truncatedMessage_mint_five_words : KernelErrorRejection :=
  { syscall       := "decodeCSpaceMintArgs"
    expectedError := .truncatedMessage
    scenarioTag   := "SX6.2.truncatedMessage.mint_five_words"
    scenarioDesc  := "WS-SX SX6.2: a cspaceMint message of five words, short" ++
                     " of seL4's six, is refused as truncated"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMintArgs (mkDecoded
        #[rv 0, rv 64, rv 0, rv 64, rv 31])) }

/-- Row: `decodeSyscallCode` rejects a code naming no operation with
`.invalidSyscallNumber`. -/
private def row_invalidSyscallNumber : KernelErrorRejection :=
  { syscall       := "decodeSyscallCode"
    expectedError := .invalidSyscallNumber
    scenarioTag   := "AN11A.2.invalidSyscallNumber.unknown"
    scenarioDesc  := "Decoding a selected code that is not a modeled" ++
                     " operation code (255) returns .invalidSyscallNumber"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallCode 255) }

/-- Row: a decode that reads a message word past the message is refused
`.invalidMessageInfo` (`requireMsgReg`).  A message-info word itself is never
refused: seL4's `messageInfoFromWord` clamps a length past 120 to 120 (WS-SX
SX8.1), so the length-overflow trigger this row once used is gone. -/
private def row_invalidMessageInfo : KernelErrorRejection :=
  { syscall       := "requireMsgReg"
    expectedError := .invalidMessageInfo
    scenarioTag   := "AN11A.2.invalidMessageInfo.word_past_message"
    scenarioDesc  := "Reading message word 0 of an empty message" ++
                     " returns .invalidMessageInfo"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.SyscallArgDecode.requireMsgReg #[] 0) }

/-- Row: a configure whose period exceeds seL4-MCS's `MAX_PERIOD`
(`UINT64_MAX / 8` ticks) is refused `rangeError MIN_BUDGET MAX_PERIOD`, so no
stored period reaches `2^63` (WS-SX SX1.3). -/
private def row_rangeError_period_over_max : KernelErrorRejection :=
  { syscall       := "validateSchedContextParams"
    expectedError := (.rangeError SeLe4n.Kernel.configureMinBudget
      SeLe4n.Kernel.configureMaxPeriod)
    scenarioTag   := "AN11A.2.rangeError.period_over_max"
    scenarioDesc  := "SchedContext configure with a period above MAX_PERIOD" ++
                     " must reject, as seL4-MCS's decode does"
    runScenario   := fun _ =>
      SeLe4n.Kernel.SchedContextOps.validateSchedContextParams
        (budget := 100) (period := SeLe4n.Kernel.configureMaxPeriod.toNat + 1) }

/-- Row: `validateRegBound` rejects out-of-range register name with
`.invalidRegister`. -/
private def row_invalidRegister : KernelErrorRejection :=
  { syscall       := "validateRegBound"
    expectedError := .invalidRegister
    scenarioTag   := "AN11A.2.invalidRegister.over_count"
    scenarioDesc  := "Register name with index ≥ regCount is rejected" ++
                     " before any read"
    runScenario   := fun _ =>
      SeLe4n.Kernel.Architecture.RegisterDecode.validateRegBound ⟨32⟩ 32 }

/-- Row: the kernel's send arm refuses a send whose flow the labelling context
denies with `.flowDenied`, before it reads the queue.  (It replaced the
`.ipcMessageTooLarge` row: no kernel entry can answer that error, since a
message-info word's length is clamped to 120 when it is decoded, so the
specification's guard against a longer message is proof-only.) -/
private def row_flowDenied_send_secret_to_public : KernelErrorRejection :=
  { syscall       := "sendOperandArmThenTaintR"
    expectedError := .flowDenied
    scenarioTag   := "AN11A.2.flowDenied.send_secret_to_public"
    scenarioDesc  := "SeLe4n.Testing.ipcSendKernelUnder refuses a send from a" ++
                     " high-confidentiality thread to a low endpoint"
    runScenario   := fun _ => ipcFixtureRun .send (ObjId.ofNat 140) true false { confidentiality := .high, integrity := .trusted }
    control       := some fun _ => ipcFixtureRun .send (ObjId.ofNat 140) true false lowLabel }

/-- Row: the kernel's call arm refuses a call from a high-confidentiality
thread to a low endpoint with `.flowDenied`: a call carries the caller's
message to the receiver as a send does, so the same flow gate stands first. -/
private def row_flowDenied_call_secret_to_public : KernelErrorRejection :=
  { syscall       := "callOperandArmThenTaintR"
    expectedError := .flowDenied
    scenarioTag   := "AN11A.2.flowDenied.call_secret_to_public"
    scenarioDesc  := "SeLe4n.Testing.ipcSendKernelUnder refuses a call from a" ++
                     " high-confidentiality thread to a low endpoint"
    runScenario   := fun _ => ipcFixtureRun .call (ObjId.ofNat 141) true false { confidentiality := .high, integrity := .trusted }
    control       := some fun _ => ipcFixtureRun .call (ObjId.ofNat 141) true false lowLabel }

/-- Row: `syscallEntryChecked`, under the harness deployment labeling the
guard admits, rejects an empty current-thread slot on the executing core with
`.illegalState`.  The default state has no current thread on any core. -/
private def row_illegalState_no_current : KernelErrorRejection :=
  { syscall       := "syscallEntryChecked"
    expectedError := .illegalState
    scenarioTag   := "AN11A.2.illegalState.no_current_thread"
    scenarioDesc  := "syscallEntryChecked on a state with no thread current" ++
                     " on the executing core cannot identify the caller and" ++
                     " rejects with .illegalState"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Testing.syscallEntryCompiled harnessLabelingContext
        Concurrency.bootCoreId (default : SystemState)) }

/-- Row: `syscallEntryChecked` with the insecure default labeling context
rejects with `.policyDenied` (AI5-C / M-19). -/
private def row_policyDenied_insecure_default : KernelErrorRejection :=
  { syscall       := "syscallEntryChecked"
    expectedError := .policyDenied
    scenarioTag   := "AN11A.2.policyDenied.insecure_default"
    scenarioDesc  := "Checked syscall entry with the default labeling" ++
                     " context (publicLabel everywhere) is rejected by" ++
                     " isInsecureDefaultContext as .policyDenied"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Testing.syscallEntryCompiled
        SeLe4n.Kernel.defaultLabelingContext SeLe4n.Kernel.Concurrency.bootCoreId
        (default : SystemState)) }

/-- Row: `cspaceMint` rejects null cap with `.nullCapability`.  Builds a
state with a CNode whose source slot holds `Capability.null`. -/
private def row_nullCapability_mint : KernelErrorRejection :=
  { syscall       := "cspaceMint"
    expectedError := .nullCapability
    scenarioTag   := "AN11A.2.nullCapability.mint_from_null"
    scenarioDesc  := "AL1b: cspaceMint rejects a source slot holding" ++
                     " Capability.null (target = ObjId.sentinel, empty" ++
                     " rights) — distinct from .invalidCapability"
    runScenario   := fun _ =>
      let cnodeId : ObjId := ObjId.ofNat 100
      let srcSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 0
      let dstSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 1
      let cn : CNode := mkEmptyCNode.insert srcSlot Capability.null
      let st : SystemState := { (default : SystemState) with
        objects := (default : SystemState).objects.insert cnodeId
          (.cnode cn) }
      runUnit (cspaceMint
        ⟨cnodeId, srcSlot⟩ ⟨cnodeId, dstSlot⟩
        AccessRightSet.empty none st) }

-- ============================================================================
-- AN11-A.3 — Security-priority variants (audit-named)
--
-- The variants the audit explicitly flags as security-critical coverage
-- gaps: revocationRequired, asidNotBound, schedulerInvariantViolation,
-- alignmentError, vmFault, targetSlotOccupied, dependencyViolation,
-- replyCapInvalid.  The audit also named cyclicDependency, which only the
-- kernel service dependency graph returned; WS-ZA ZA5.4 part 32 removed the
-- graph, so no kernel path returns it and its two rows went with it (the
-- variant keeps its ABI code).
-- ============================================================================

/-- Row: retyping a Reply a caller is still blocked on is refused with
`.revocationRequired` (the caller would be stranded). -/
private def row_revocationRequired_retype_inUse_reply : KernelErrorRejection :=
  { syscall       := "lifecyclePreRetypeCleanup"
    expectedError := .revocationRequired
    scenarioTag   := "AN11A.3.revocationRequired.retype_inUse_reply"
    scenarioDesc  := "SM6.D: retyping a Reply whose caller still waits on it" ++
                     " is refused — the call must unwind or be cancelled first"
    runScenario   := fun _ =>
      let target : ObjId := ObjId.ofNat 505
      let inUse : KernelObject :=
        .reply { replyId := ⟨505⟩, callerCode := SeLe4n.ThreadId.linkCode (some ⟨2⟩) }
      runUnit (SeLe4n.Kernel.lifecyclePreRetypeCleanup (default : SystemState) target inUse
        (.reply { replyId := ⟨999⟩ })) }

/-- Row: `decodeVSpaceUnifyInstructionArgs` rejects ASID at or above maxASID with
`.asidNotBound`.  (WS-SX SX6.3, D6: a map names its address space as extra
capability 0 and takes that root's own ASID, so the unmap is the decode that
still reads an ASID word.) -/
private def row_asidNotBound_vspaceUnmap : KernelErrorRejection :=
  { syscall       := "decodeVSpaceUnifyInstructionArgs"
    expectedError := .asidNotBound
    scenarioTag   := "AN11A.3.asidNotBound.over_maxASID"
    scenarioDesc  := "U2-G/U-H08: decode of vspaceUnmap rejects ASID ≥" ++
                     " platform-configured maxASID with .asidNotBound"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeVSpaceUnifyInstructionArgs
        (mkDecoded #[rv 65536, rv 0]) 65536) }

/-- Row: `bootScheduleChecked` rejects when the current TCB is missing with
`.schedulerInvariantViolation`. -/
private def row_schedulerInvariantViolation : KernelErrorRejection :=
  { syscall       := "bootScheduleChecked"
    expectedError := .schedulerInvariantViolation
    scenarioTag   := "AN11A.3.schedulerInvariantViolation.current_tcb_missing"
    scenarioDesc  := "X2-I: bootScheduleChecked surfaces invariant violation" ++
                     " when scheduler.current points to a missing TCB" ++
                     " (currentThreadValid contradiction is normally" ++
                     " unreachable; the wrapper provides defense-in-depth)"
    runScenario   := fun _ =>
      let st : SystemState := { (default : SystemState) with
        scheduler := (default : SystemState).scheduler.setCurrentOnCore
          SeLe4n.Kernel.Concurrency.bootCoreId (some (ThreadId.ofNat 999)) }
      runUnit (bootScheduleChecked st) }

/-- Row: `setIPCBufferFrom` rejects unaligned address with
`.alignmentError`.  Same as the AN11-A.2 baseline row but tagged as
security-priority per audit; uses a different non-zero misalignment to
avoid duplicate scenario tags. -/
private def row_alignmentError_security : KernelErrorRejection :=
  { syscall       := "setIPCBufferFrom"
    expectedError := .alignmentError
    scenarioTag   := "AN11A.3.alignmentError.security_critical"
    scenarioDesc  := "Security-critical: misaligned IPC buffer (address" ++
                     " 512, half the 1024-byte alignment) rejected before" ++
                     " any state mutation"
    runScenario   := fun _ => setIpcBufferFromSlot (ipcBufferFrameState) 0 512 }

/-- Row: `cspaceInsertSlot` rejects writing to an already-occupied slot
with `.targetSlotOccupied`. -/
private def row_targetSlotOccupied : KernelErrorRejection :=
  { syscall       := "cspaceInsertSlot"
    expectedError := .targetSlotOccupied
    scenarioTag   := "AN11A.3.targetSlotOccupied.insert_into_used"
    scenarioDesc  := "H-02: cspaceInsertSlot refuses to overwrite an" ++
                     " existing capability — caller must explicitly" ++
                     " delete or revoke first"
    runScenario   := fun _ =>
      let cnodeId : ObjId := ObjId.ofNat 120
      let slot : SeLe4n.Slot := SeLe4n.Slot.ofNat 0
      let occupant : Capability :=
        { target := .object (ObjId.ofNat 200), rights := AccessRightSet.empty, }
      let cn : CNode := mkEmptyCNode.insert slot occupant
      let st : SystemState := { (default : SystemState) with
        objects := (default : SystemState).objects.insert cnodeId
          (.cnode cn) }
      runUnit (cspaceInsertSlot ⟨cnodeId, slot⟩ occupant st) }

/-- Row: the kernel's reply arm refuses a reply through a capability to a reply
object that links no caller, with `.replyCapInvalid`.  The reply capability is
the authority, as in seL4-MCS (`doReplyTransfer` reads the reply's `replyTCB`):
the replier-equals-recorded-server gate this row once checked was removed from
the specification (`endpointReplyOnCore`), so the refusal it tests is an
authority that names no caller. -/
private def row_replyCapInvalid_unlinked_reply : KernelErrorRejection :=
  { syscall       := "endpointReply"
    expectedError := .replyCapInvalid
    scenarioTag   := "AN11A.3.replyCapInvalid.unlinked_reply"
    scenarioDesc  := "SeLe4n.Testing.replyStateAsCurrent refuses a reply through a" ++
                     " capability to a reply object that links no caller"
    runScenario   := fun _ => replyFixtureRun false (.blockedOnReply (ObjId.ofNat 130) none)
    control       := some fun _ => replyFixtureRun true (.blockedOnReply (ObjId.ofNat 130) none) }

/-- Row: `endpointReply` on a `.ready` target rejects with
`.replyCapInvalid` (target is not in any blocking state). -/
private def row_replyCapInvalid_not_blocked : KernelErrorRejection :=
  { syscall       := "endpointReply"
    expectedError := .replyCapInvalid
    scenarioTag   := "AN11A.3.replyCapInvalid.target_not_blocked"
    scenarioDesc  := "SeLe4n.Testing.replyStateAsCurrent rejects when the linked target is not in" ++
                     " .blockedOnReply (e.g., `.ready`); guards against" ++
                     " confused-deputy on stale reply caps"
    runScenario   := fun _ => replyFixtureRun true .ready
    control       := some fun _ => replyFixtureRun true (.blockedOnReply (ObjId.ofNat 130) none) }

-- ============================================================================
-- AN11-A.4 — IPC / SchedContext / Lifecycle error path variants
-- ============================================================================

/-- Row: `endpointSendDual` rejects send to a non-endpoint object with
`.invalidCapability`. -/
private def row_invalidCapability_send_to_nonEndpoint : KernelErrorRejection :=
  { syscall       := "endpointSendDual"
    expectedError := (.invalidCapability 0)
    scenarioTag   := "AN11A.4.invalidCapability.send_to_nonEndpoint"
    scenarioDesc  := "SeLe4n.Testing.ipcSendKernel .send rejects when the target object is" ++
                     " present but not an Endpoint (e.g., a Notification)"
    runScenario   := fun _ => ipcFixtureRun .send (ObjId.ofNat 140) true true lowLabel
    control       := some fun _ => ipcFixtureRun .send (ObjId.ofNat 140) true false lowLabel }

/-- Row: `endpointSendDual` rejects send to absent endpoint with
`.objectNotFound`. -/
private def row_objectNotFound_send_missing : KernelErrorRejection :=
  { syscall       := "endpointSendDual"
    expectedError := .objectNotFound
    scenarioTag   := "AN11A.4.objectNotFound.send_missing_endpoint"
    scenarioDesc  := "SeLe4n.Testing.ipcSendKernel .send rejects when the endpoint does not" ++
                     " exist in the object store"
    runScenario   := fun _ => ipcFixtureRun .send (ObjId.ofNat 9999) false false lowLabel
    control       := some fun _ => ipcFixtureRun .send (ObjId.ofNat 9999) true false lowLabel }

/-- Row: `endpointQueueEnqueue` on a thread with non-`.ready` ipcState
returns `.alreadyWaiting`. -/
private def row_alreadyWaiting_enqueue_blocked : KernelErrorRejection :=
  { syscall       := "endpointQueueEnqueue"
    expectedError := .alreadyWaiting
    scenarioTag   := "AN11A.4.alreadyWaiting.enqueue_blocked_thread"
    scenarioDesc  := "Enqueueing a thread that is already in a blocking" ++
                     " state (.blockedOnSend) cannot succeed; the queue" ++
                     " operation rejects with .alreadyWaiting"
    runScenario   := fun _ =>
      let endpointId : ObjId := ObjId.ofNat 150
      let tid : ThreadId := ThreadId.ofNat 70
      let blocked : TCB := ((mkTcb 70).setIpcState (.blockedOnSend endpointId))
      let ep : Endpoint := {}
      let st : SystemState := { (default : SystemState) with
        objects := ((default : SystemState).objects.insert endpointId
          (.endpoint ep)).insert tid.toObjId (.tcb blocked) }
      runUnit (SeLe4n.Kernel.endpointQueueEnqueue endpointId false tid st) }

/-- Row: `validateSchedContextParams` rejects budget == 0 with seL4-MCS's
`seL4_RangeError` and the configure's bounds.  AK6-A (SC-H01) closed this
defense-in-depth gate. -/
private def row_rangeError_budget_zero : KernelErrorRejection :=
  { syscall       := "validateSchedContextParams"
    expectedError := (.rangeError SeLe4n.Kernel.configureMinBudget
      SeLe4n.Kernel.configureMaxPeriod)
    scenarioTag   := "AN11A.4.rangeError.budget_zero"
    scenarioDesc  := "AK6-A: SchedContext configure with budget=0 is" ++
                     " rejected (would violate replenishmentListWellFormed" ++
                     " — every replenishment amount must be positive)"
    runScenario   := fun _ =>
      SeLe4n.Kernel.SchedContextOps.validateSchedContextParams
        (budget := 0) (period := 1000) }

/-- Row: `validateSchedContextParams` rejects budget > period with seL4-MCS's
`seL4_RangeError`, the least budget and the period. -/
private def row_rangeError_budget_over_period : KernelErrorRejection :=
  { syscall       := "validateSchedContextParams"
    expectedError := (.rangeError SeLe4n.Kernel.configureMinBudget 1000)
    scenarioTag   := "AN11A.4.rangeError.budget_over_period"
    scenarioDesc  := "SchedContext budget must be ≤ period (cannot use" ++
                     " more than 100% of a period)"
    runScenario   := fun _ =>
      SeLe4n.Kernel.SchedContextOps.validateSchedContextParams
        (budget := 2000) (period := 1000) }

/-- Row: the checked configure decode refuses an extra-refills count above the
refill array's headroom with seL4-MCS's `seL4_RangeError` bounds
(`[0, refill_absolute_max - MIN_REFILLS]`). -/
private def row_rangeError_extra_refills_over_max : KernelErrorRejection :=
  { syscall       := "decodeSchedContextConfigureArgsChecked"
    expectedError := (.rangeError 0 SeLe4n.Kernel.configureMaxExtraRefills)
    scenarioTag   := "SX6.4.rangeError.extra_refills_over_max"
    scenarioDesc  := "WS-SX SX6.4: extra_refills + MIN_REFILLS above the refill" ++
                     " capacity is refused as seL4-MCS's decode refuses it"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeSchedContextConfigureArgsChecked
        (mkDecoded #[rv 1000, rv 10000,
          rv (SeLe4n.Kernel.configureMaxExtraRefills.toNat + 1), rv 0, rv 0]
          (syscallId := SyscallId.schedContextConfigure))) }

/-- Row: the configure decode refuses a message of four words, short of
seL4-MCS's five (`SchedControl_ConfigureFlags`), as truncated. -/
private def row_truncatedMessage_configure_four_words : KernelErrorRejection :=
  { syscall       := "decodeSchedContextConfigureArgsChecked"
    expectedError := .truncatedMessage
    scenarioTag   := "SX6.4.truncatedMessage.configure_four_words"
    scenarioDesc  := "WS-SX SX6.4: a configure message of four words, short of" ++
                     " seL4's five, is refused as truncated"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeSchedContextConfigureArgsChecked
        (mkDecoded #[rv 1000, rv 10000, rv 0, rv 0]
          (syscallId := SyscallId.schedContextConfigure))) }

/-- Row: `validatePriorityAuthority` rejects priority above
`maxHardwarePriority` with `.illegalAuthority` (AK8-D / C-M05). -/
private def row_illegalAuthority_priority_over_hw : KernelErrorRejection :=
  { syscall       := "validatePriorityAuthority"
    expectedError := .illegalAuthority
    scenarioTag   := "AN11A.4.illegalAuthority.priority_over_hw"
    scenarioDesc  := "AK8-D (C-M05): targetPriority above the platform's" ++
                     " 8-bit hardware priority register width is rejected"
    runScenario   := fun _ =>
      let caller : TCB := { mkTcb 80 with maxControlledPriority := ⟨10⟩ }
      SeLe4n.Kernel.SchedContext.PriorityManagement.validatePriorityAuthority caller
        (SeLe4n.Priority.mk 256) }

/-- Row: `validatePriorityAuthority` rejects priority above caller's MCP
with `.illegalAuthority`. -/
private def row_illegalAuthority_over_mcp : KernelErrorRejection :=
  { syscall       := "validatePriorityAuthority"
    expectedError := .illegalAuthority
    scenarioTag   := "AN11A.4.illegalAuthority.over_mcp"
    scenarioDesc  := "MCP-bounded priority discipline: target above the" ++
                     " caller's maxControlledPriority is rejected"
    runScenario   := fun _ =>
      let caller : TCB := { mkTcb 81 with maxControlledPriority := ⟨10⟩ }
      SeLe4n.Kernel.SchedContext.PriorityManagement.validatePriorityAuthority caller
        (SeLe4n.Priority.mk 50) }

/-- Row: `decodeUntypedRetypeArgs` rejects unknown type tag with
`.invalidTypeTag` (R7-E / L-10). -/
private def row_invalidTypeTag : KernelErrorRejection :=
  { syscall       := "decodeUntypedRetypeArgs"
    expectedError := .invalidTypeTag
    scenarioTag   := "AN11A.4.invalidTypeTag.unknown"
    scenarioDesc  := "Untyped carve with a type-tag value not in the" ++
                     " modeled KernelObjectType set (here, 99) is rejected" ++
                     " at the ABI decode boundary"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeUntypedRetypeArgs
        (mkDecoded #[rv 99, rv 0, rv 0, rv 0, rv 0, rv 1])) }

-- ============================================================================
-- AN11-A.5 — Architecture / Capability / Service residual variants
-- ============================================================================

/-- Row: `decodeVSpaceUnifyInstructionArgs` rejects non-canonical VAddr (≥ 2^48) with
`.addressOutOfBounds`. -/
private def row_addressOutOfBounds_vaddr : KernelErrorRejection :=
  { syscall       := "decodeVSpaceUnifyInstructionArgs"
    expectedError := .addressOutOfBounds
    scenarioTag   := "AN11A.5.addressOutOfBounds.non_canonical_vaddr"
    scenarioDesc  := "U2-B/U-H06: vspaceUnmap rejects VAddr ≥ 2^48 (outside" ++
                     " ARM64 48-bit canonical range)"
    runScenario   := fun _ =>
      runUnit (SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeVSpaceUnifyInstructionArgs
        (mkDecoded #[rv 0, rv (2^48)]) 65536) }

/-- Row: an audit read whose opcode names no read is refused
`.invalidSyscallArgument` (X5-E / M-11), as `decodeAuditReadOp` refuses it.
(WS-SX SX6.3, D6 retired the map's permissions-word refusal: seL4's rights and
attributes words are total.) -/
private def row_invalidSyscallArgument_auditOpcode : KernelErrorRejection :=
  { syscall       := "auditReadFastRefusal"
    expectedError := .invalidSyscallArgument
    scenarioTag   := "AN11A.5.invalidSyscallArgument.bad_audit_opcode"
    scenarioDesc  := "X5-E: an audit-read opcode from 30 names no read and" ++
                     " yields .invalidSyscallArgument"
    runScenario   := fun _ =>
      .error (SeLe4n.Kernel.auditReadFastRefusal SeLe4n.Kernel.defaultLabelingContext
        default (default : SystemState) 30 0 0) }

/-- Row: the production map wrapper rejects a physical address at or above the
platform's PA window with `.addressOutOfBounds`.  WS-BP BP7.1 retired AK3-E's
decode-time bound (`decodeVSpaceMapArgsChecked`) with the physical-address
operand it bounded — MR2 is a frame capability now — so the bound this row pins
is the one that applies to a resolved frame's `base`, inside
`vspaceMapPageCheckedWithFlushFromState`, checked before the ASID is resolved. -/
private def row_addressOutOfBounds_paddr : KernelErrorRejection :=
  { syscall       := "vspaceMapPageCheckedWithFlushFromState"
    expectedError := .addressOutOfBounds
    scenarioTag   := "AN11A.5.addressOutOfBounds.paddr_over_width"
    scenarioDesc  := "the production map wrapper rejects a physical" ++
                     " address at or above the platform's PA window" ++
                     " (the bound a resolved frame's base is held to)"
    runScenario   := fun _ =>
      let st : SystemState := default
      runUnit (SeLe4n.Kernel.Architecture.vspaceMapPageCheckedWithFlushFromState
        (SeLe4n.ASID.ofNat 1) (SeLe4n.VAddr.ofNat 0x1000)
        (SeLe4n.PAddr.ofNat (2 ^ st.machine.physicalAddressWidth))
        PagePermissions.readOnly st) }

/- The exception model's error arms (an FIQ reports `.notSupported`, an SError
`.hardwareFault`, and a data abort or a PC-alignment fault with no current
thread `.vmFault` / `.userException`) are not rows: they belong to the
specification dispatcher `dispatchException`, which the compiled kernel never
runs (its fault entry is `faultEntryStep`, and the trap layer handles FIQ and
SError itself), so it is proof-only and no executable can call it.  Each arm is
a theorem instead: `dispatchException_fiq`, `dispatchException_serror`,
`dispatchSynchronousException_dataAbort_unattributable` and
`dispatchSynchronousException_alignment_unattributable`. -/

/-- Row: `cspaceMint` on absent CNode returns `.objectNotFound`. -/
private def row_objectNotFound_mint_missing_cnode : KernelErrorRejection :=
  { syscall       := "cspaceMint"
    expectedError := .objectNotFound
    scenarioTag   := "AN11A.5.objectNotFound.mint_missing_cnode"
    scenarioDesc  := "cspaceLookupSlot inside cspaceMint propagates" ++
                     " .objectNotFound when the source CNode is absent"
    runScenario   := fun _ =>
      runUnit (cspaceMint
        ⟨ObjId.ofNat 9999, SeLe4n.Slot.ofNat 0⟩
        ⟨ObjId.ofNat 9999, SeLe4n.Slot.ofNat 1⟩
        AccessRightSet.empty none (default : SystemState)) }

/-- Row: `setIPCBufferFrom` refuses a nonzero address whose capability is
not a frame with `.illegalState`, seL4's `seL4_IllegalOperation` from
`checkValidIPCBuffer`. -/
private def row_illegalState_ipcBuffer_not_frame : KernelErrorRejection :=
  { syscall       := "setIPCBufferFrom"
    expectedError := .illegalState
    scenarioTag   := "AN11A.5.illegalState.ipcBuffer_not_frame"
    scenarioDesc  := "An endpoint capability offered as the IPC buffer's" ++
                     " frame is refused before any state mutation"
    runScenario   := fun _ => setIpcBufferFromSlot (ipcBufferFrameState) 1 0x400 }

/- Note on `applyMachineConfigChecked`: this validator rejects malformed
`MachineConfig` with an `Except String _` (rather than a `KernelError`),
so it cannot be expressed as a `KernelErrorRejection` row.  When a future
refactor unifies the Except wrapper with `KernelError`, add a row here
(e.g., `row_addressOutOfBounds_pa_width_over_52`) and bump
`errorMatrixFloor` accordingly. -/

-- ============================================================================
-- AN11-A.6 (audit-pass v2) — additional variants identified in the deep audit
--
-- The initial AN11-A landing covered 28 distinct variants across 41 rows.
-- The audit-pass v2 sweep added rows for 6 more variants that have
-- straightforward production trigger paths but were not previously
-- exercised by the matrix:  `invalidObjectType`, `translationFault`,
-- `endpointQueueEmpty`, `untypedTypeMismatch`, `untypedDeviceRestriction`,
-- `childIdSelfOverwrite` (whose row became `untypedAllocSizeTooSmall`'s when
-- discriminant 24 was retired).
-- ============================================================================

/-- Row: `storeObjectKindChecked` rejects a cross-variant overwrite with
`.invalidObjectType` (AL6 / AK7-F.cascade). -/
private def row_invalidObjectType_cross_variant : KernelErrorRejection :=
  { syscall       := "storeObjectKindChecked"
    expectedError := .invalidObjectType
    scenarioTag   := "AN11A.6.invalidObjectType.cross_variant"
    scenarioDesc  := "AL6: storeObjectKindChecked refuses to overwrite a" ++
                     " populated slot with an object of a different variant" ++
                     " (e.g., writing a SchedContext at an oid holding a TCB)"
    runScenario   := fun _ =>
      let oid : ObjId := ObjId.ofNat 700
      let tcb : TCB := mkTcb 700
      let sc : Kernel.SchedContext :=
        { scId := SchedContextId.ofObjId oid
          budget := ⟨100⟩, period := ⟨1000⟩
          budgetRemaining := ⟨100⟩
          boundThreadCode := 0, isActive := false
          refillTailCount := 0 }
      let st : SystemState := { (default : SystemState) with
        objects := (default : SystemState).objects.insert oid (.tcb tcb) }
      runUnit (SeLe4n.Model.storeObjectKindChecked oid (.schedContext sc) st) }

/-- Row: `vspaceLookupFull` on an address its bound root does not map
returns `.translationFault`. -/
private def row_translationFault_lookup_unmapped : KernelErrorRejection :=
  { syscall       := "vspaceLookupFull"
    expectedError := .translationFault
    scenarioTag   := "AN11A.6.translationFault.lookup_unmapped"
    scenarioDesc  := "Translating an address the bound VSpace root does not" ++
                     " map is a translation fault"
    runScenario   := fun _ =>
      let st : SystemState :=
        ({ objects := [(ObjId.ofNat 801, .vspaceRoot
              { asid := SeLe4n.ASID.ofNat 1, mappings := {} })] }
          : SeLe4n.Testing.BootstrapBuilder).build
      runUnit (SeLe4n.Kernel.Architecture.vspaceLookupFull (SeLe4n.ASID.ofNat 1)
        (SeLe4n.VAddr.ofNat 0x400) st) }

/-- Row: `setIPCBufferFrom` refuses a device frame with `.illegalState`:
seL4's `checkValidIPCBuffer` refuses a device frame as an IPC buffer. -/
private def row_illegalState_ipcBuffer_device_frame : KernelErrorRejection :=
  { syscall       := "setIPCBufferFrom"
    expectedError := .illegalState
    scenarioTag   := "AN11A.6.illegalState.ipcBuffer_device_frame"
    scenarioDesc  := "A device frame offered as the IPC buffer is refused" ++
                     " before any state mutation"
    runScenario   := fun _ => setIpcBufferFromSlot (ipcBufferFrameState (device := true)) 0 0x400 }

/-- Row: `endpointQueuePopHead` on an empty queue returns
`.endpointQueueEmpty`. -/
private def row_endpointQueueEmpty_pop_empty : KernelErrorRejection :=
  { syscall       := "endpointQueuePopHead"
    expectedError := .endpointQueueEmpty
    scenarioTag   := "AN11A.6.endpointQueueEmpty.pop_empty_queue"
    scenarioDesc  := "Popping from an empty endpoint queue returns" ++
                     " .endpointQueueEmpty rather than silently producing" ++
                     " an invalid result"
    runScenario   := fun _ =>
      let endpointId : ObjId := ObjId.ofNat 900
      let ep : Endpoint := {}  -- empty sendQ + receiveQ by default
      let st : SystemState := { (default : SystemState) with
        objects := (default : SystemState).objects.insert endpointId
          (.endpoint ep) }
      runUnit (SeLe4n.Kernel.endpointQueuePopHead endpointId false st) }

/-- Row: the untyped carve (`untypedRetypeObject`) on a non-untyped source returns
`.untypedTypeMismatch`. -/
private def row_untypedTypeMismatch : KernelErrorRejection :=
  { syscall       := "untypedRetypeObject"
    expectedError := .untypedTypeMismatch
    scenarioTag   := "AN11A.6.untypedTypeMismatch.source_not_untyped"
    scenarioDesc  := "WS-F2: the carve rejects when its capability's" ++
                     " object is present but is not an UntypedObject"
    runScenario   := fun _ =>
      let untypedId : ObjId := ObjId.ofNat 1000
      let childId : ObjId := ObjId.ofNat 1001
      let cnodeId : ObjId := ObjId.ofNat 1002
      -- Source is a Notification, NOT an Untyped — triggers type mismatch.
      let n : Notification := { state := .idle }
      -- Need a CSpace with the authority cap; build a minimal CNode.
      let authCap : Capability :=
        { target := .object untypedId
          rights := AccessRightSet.singleton .write }
      let cn : CNode := mkEmptyCNode.insert (SeLe4n.Slot.ofNat 0) authCap
      let st : SystemState := { (default : SystemState) with
        objects := ((default : SystemState).objects.insert untypedId
          (.notification n)).insert cnodeId (.cnode cn) }
      runUnit (SeLe4n.Kernel.untypedRetypeObject ⟨cnodeId, SeLe4n.Slot.ofNat 0⟩ childId
        ⟨cnodeId, SeLe4n.Slot.ofNat 1⟩ .endpoint st) }

/-- Row: the untyped carve (`untypedRetypeObject`) of a child untyped smaller
than an untyped's allocation size returns `.untypedAllocSizeTooSmall`.  It
replaced the `childIdSelfOverwrite` row when every carve's id came to be drawn
fresh from its untyped's range (WS-SX SX53.1 part 6), so no carve can name its
own untyped. -/
private def row_untypedAllocSizeTooSmall : KernelErrorRejection :=
  { syscall       := "untypedRetypeObject"
    expectedError := .untypedAllocSizeTooSmall
    scenarioTag   := "SX53.untypedAllocSizeTooSmall.child_untyped_below_page"
    scenarioDesc  := "the carve rejects a child untyped of 2^4 bytes," ++
                     " below an untyped's allocation size of one page"
    runScenario   := fun _ =>
      let untypedId : ObjId := ObjId.ofNat 1100
      let cnodeId : ObjId := ObjId.ofNat 1102
      let ut : UntypedObject :=
        { regionBase := SeLe4n.PAddr.ofNat 0x10000
          regionSize := 4096
          isDevice := false
          children := []
          parent := none }
      let authCap : Capability :=
        { target := .object untypedId
          rights := AccessRightSet.singleton .write }
      let cn : CNode := mkEmptyCNode.insert (SeLe4n.Slot.ofNat 0) authCap
      let st : SystemState := { (default : SystemState) with
        objects := ((default : SystemState).objects.insert untypedId
          (.untyped ut)).insert cnodeId (.cnode cn) }
      -- A 16-byte child untyped — below the page an untyped takes.
      runUnit (SeLe4n.Kernel.untypedRetypeObject ⟨cnodeId, SeLe4n.Slot.ofNat 0⟩
        (ObjId.ofNat 1101) ⟨cnodeId, SeLe4n.Slot.ofNat 1⟩ (.untyped 4) st) }

/-- Row: the untyped carve (`untypedRetypeObject`) with a child whose extent
lies past the machine's physical address width returns `.addressOutOfBounds`. -/
private def row_addressOutOfBounds_childExtent : KernelErrorRejection :=
  { syscall       := "untypedRetypeObject"
    expectedError := .addressOutOfBounds
    scenarioTag   := "ZA5.4.addressOutOfBounds.child_extent_over_width"
    scenarioDesc  := "the carve rejects a child identifier whose" ++
                     " largest extent (id x page) ends past" ++
                     " 2^physicalAddressWidth, so no object's scrub, now or" ++
                     " after an in-place retype, names an address no memory has"
    runScenario   := fun _ =>
      let untypedId : ObjId := ObjId.ofNat 1150
      let cnodeId : ObjId := ObjId.ofNat 1152
      -- The default machine is 52 bits wide and the largest kind is a 4-KiB
      -- page, so 2^40 is the first identifier refused, even for a 64-byte
      -- endpoint (a later retype could make it a page-sized kind).
      let childId : ObjId := ObjId.ofNat (2 ^ 40)
      let ut : UntypedObject :=
        { regionBase := SeLe4n.PAddr.ofNat 0x10000
          regionSize := 4096
          isDevice := false
          children := []
          parent := none }
      let authCap : Capability :=
        { target := .object untypedId
          rights := AccessRightSet.singleton .write }
      let cn : CNode := mkEmptyCNode.insert (SeLe4n.Slot.ofNat 0) authCap
      let st : SystemState := { (default : SystemState) with
        objects := ((default : SystemState).objects.insert untypedId
          (.untyped ut)).insert cnodeId (.cnode cn) }
      runUnit (SeLe4n.Kernel.untypedRetypeObject ⟨cnodeId, SeLe4n.Slot.ofNat 0⟩ childId
        ⟨cnodeId, SeLe4n.Slot.ofNat 1⟩ .endpoint st) }

/-- Row: the untyped carve (`untypedRetypeObject`) from a device untyped to a non-untyped
target returns `.untypedDeviceRestriction`. -/
private def row_untypedDeviceRestriction : KernelErrorRejection :=
  { syscall       := "untypedRetypeObject"
    expectedError := .untypedDeviceRestriction
    scenarioTag   := "AN11A.6.untypedDeviceRestriction.device_to_typed"
    scenarioDesc  := "WS-F2: device untyped regions cannot back typed" ++
                     " kernel objects (only other untypeds), guarding" ++
                     " against MMIO regions hosting kernel state"
    runScenario   := fun _ =>
      let untypedId : ObjId := ObjId.ofNat 1200
      let childId : ObjId := ObjId.ofNat 1201
      let cnodeId : ObjId := ObjId.ofNat 1202
      let ut : UntypedObject :=
        { regionBase := SeLe4n.PAddr.ofNat 0xFE000000  -- an arbitrary device range
          regionSize := 4096
          isDevice := true   -- device untyped
          children := []
          parent := none }
      let authCap : Capability :=
        { target := .object untypedId
          rights := AccessRightSet.singleton .write }
      let cn : CNode := mkEmptyCNode.insert (SeLe4n.Slot.ofNat 0) authCap
      let st : SystemState := { (default : SystemState) with
        objects := ((default : SystemState).objects.insert untypedId
          (.untyped ut)).insert cnodeId (.cnode cn) }
      -- Carve an Endpoint — forbidden from a device untyped.
      runUnit (SeLe4n.Kernel.untypedRetypeObject ⟨cnodeId, SeLe4n.Slot.ofNat 0⟩ childId
        ⟨cnodeId, SeLe4n.Slot.ofNat 1⟩ .endpoint st) }

-- ============================================================================
-- The matrix
-- ============================================================================

/-- AN11-A — full matrix of KernelError rejection scenarios. -/
def errorMatrix : List KernelErrorRejection :=
  [ -- AN11-A.2 baseline
    row_rangeError_period_zero,
    row_alignmentError_ipcBuffer,
    row_objectNotFound_ipcBuffer_missing_tcb,
    row_truncatedMessage_mint_five_words,
    row_invalidSyscallNumber,
    row_invalidMessageInfo,
    row_rangeError_period_over_max,
    row_invalidRegister,
    row_flowDenied_send_secret_to_public,
    row_flowDenied_call_secret_to_public,
    row_illegalState_no_current,
    row_policyDenied_insecure_default,
    row_nullCapability_mint,
    -- AN11-A.3 security-priority
    row_revocationRequired_retype_inUse_reply,
    row_asidNotBound_vspaceUnmap,
    row_schedulerInvariantViolation,
    row_alignmentError_security,
    row_targetSlotOccupied,
    row_replyCapInvalid_unlinked_reply,
    row_replyCapInvalid_not_blocked,
    -- AN11-A.4 IPC / SchedContext / Lifecycle
    row_invalidCapability_send_to_nonEndpoint,
    row_objectNotFound_send_missing,
    row_alreadyWaiting_enqueue_blocked,
    row_rangeError_budget_zero,
    row_rangeError_budget_over_period,
    row_rangeError_extra_refills_over_max,
    row_truncatedMessage_configure_four_words,
    row_illegalAuthority_priority_over_hw,
    row_illegalAuthority_over_mcp,
    row_invalidTypeTag,
    -- AN11-A.5 architecture / residual
    row_addressOutOfBounds_vaddr,
    row_invalidSyscallArgument_auditOpcode,
    row_addressOutOfBounds_paddr,
    row_objectNotFound_mint_missing_cnode,
    row_illegalState_ipcBuffer_not_frame,
    -- AN11-A.6 audit-pass v2 additions
    row_invalidObjectType_cross_variant,
    row_translationFault_lookup_unmapped,
    row_illegalState_ipcBuffer_device_frame,
    row_endpointQueueEmpty_pop_empty,
    row_untypedTypeMismatch,
    row_untypedAllocSizeTooSmall,
    row_addressOutOfBounds_childExtent,
    row_untypedDeviceRestriction ]

-- ============================================================================
-- AN11-A.6 — Coverage-witness theorems
-- ============================================================================

/-- AN11-A.6: Coverage witness — the matrix has at least 35 rows, meeting
the audit's recommended floor.  The `KERRORMATRIX_ROWS` CI metric (in
`scripts/store_reader_hygiene_baseline.sh`) tracks the actual count over time. -/
theorem errorMatrix_covers_at_least_35 :
    errorMatrix.length ≥ 35 := by decide

/-- AN11-A.6: The matrix never decreases below the post-AN11 floor
`errorMatrixFloor` (the AN11 closing count, less the two service-graph
rows that WS-ZA ZA5.4 part 32 removed with the graph and the four
exception-model rows whose dispatcher became proof-only).  CI's monotonicity
guard turns any future deletion into a pipeline failure. -/
def errorMatrixFloor : Nat := 42

/-- AN11-A.6: The audit's security-priority variants are the targets
the matrix MUST exercise.  We verify coverage at runtime in `runAll` (via
`securityPriorityVariants` below) rather than at compile time, because
`KernelErrorRejection.runScenario` is an opaque `Unit → Except` thunk and
`decide` over the `errorMatrix.any (· = …)` predicate does not always
reduce in the term-mode prover. -/
def securityPriorityVariants : List KernelError :=
  [ .revocationRequired
  , .asidNotBound
  , .schedulerInvariantViolation
  , .alignmentError
  , .vmFault
  , .targetSlotOccupied
  , .dependencyViolation  -- audit-named; current code returns .objectNotFound
  , .replyCapInvalid ]

/-- Runtime helper: the set of `KernelError` variants the matrix actually
exercises.  Used by `runAll` to print a coverage diff against
`securityPriorityVariants`. -/
def coveredVariants : List KernelError :=
  errorMatrix.foldr (fun r acc =>
    if acc.contains r.expectedError then acc else r.expectedError :: acc) []

-- ============================================================================
-- Suite runner
-- ============================================================================

/-- Run a single matrix row, printing PASS/FAIL with the scenarioTag and
return whether the row passed. -/
def runRow (row : KernelErrorRejection) : IO Bool := do
  -- The near miss must succeed, or the row's refusal may be another guard's.
  if let some control := row.control then
    if let .error e := control () then
      IO.println
        s!"FAIL  [{row.scenarioTag}] {row.syscall}: its control (the guarded condition made to hold) refused with {repr e}"
      return false
  match row.runScenario () with
  | .ok _ =>
      IO.println
        s!"FAIL  [{row.scenarioTag}] {row.syscall}: expected {repr row.expectedError}, got .ok"
      return false
  | .error e =>
      if e = row.expectedError then
        IO.println
          s!"PASS  [{row.scenarioTag}] {row.syscall}: {repr e}"
        return true
      else
        IO.println
          s!"FAIL  [{row.scenarioTag}] {row.syscall}: expected {repr row.expectedError}, got {repr e}"
        return false

/-- Walk the entire matrix, returning `true` iff every row asserted its
expected error variant.  Also prints a security-priority coverage diff. -/
def runAll : IO Bool := do
  let rows := errorMatrix
  IO.println s!"KernelError matrix: {rows.length} rows (floor: {errorMatrixFloor})"
  let mut allOk : Bool := true
  for row in rows do
    let ok ← runRow row
    if !ok then allOk := false
  -- Coverage diff against security-priority variants
  let covered := coveredVariants
  IO.println s!"Coverage: {covered.length} distinct variants exercised"
  let missing := securityPriorityVariants.filter (fun v => !covered.contains v)
  if !missing.isEmpty then
    IO.println s!"Security-priority variants NOT exercised: {repr missing}"
    -- Treat the (audit-named but currently unexercised) `dependencyViolation`
    -- and other documented gaps as informational; the matrix's row-count
    -- floor already enforces no regression.
  return allOk

end SeLe4n.Testing.KernelErrorMatrix

def main : IO UInt32 := do
  let ok ← SeLe4n.Testing.KernelErrorMatrix.runAll
  if ok then
    IO.println "kernel_error_matrix_suite: ALL PASS"
    return 0
  else
    IO.println "kernel_error_matrix_suite: FAILURES"
    return 1
