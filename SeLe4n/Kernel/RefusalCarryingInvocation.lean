-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalCarryingDispatch
import SeLe4n.Kernel.VSpaceRemapPerform
import SeLe4n.Kernel.IPC.CrossCore.SuspendAdmission
import SeLe4n.Kernel.RefusalReads.VSpace
import SeLe4n.Kernel.Lifecycle.TcbRegisters.Refinement

/-!
# Capability invocations on the register file

WS-ZA ZA5.1.  The capability invocations the IPC rows do not route — the
CSpace, untyped, VSpace, page-table, TCB, notification-binding and
and scheduling-context binding calls — read their
arguments from the caller's register file (`msgRegOfFile`) instead of a decode
record's message-register array.  `dispatchInvocationBy` is
`dispatchWithCapChecked` reading the register file
(`dispatchWithCapChecked_eq_invocationBy`), and `dispatchInvocationCheckedR`
runs it behind the shared operand check (`dispatchOperandCheckedR`), agreeing
with `dispatchSyscallChecked` (`dispatchInvocationCheckedR_agrees`).

Every routed invocation is inert and records no declassification, so its taint
step leaves the state as the arm left it (`applySyscallTaintAfter_inert`), and
checks its rights in the classic order.  The scheduling-context configure and
the CNode copy carry a fifth argument word and are routed as the entry's
`overflowOne` arm (`dispatchOverflowOneCheckedR`, at the end of this file); the
declassification and audit calls are the entry's `audited` arm
(`RefusalCarryingDeclassification`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open Architecture.SyscallArgDecode
open Architecture.RegisterDecode (routedInvocation)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `callerExtraCapAddr?` in continuation form: the address goes to `kSome`
and its absence to `kNone`, so no `Option` is built (`callerExtraCapAddrK_eq`).
The buffer is looked up as a sender's (`lookupIPCBuffer`, `bufferFrameBaseK`)
and the word resolved in it as `ipcBufferWordIn?` resolves it, read-only. -/
@[inline] def callerExtraCapAddrK {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (n i : Nat) (kNone : Unit → α) (kSome : SeLe4n.CPtr → α) : α :=
  if i < min n maxExtraCaps then
    match st.getObject? tid.toObjId with
    | some (.tcb tcb) =>
      let idx := Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord i
      if idx < Architecture.IpcBufferRead.ipcBufferWords then
        Architecture.IpcBufferRead.bufferFrameBaseK st false tcb.ipcBufferCap tcb.ipcBuffer kNone
          (fun base =>
            let pa := Architecture.IpcBufferRead.ipcBufferWordAt base idx
            if Architecture.IpcBufferRead.bufferWordAligned pa then
              kSome (SeLe4n.CPtr.ofWord (Architecture.IpcBufferRead.userWordAt st.machine pa))
            else kNone ())
      else kNone ()
    | _ => kNone ()
  else kNone ()

theorem callerExtraCapAddrK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (n i : Nat) (kNone : Unit → α) (kSome : SeLe4n.CPtr → α) :
    callerExtraCapAddrK st tid n i kNone kSome =
      match callerExtraCapAddr? st tid n i with
      | none => kNone ()
      | some a => kSome a := by
  unfold callerExtraCapAddrK callerExtraCapAddr? senderExtraCapAddr?
    Architecture.IpcBufferRead.ipcBufferWordPAddrIn? Architecture.IpcBufferRead.ipcBufferWordIn?
  by_cases h1 : i < min n maxExtraCaps
  · simp only [h1, ↓reduceIte]
    rcases st.getObject? tid.toObjId with _ | o
    · rfl
    cases o <;> try rfl
    rename_i tcb
    dsimp only
    by_cases h2 : Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord i <
        Architecture.IpcBufferRead.ipcBufferWords
    · simp only [h2, ↓reduceIte]
      rw [Architecture.IpcBufferRead.bufferFrameBaseK_eq]
      unfold Architecture.IpcBufferRead.lookupIPCBuffer
      rcases Architecture.IpcBufferRead.bufferFrameBase? st false tcb.ipcBufferCap tcb.ipcBuffer
        with _ | base
      · rfl
      dsimp only
      split <;> rfl
    · simp only [h2, ↓reduceIte]
      rcases Architecture.IpcBufferRead.lookupIPCBuffer false st tcb with _ | base <;> rfl
  · simp only [h1, ↓reduceIte]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `callerExtraCapAddrK` as compiled: the word's bound and address on machine
words (`IpcBufferRead.capsWordIn?`). -/
@[inline] def callerExtraCapAddrKImpl {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (n i : Nat) (kNone : Unit → α) (kSome : SeLe4n.CPtr → α) : α :=
  if i < min n maxExtraCaps then
    match st.getObject? tid.toObjId with
    | some (.tcb tcb) =>
      if i < 6 then
        Architecture.IpcBufferRead.bufferFrameBaseK st false tcb.ipcBufferCap tcb.ipcBuffer kNone
          (fun base =>
            let pa := PAddr.ofWord (base.word + (122 + i.toUInt64) * 8)
            if Architecture.IpcBufferRead.bufferWordAligned pa then
              kSome (SeLe4n.CPtr.ofWord (Architecture.IpcBufferRead.userWordAt st.machine pa))
            else kNone ())
      else kNone ()
    | _ => kNone ()
  else kNone ()

@[csimp] theorem callerExtraCapAddrK_eq_impl : @callerExtraCapAddrK = @callerExtraCapAddrKImpl := by
  funext α st tid n i kNone kSome
  unfold callerExtraCapAddrK callerExtraCapAddrKImpl
  obtain ⟨hB, _⟩ := Architecture.IpcBufferRead.capsOrBadgesWord_bounds i
  simp only [Architecture.IpcBufferRead.ipcBufferWordAt_capsOrBadges, hB]

/-- **A CNode operation's two slots, its source root the caller's extra
capability 0** (seL4's `excaprefs[0]`): `resolveCNodeOpSlotsK` on the address
`callerExtraCapAddr?` reads, each case handed a known constructor, so the
compiled walk builds no `Option` (`resolveCallerCNodeOpSlotsK_eq`). -/
@[inline] def resolveCallerCNodeOpSlotsK {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (xc : Nat) (destRoot : Capability) (destIndex : SeLe4n.CPtr) (destDepth : Nat)
    (srcIndex : SeLe4n.CPtr) (srcDepth : Nat) (onErr : KernelError → α)
    (onOk : SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → α) : α :=
  callerExtraCapAddrK st tid xc 0
    (fun _ => resolveCNodeOpSlotsK tid destRoot destIndex destDepth none srcIndex srcDepth st
      onErr onOk)
    (fun srcRoot => resolveCNodeOpSlotsK tid destRoot destIndex destDepth (some srcRoot)
      srcIndex srcDepth st onErr onOk)

theorem resolveCallerCNodeOpSlotsK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (xc : Nat) (destRoot : Capability) (destIndex : SeLe4n.CPtr) (destDepth : Nat)
    (srcIndex : SeLe4n.CPtr) (srcDepth : Nat) (onErr : KernelError → α)
    (onOk : SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → α) :
    resolveCallerCNodeOpSlotsK st tid xc destRoot destIndex destDepth srcIndex srcDepth onErr
        onOk =
      resolveCNodeOpSlotsK tid destRoot destIndex destDepth (callerExtraCapAddr? st tid xc 0)
        srcIndex srcDepth st onErr onOk := by
  unfold resolveCallerCNodeOpSlotsK
  rw [callerExtraCapAddrK_eq]
  cases callerExtraCapAddr? st tid xc 0 <;> rfl

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `resolveSetSpace` in continuation form: the fault endpoint, CSpace root and
VSpace root addresses are extra capabilities 0, 1 and 2, read in continuation
form (`callerExtraCapAddrK`), a missing one `.truncatedMessage`; then
`resolveSetSpaceAtK`, so no `Option` or address record is built
(`resolveSetSpaceK_eq`). -/
@[inline] def resolveSetSpaceK {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId) (xc : Nat)
    (args : SeLe4n.Kernel.Architecture.SyscallArgDecode.SetSpaceArgs) (onErr : KernelError → α)
    (onOk : SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId →
      SeLe4n.Slot → α) : α :=
  callerExtraCapAddrK st tid xc 0 (fun _ => onErr .truncatedMessage) fun fhAddr =>
    callerExtraCapAddrK st tid xc 1 (fun _ => onErr .truncatedMessage) fun cnAddr =>
      callerExtraCapAddrK st tid xc 2 (fun _ => onErr .truncatedMessage) fun vrAddr =>
        resolveSetSpaceAtK tid cnAddr vrAddr fhAddr args st onErr onOk

theorem resolveSetSpaceK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId) (xc : Nat)
    (args : SeLe4n.Kernel.Architecture.SyscallArgDecode.SetSpaceArgs) (onErr : KernelError → α)
    (onOk : SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId →
      SeLe4n.Slot → α) :
    resolveSetSpaceK st tid xc args onErr onOk =
      match resolveSetSpace tid xc args st with
      | .error e => onErr e
      | .ok (cnSrc, vrSrc, fhSrc) =>
        onOk cnSrc.cnode cnSrc.slot vrSrc.cnode vrSrc.slot fhSrc.cnode fhSrc.slot := by
  unfold resolveSetSpaceK resolveSetSpace
  simp only [callerExtraCapAddrK_eq]
  cases callerExtraCapAddr? st tid xc 0 <;> cases callerExtraCapAddr? st tid xc 1 <;>
    cases callerExtraCapAddr? st tid xc 2 <;> simp only [resolveSetSpaceAtK_eq] <;> rfl

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `resolveSetTimeoutEndpoint` in continuation form: the slot is resolved
through `lookupSlotK` and handed on as its CNode's and slot's words, so no
`Option`, slot reference or `Except` is built
(`resolveSetTimeoutEndpointK_eq`). -/
@[inline] def resolveSetTimeoutEndpointK {α : Type} (callerTid : SeLe4n.ThreadId) (xc : Nat)
    (st : SystemState) (onErr : KernelError → α) (onOk : SeLe4n.ObjId → SeLe4n.Slot → α) : α :=
  callerExtraCapAddrK st callerTid xc 0 (fun _ => onErr .truncatedMessage) fun thAddr =>
    match st.getTcb? callerTid with
    | none => onErr .objectNotFound
    | some callerTcb =>
      lookupSlotK callerTcb thAddr st (fun t a b c => onErr (.lookupRefused t a b c)) onOk

theorem resolveSetTimeoutEndpointK_eq {α : Type} (callerTid : SeLe4n.ThreadId) (xc : Nat)
    (st : SystemState) (onErr : KernelError → α) (onOk : SeLe4n.ObjId → SeLe4n.Slot → α) :
    resolveSetTimeoutEndpointK callerTid xc st onErr onOk =
      match resolveSetTimeoutEndpoint callerTid xc st with
      | .error e => onErr e
      | .ok thSrc => onOk thSrc.cnode thSrc.slot := by
  unfold resolveSetTimeoutEndpointK resolveSetTimeoutEndpoint
  rw [callerExtraCapAddrK_eq]
  cases callerExtraCapAddr? st callerTid xc 0 with
  | none => rfl
  | some thAddr =>
    simp only
    cases st.getTcb? callerTid with
    | none => rfl
    | some callerTcb =>
      simp only
      rw [lookupSlotK_eq]
      cases lookupSlot callerTcb thAddr st with
      | error f => simp only [KernelError.lookupRefused_word]
      | ok thSrc => rfl

/-- WS-SX SX74.1: **the copy's arm** — the decode, the source read as extra
capability 0 and resolved with the read right, refused `.invalidCapability 1`
when it names no thread, then the copy.  The checked dispatch runs it behind
the label rule (`tcbRegistersLabelGate`). -/
noncomputable def copyRegistersArm (xc : Nat) (layout : SyscallRegisterLayout)
    (regs : RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (objId : SeLe4n.ObjId) : Kernel Unit :=
  fun st =>
        match decodeCopyRegistersArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args =>
          match callerExtraCapAddr? st tid xc 0 with
          | none => .error .truncatedMessage
          | some srcCPtr =>
            match resolveCallerCapObject tid srcCPtr (some .read) st with
            | .error e => .error (e.forArgumentCap 1)
            | .ok (_, srcId) =>
              match validateThreadIdArg (⟨objId.word⟩ : ThreadId),
                  validateThreadIdArg (⟨srcId.word⟩ : ThreadId) with
              | .error e, _ => .error e
              | .ok _, .error _ => .error (.invalidCapability 1)
              | .ok dest, .ok src =>
                match Lifecycle.TcbRegisters.copyRegistersOnCore dest src args executingCore st with
                | .ok st' => .ok ((), st')
                | .error e => .error e

/-- `dispatchWithCapChecked`'s arm for a routed invocation, its arguments read
from the register file `regs` through `layout` and its operand address given
(`dispatchWithCapChecked_eq_invocationBy`).  Each decode reads the file at its
own call (`msgRegOfFile`), so no reader closure is built.
Any other syscall is `.illegalState`; the entry routes none here.  A
specification only: the compiled arm is `dispatchInvocationByR`, and the
dispatcher is noncomputable, so the compiler refuses any compiled code that
names it. -/
noncomputable def dispatchInvocationBy (ctx : LabelingContext) (sid : OperationId) (capAddr : SeLe4n.CPtr)
    (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState) : Except KernelError (Unit × SystemState) :=
  match sid with
  | .cspaceMove =>
    match cap.target with
    | .object cnodeId =>
        match decodeCSpaceMoveArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args =>
            if !cnodeInvoked cnodeId st then .error .objectNotFound else
            match resolveCNodeOpSlots tid cap args.destIndex args.destDepth
                (callerExtraCapAddr? st tid xc 0) args.srcIndex args.srcDepth st with
            | .error e => .error e
            | .ok (src, dst) => cspaceMoveChecked ctx src dst st
    | _ => .error (.invalidCapability 0)
  | .cspaceDelete =>
    match cap.target with
    | .object cnodeId =>
        match decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args =>
            if !cnodeInvoked cnodeId st then .error .objectNotFound else
            let addr : CSpaceAddr := { cnode := cnodeId, slot := args.targetSlot }
            cspaceDeleteSlotZombie executingCore addr st
    | _ => .error (.invalidCapability 0)
  | .cspaceRevoke =>
    match cap.target with
    | .object cnodeId =>
        match decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args =>
            if !cnodeInvoked cnodeId st then .error .objectNotFound else
            let addr : CSpaceAddr := { cnode := cnodeId, slot := args.targetSlot }
            cspaceRevokeCdtFinalising executingCore addr st
    | _ => .error (.invalidCapability 0)
  | .mintReplyCap =>
    match cap.target with
    | .object cnodeId =>
        match decodeMintReplyCapArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args =>
            if !cnodeInvoked cnodeId st then .error .objectNotFound else
            let src : CSpaceAddr := { cnode := cnodeId, slot := args.srcSlot }
            let dst : CSpaceAddr := { cnode := cnodeId, slot := args.dstSlot }
            mintReplyCapWithCdt src dst st
    | _ => .error (.invalidCapability 0)
  | .vspaceMap =>
    match cap.target with
    | .object _ =>
          match decodePageMapArgsBy (msgRegOfFile layout regs) with
          | .error e => .error e
          | .ok words =>
            match callerExtraCapAddr? st tid xc 0 with
            | none => .error .truncatedMessage
            | some rootCPtr =>
              match resolvePageMapOperands tid capAddr rootCPtr cap words st with
              | .error e => .error e
              | .ok (_, args) => vspaceMapOrRemapFromFrameCap tid executingCore args st
    | _ => .error (.invalidCapability 0)
  | .vspaceUnmap =>
    match cap.target with
    | .object _ =>
        match resolveCallerCapSlot tid capAddr (operationRequiredRight .vspaceUnmap) st with
        | .error e => .error e
        | .ok (slot, _, _) => vspaceUnmapFrameCap executingCore slot st
    | _ => .error (.invalidCapability 0)
  | .vspaceCleanData =>
    match cap.target with
    | .object rootId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.vspaceFlush .clean rootId args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .vspaceInvalidateData =>
    match cap.target with
    | .object rootId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.vspaceFlush .invalidate rootId args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .vspaceCleanInvalidateData =>
    match cap.target with
    | .object rootId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.vspaceFlush .cleanInvalidate rootId args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .vspaceUnifyInstruction =>
    match cap.target with
    | .object rootId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.vspaceFlush .unify rootId args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .pageCleanData =>
    match cap.target with
    | .object frameId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.pageFlush .clean frameId cap.mapping args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .pageInvalidateData =>
    match cap.target with
    | .object frameId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.pageFlush .invalidate frameId cap.mapping args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .pageCleanInvalidateData =>
    match cap.target with
    | .object frameId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.pageFlush .cleanInvalidate frameId cap.mapping args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .pageUnifyInstruction =>
    match cap.target with
    | .object frameId =>
        match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args => Architecture.pageFlush .unify frameId cap.mapping args.start args.stop st
    | _ => .error (.invalidCapability 0)
  | .pageGetAddress =>
    match cap.target with
    | .object frameId =>
      -- The read rule (`objectReadLabelGate`), ahead of every read of the frame.
      objectReadLabelGate ctx tid frameId (fun st =>
        match Architecture.pageGetAddressOnCore frameId executingCore st with
        | .ok st' => .ok ((), st')
        | .error e => .error e) st
    | _ => .error (.invalidCapability 0)
  -- WS-SX SX77.2: the two object reads, each behind the read of the invoked
  -- object's label rule (the slot query's after its decode).
  | .untypedDescribe =>
    match cap.target with
    | .object utId =>
      objectReadLabelGate ctx tid utId (fun st =>
        match Lifecycle.ObjectQueries.untypedDescribeOnCore utId cap.freeIndexWord executingCore st with
        | .ok st' => .ok ((), st')
        | .error e => .error e) st
    | _ => .error (.invalidCapability 0)
  | .cnodeSlotOccupied =>
    match cap.target with
    | .object cnodeId =>
      objectReadLabelGateAfter ctx tid cnodeId
        (fun _ => match decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
          | .ok _ => true
          | .error _ => false) (fun st =>
        match decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args =>
          match Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore cnodeId args.targetSlot
              executingCore st with
          | .ok st' => .ok ((), st')
          | .error e => .error e) st
    | _ => .error (.invalidCapability 0)
  | .tcbReadRegisters =>
    match cap.target with
    | .object objId =>
      -- WS-SX SX74.1 (PR #1318 review): the label rule, after the decode.
      tcbRegistersLabelGate ctx .tcbReadRegisters xc tid objId
        (fun _ => match decodeReadRegistersArgsBy (msgRegOfFile layout regs) with
          | .ok _ => true
          | .error _ => false) (fun st =>
        match decodeReadRegistersArgsBy (msgRegOfFile layout regs) with
        | .error e => .error e
        | .ok args =>
          match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
          | .error e => .error e
          | .ok vtid =>
            match Lifecycle.TcbRegisters.readRegistersOnCore vtid args executingCore st with
            | .ok st' => .ok ((), st')
            | .error e => .error e) st
    | _ => .error (.invalidCapability 0)
  | .tcbWriteRegisters =>
    match cap.target with
    | .object objId =>
      -- WS-SX SX74.1 (PR #1318 review): the label rule, after the decode.
      tcbRegistersLabelGate ctx .tcbWriteRegisters xc tid objId
        (fun st => match decodeWriteRegistersArgsBy (msgRegOfFile layout regs)
            (Lifecycle.TcbRegisters.messageLengthOf st tid
              (Architecture.RegisterDecode.msgInfoWordLength (readRegWord regs layout.msgInfoReg))) with
          | .ok _ => true
          | .error _ => false) (fun st =>
        match decodeWriteRegistersArgsBy (msgRegOfFile layout regs)
            (Lifecycle.TcbRegisters.messageLengthOf st tid
              (Architecture.RegisterDecode.msgInfoWordLength (readRegWord regs layout.msgInfoReg))) with
        | .error e => .error e
        | .ok args =>
          match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
          | .error e => .error e
          | .ok vtid =>
            match Lifecycle.TcbRegisters.writeRegistersOnCore vtid args executingCore st with
            | .ok st' => .ok ((), st')
            | .error e => .error e) st
    | _ => .error (.invalidCapability 0)
  | .tcbCopyRegisters =>
    match cap.target with
    | .object objId =>
      -- WS-SX SX74.1 (PR #1318 review): the label rule, after the decode.
      tcbRegistersLabelGate ctx .tcbCopyRegisters xc tid objId
        (fun _ => match decodeCopyRegistersArgsBy (msgRegOfFile layout regs) with
          | .ok _ => true
          | .error _ => false)
        (copyRegistersArm xc layout regs tid executingCore objId) st
    | _ => .error (.invalidCapability 0)
  | .schedContextBind =>
    match cap.target with
    | .object scId =>
      -- WS-SX SX8 (D25): the checked dispatch's label rule, ahead of the arm.
      schedContextBindLabelGate ctx xc tid scId (fun st =>
      match resolveSchedContextBindNotificationCode tid (schedContextBindArgsOf st tid xc) st with
      | k + 1 =>
        match validateObjIdArg scId with
        | .error e => .error e
        | .ok vScId => schedContextBindNotification vScId (SeLe4n.ObjId.ofNat k) st
      | 0 =>
      match resolveSchedContextBindThread tid (schedContextBindArgsOf st tid xc) st with
      | .error e => .error e
      | .ok vThreadId =>
          match validateObjIdArg scId with
          | .error e => .error e
          | .ok vScId =>
              SchedContextOps.schedContextBind vScId vThreadId st) st
    | _ => .error (.invalidCapability 0)
  | .schedContextUnbind =>
    match cap.target with
    | .object scId =>
          match validateObjIdArg scId with
          | .error e => .error e
          | .ok vScId =>
              match SchedContextOps.schedContextUnbindAllOnCore vScId
                  executingCore st with
              | .ok (st', _) => .ok ((), st')
              | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .schedContextUnbindObject =>
    match cap.target with
    | .object scId =>
      match resolveSchedContextBindNotificationCode tid (schedContextBindArgsOf st tid xc) st with
      | k + 1 =>
        match validateObjIdArg scId with
        | .error e => .error e
        | .ok vScId => SchedContextOps.schedContextUnbindNotificationObject vScId (SeLe4n.ObjId.ofNat k) st
      | 0 =>
      match resolveSchedContextBindThread tid (schedContextBindArgsOf st tid xc) st with
      | .error e => .error e
      | .ok vThreadId =>
          match validateObjIdArg scId with
          | .error e => .error e
          | .ok vScId =>
              match SchedContextOps.schedContextUnbindThreadObjectOnCore vScId vThreadId.val
                  executingCore st with
              | .ok (st', _) => .ok ((), st')
              | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .schedContextConsumed =>
    match cap.target with
    | .object scId =>
      -- The read-and-write rule (`objectReadWriteLabelGate`), ahead of every
      -- read and write of the context.
      objectReadWriteLabelGate ctx tid scId (fun st =>
          match validateObjIdArg scId with
          | .error e => .error e
          | .ok vScId =>
              match schedContextConsumedOnCore (SeLe4n.SchedContextId.ofObjId vScId.val)
                  executingCore st with
              | .ok st' => .ok ((), st')
              | .error e => .error e) st
    | _ => .error (.invalidCapability 0)
  | .schedContextYieldTo =>
    match cap.target with
    | .object scId =>
      -- The read-and-write rule, ahead of every read and write of the context
      -- and its thread.
      objectReadWriteLabelGate ctx tid scId (fun st =>
          match validateObjIdArg scId with
          | .error e => .error e
          | .ok vScId =>
              match SchedContextOps.schedContextYieldToOnCore
                  (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore st with
              | .ok st' => .ok ((), st')
              | .error e => .error e) st
    | _ => .error (.invalidCapability 0)
  | .irqHandlerAck =>
    match cap.target with
    | .irqHandler line => Architecture.irqHandlerAck line.toNat st
    | _ => .error (.invalidCapability 0)
  | .irqControlGet =>
    match cap.target with
    | .irqControl _ =>
        irqControlGetFromCap tid capAddr (callerExtraCapAddr? st tid xc 0)
          (decodeIrqControlGetArgsBy (msgRegOfFile layout regs)) st
    | _ => .error (.invalidCapability 0)
  | .irqHandlerSetNotification =>
    match cap.target with
    | .irqHandler line =>
        irqHandlerSetNotificationFromCap tid executingCore line.toNat
          (irqHandlerSetNotificationArgsOf st tid xc) st
    | _ => .error (.invalidCapability 0)
  | .irqHandlerClear =>
    match cap.target with
    | .irqHandler line => irqHandlerClear executingCore line.toNat st
    | _ => .error (.invalidCapability 0)
  | .tcbBindNotification =>
    match cap.target with
    | .object tcbObjId =>
      match tcbBindNotificationArgsOf st tid xc with
      | .error e => .error e
      | .ok args =>
          match st.getTcb? tid with
          | some callerTcb =>
            let ntfnGate : SyscallGate := {
              callerId      := tid
              cspaceRootCap := callerTcb.cspaceRootCap
              capAddr       := args.notificationCPtr
              requiredRight := some .read
            }
            match resolveBindNotificationCap ntfnGate st with
            | .error e => .error e
            | .ok notifId => bindNotificationChecked ctx notifId (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) st
          | none => .error .objectNotFound
    | _ => .error (.invalidCapability 0)
  | .tcbUnbindNotification =>
    match cap.target with
    | .object tcbObjId =>
        match unbindNotification (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) st with
        | .error e => .error e
        | .ok ((), st') => .ok ((), st')
    | _ => .error (.invalidCapability 0)
  | .tcbSuspend =>
    match cap.target with
    | .object objId =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error e
        | .ok vtid =>
            match Lifecycle.Suspend.suspendThreadOnCore st vtid
                executingCore with
            | .ok (st', _) => .ok ((), st')
            | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .tcbResume =>
    match cap.target with
    | .object objId =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error e
        | .ok vtid =>
            match Lifecycle.Suspend.restartThreadOnCore st vtid executingCore with
            | .ok (st', _) => .ok ((), st')
            | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .tcbSetPriority =>
    match cap.target with
    | .object objId =>
      match decodeSetPriorityArgsBy (msgRegOfFile layout regs) with
      | .error e => .error e
      | .ok args =>
        match resolvePriorityAuthority st tid (callerExtraCapAddr? st tid xc 0) with
        | .error e => .error e
        | .ok vCallerTid =>
            match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
            | .error e => .error e
            | .ok vTargetTid =>
                match SchedContext.PriorityManagement.setPriorityOnCore st
                    vCallerTid vTargetTid
                    (Priority.ofNat args.newPriority) executingCore with
                | .ok (st', _) => .ok ((), st')
                | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .tcbSetMCPriority =>
    match cap.target with
    | .object objId =>
      match decodeSetMCPriorityArgsBy (msgRegOfFile layout regs) with
      | .error e => .error e
      | .ok args =>
        match resolvePriorityAuthority st tid (callerExtraCapAddr? st tid xc 0) with
        | .error e => .error e
        | .ok vCallerTid =>
            match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
            | .error e => .error e
            | .ok vTargetTid =>
                match SchedContext.PriorityManagement.setMCPriorityOnCore st
                    vCallerTid vTargetTid
                    (Priority.ofNat args.newMCP) executingCore with
                | .ok (st', _) => .ok ((), st')
                | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .tcbSetIPCBuffer =>
    match cap.target with
    | .object objId =>
      match decodeSetIPCBufferArgsBy (msgRegOfFile layout regs) with
      | .error e => .error e
      | .ok args =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error e
        | .ok vtid =>
            match Architecture.IpcBufferValidation.setIPCBufferOp executingCore st vtid tid
                (callerExtraCapAddr? st tid xc 0) args.bufferAddr with
            | .ok st' => .ok ((), st')
            | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .tcbSetAffinity =>
    match cap.target with
    | .object objId =>
      match decodeSetAffinityArgsBy (msgRegOfFile layout regs) with
      | .error e => .error e
      | .ok args =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error e
        | .ok vtid =>
            match decodeAffinity args.affinityRaw with
            | .error e => .error e
            | .ok affinity =>
                match setThreadCpuAffinityOnCore st vtid affinity
                        executingCore with
                | .ok (st', _) => .ok ((), st')
                | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .tcbSetSpace =>
    match cap.target with
    | .object objId =>
      match decodeSetSpaceArgsBy (msgRegOfFile layout regs) with
      | .error e => .error e
      | .ok args =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error e
        | .ok vtid =>
            match resolveSetSpace tid xc args st with
            | .error e => .error e
            | .ok (cnSrc, vrSrc, fhSrc) =>
                match copyThreadSpacesZombie executingCore st vtid cnSrc vrSrc args.cspaceRootData fhSrc with
                | .ok st' => .ok ((), st')
                | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .tcbSetTimeoutEndpoint =>
    match cap.target with
    | .object objId =>
      match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | .error e => .error e
      | .ok vtid =>
          match resolveSetTimeoutEndpoint tid xc st with
          | .error e => .error e
          | .ok thSrc =>
              match setTimeoutEndpoint executingCore st vtid thSrc with
              | .ok st' => .ok ((), st')
              | .error e => .error e
    | _ => .error (.invalidCapability 0)
  | .pageTableMap =>
    match cap.target with
    | .object objId =>
      match decodePageTableMapArgsBy (msgRegOfFile layout regs) with
      | .error e => .error e
      | .ok args =>
        match callerExtraCapAddr? st tid xc 0 with
        | none => .error .truncatedMessage
        | some rootCPtr =>
          match resolveCallerCapObject tid rootCPtr (some .write) st with
          | .error e => .error (e.forArgumentCap Architecture.pageTableMapRootCapNumber)
          | .ok (_, rootId) => Architecture.pageTableMap objId rootId args.vaddr st
    | _ => .error (.invalidCapability 0)
  | .pageTableUnmap =>
    match cap.target with
    | .object objId => Architecture.pageTableUnmap objId st
    | _ => .error (.invalidCapability 0)
  | .asidPoolAssign =>
    match cap.target with
    | .asidPool pool =>
      -- WS-SX SX53.2 part 3 (D89): the checked dispatch's label rule, ahead of
      -- the arm.
      asidPoolAssignLabelGate ctx xc tid pool
        (fun st => asidPoolAssignFromCap tid pool (callerExtraCapAddr? st tid xc 0) st) st
    | _ => .error (.invalidCapability 0)
  | .asidControlMakePool =>
    match cap.target with
    | .asidControl _ =>
        asidControlMakePoolFromCap tid (callerExtraCapAddr? st tid xc 0)
          (callerExtraCapAddr? st tid xc 1)
          (decodeAsidControlMakePoolArgsBy (msgRegOfFile layout regs)) st
    | _ => .error (.invalidCapability 0)
  | _ => .error .illegalState

/-- What routing an invocation rests on: it is inert, records no
declassification, and is not the yield. -/
theorem routedInvocation_classic (sid : OperationId) (h : routedInvocation sid = true) :
    contentFlowClass sid = .inert ∧ operationRecordsDeclassification sid = false ∧
      sid ≠ .yield := by
  cases sid <;> simp only [routedInvocation, Bool.false_eq_true] at h <;>
    exact ⟨rfl, rfl, fun h => OperationId.noConfusion h⟩

/-- A routed invocation looks up every extra capability its message names. -/
theorem operationExtraCapCount_of_routedInvocation {sid : OperationId}
    (h : routedInvocation sid = true) (n : Nat) : operationExtraCapCount sid n = n := by
  cases sid <;> simp_all [routedInvocation, operationExtraCapCount, operationReceivesOnCap]

/-- A routed invocation's taint step leaves the state as its arm left it. -/
theorem applySyscallTaintAfter_routed (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : routedInvocation decoded.operation = true)
    (preEpoch : Nat) (preLength : Nat) (preTaint : TaintMap)
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength preTaint post =
      post := by
  obtain ⟨hC, hR, -⟩ := routedInvocation_classic _ h
  simp only [applySyscallTaintAfter, syscallTaintPlan, hC, hR, Bool.false_eq_true,
    ↓reduceIte, applyOrigination, applyTaintStep, List.foldl,
    List.filter]

/-- `dispatchWithCapChecked` at a routed invocation whose message registers are
the layout's, read from the file, is `dispatchInvocationBy` reading the file. -/
theorem dispatchWithCapChecked_eq_invocationBy (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (cap : Capability) (st : SystemState) (h : routedInvocation decoded.operation = true)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs (layout.msgRegs.map (readReg regs)) 4)
    (hLen : truncationMinimum decoded.operation ≤ decoded.msgInfo.length)
    (hInfo : decoded.operation = .tcbWriteRegisters →
      decoded.msgInfo.length = Architecture.RegisterDecode.msgInfoWordLength
        (readRegWord regs layout.msgInfoReg)) :
    dispatchWithCapChecked ctx decoded tid executingCore gate cap st =
      dispatchInvocationBy ctx decoded.operation decoded.capAddr decoded.msgInfo.extraCaps
        layout regs tid executingCore cap st := by
  have hRdR := decodeReadRegistersArgs_eq_by layout regs decoded hRegs
  -- Over every state: the write arm decodes under the label gate's binder.
  have hWrR : ∀ s : SystemState, decoded.operation = .tcbWriteRegisters →
      decodeWriteRegistersArgs decoded
        (Lifecycle.TcbRegisters.messageLengthOf s tid decoded.msgInfo.length) =
      decodeWriteRegistersArgsBy (msgRegOfFile layout regs)
        (Lifecycle.TcbRegisters.messageLengthOf s tid
          (Architecture.RegisterDecode.msgInfoWordLength (readRegWord regs layout.msgInfoReg))) := by
    intro s hW
    rw [← hInfo hW]
    exact decodeWriteRegistersArgs_eq_by layout regs decoded _ hRegs (hW ▸ hLen)
  have hCpR := decodeCopyRegistersArgs_eq_by layout regs decoded hRegs
  have hMove := decodeCSpaceMoveArgs_eq_by layout regs decoded hRegs
  have hReply := decodeMintReplyCapArgs_eq_by layout regs decoded hRegs
  have hDelete := decodeCSpaceDeleteArgs_eq_by layout regs decoded hRegs
  have hMap := decodePageMapArgs_eq_by layout regs decoded hRegs
  have hUnify := decodeCacheFlushArgs_eq_by layout regs decoded hRegs
  have hPrio := decodeSetPriorityArgs_eq_by layout regs decoded hRegs
  have hMcp := decodeSetMCPriorityArgs_eq_by layout regs decoded hRegs
  have hIpcBuf := decodeSetIPCBufferArgs_eq_by layout regs decoded hRegs
  have hAff := decodeSetAffinityArgs_eq_by layout regs decoded hRegs
  have hSpace := decodeSetSpaceArgs_eq_by layout regs decoded hRegs
  have hPt := decodePageTableMapArgs_eq_by layout regs decoded hRegs
  have hIrqGet := decodeIrqControlGetArgs_eq_by layout regs decoded hRegs
  have hMakePool := decodeAsidControlMakePoolArgs_eq_by layout regs decoded hRegs
  rcases decoded with ⟨capAddr, msgInfo, sid, msgRegs, inlineCount, overflowCount⟩
  simp only [truncationMinimum] at *
  cases sid <;> simp only [routedInvocation, Bool.false_eq_true] at h <;>
    simp only at hLen <;>
    cases hTgt : cap.target <;>
    simp only [dispatchWithCapChecked, dispatchCapabilityOnly, dispatchInvocationBy, hTgt, hLen,
      hMove, hReply, hDelete, hMap, hUnify,
      hPrio, hMcp, hIpcBuf, hAff,
      hSpace, hPt, hIrqGet, hMakePool, hRdR, hWrR, hCpR,
      dispatchCapabilityOnlyChecked, tcbBindNotificationArm, tcbRegistersArgsOk_eq]
  all_goals first | rfl | (split <;> rfl)

/-- WS-ZA ZA5.2: answering an admitted resume's pending fault keeps it admitted:
the write reads back (its slot is found in place), and it clears the fault and
leaves the thread state. -/
theorem resumeAdmitted_retirePendingFault {st : SystemState}
    {tid : SeLe4n.ThreadId} (h : Lifecycle.Suspend.resumeAdmitted st tid = true) :
    Lifecycle.Suspend.resumeAdmitted (retirePendingFaultForResume st tid) tid = true := by
  unfold Lifecycle.Suspend.resumeAdmitted at h
  cases hT : st.getTcb? tid with
  | none => rw [hT] at h; cases h
  | some tcb =>
    rw [hT] at h
    cases hF : tcb.pendingFault with
    | none =>
      have hE : retirePendingFaultForResume st tid = st := by
        simp only [retirePendingFaultForResume, hT, hF]
      rw [hE]; unfold Lifecycle.Suspend.resumeAdmitted; rw [hT]; exact h
    | some tf =>
      have hIF : tcb.faultWords.isFault = true := by
        rw [← TCB.pendingFault_isSome, hF]; rfl
      simp only [hIF, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      have hClear : ∀ t : TCB, (t.setPendingFault none).faultWords.isFault = false :=
        fun _ => rfl
      unfold Lifecycle.Suspend.resumeAdmitted
      cases hR : st.machine.residentOnSomeCore tid
      · simp only [retirePendingFaultForResume, hT, hF, hR, Bool.false_eq_true, ite_false,
          applyFaultRestart]
        rw [updateTcb_getTcb?_self_of_findsKey _ hT h.2]
        simp only [TCB.withRestartFrame_threadState, hClear, Bool.not_false, Bool.true_or,
          Bool.and_true]
        exact h.1
      · simp only [retirePendingFaultForResume, hT, hF, hR, ite_true, discardPendingFault]
        rw [updateTcb_getTcb?_self_of_findsKey _ hT h.2]
        simp only [hClear, Bool.not_false, Bool.true_or, Bool.and_true]
        exact h.1

/-- A thread the store holds is found where it lies. -/
theorem findsKey_of_getTcb? {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (h : st.getTcb? tid = some t) : st.objects.findsKey tid.toObjId = true :=
  ObjectStore.findsKey_of_getElem? ((SystemState.getTcb?_eq_some_iff st tid t).1 h)

/-- A thread that is `Inactive` is admitted to the resume. -/
theorem resumeAdmitted_of_inactive {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hT : st.getTcb? tid = some t) (hI : t.threadState = .Inactive) :
    Lifecycle.Suspend.resumeAdmitted st tid = true := by
  unfold Lifecycle.Suspend.resumeAdmitted
  simp [hT, hI, findsKey_of_getTcb? hT]

/-- A resume refused by its check is refused by the resume. -/
theorem resumeThreadOnCore_error_of_not_admitted {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : Concurrency.CoreId}
    (h : Lifecycle.Suspend.resumeAdmitted st vtid.val = false) :
    ∃ e, Lifecycle.Suspend.resumeThreadOnCore st vtid executingCore = .error e := by
  unfold Lifecycle.Suspend.resumeAdmitted at h
  unfold Lifecycle.Suspend.resumeThreadOnCore
  dsimp only
  cases hT : st.getTcb? vtid.val with
  | none => exact ⟨_, rfl⟩
  | some t =>
    rw [hT] at h
    simp only [findsKey_of_getTcb? hT, Bool.or_true, Bool.and_true, Bool.not_eq_false'] at h
    simp only [h, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- **seL4's `restart`, as compiled**: the thread record read once for its
state; an `Inactive` thread's fault retired and the thread resumed; a blocked
thread's IPC cancelled (`restartCancel`), its fault retired, and the thread
resumed when the cancel left it to resume; any other thread left as it is.
Every check is read before the write it guards, on the state that write is
handed, so no state is kept beside the writes. -/
def restartPerform (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : Concurrency.CoreId) : SystemState :=
  match st.getTcb? vtid.val with
  | none => st
  | some tcb =>
    if tcb.threadState == .Inactive then
      Lifecycle.Suspend.resumePerform (retirePendingFaultForResume st vtid.val) vtid.val
        executingCore
    else if tcb.ipcState != .ready then
      let st1 := retirePendingFaultForResume (Lifecycle.Suspend.restartCancelWrites st vtid) vtid.val
      if Lifecycle.Suspend.resumeAdmitted st1 vtid.val then
        Lifecycle.Suspend.resumePerform st1 vtid.val executingCore
      else st1
    else st

/-- **The restart of a thread commits as `restartPerform`**: once the target is
a thread (`suspendAdmitted`), every arm of the restart succeeds, and its state
is `restartPerform`'s. -/
theorem restartThreadOnCore_of_admitted (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : Concurrency.CoreId) (h : Lifecycle.Suspend.suspendAdmitted st vtid.val = true) :
    ∃ sgi, Lifecycle.Suspend.restartThreadOnCore st vtid executingCore =
      .ok (restartPerform st vtid executingCore, sgi) := by
  unfold Lifecycle.Suspend.suspendAdmitted at h
  cases hT : st.getTcb? vtid.val with
  | none => rw [hT] at h; cases h
  | some tcb =>
    unfold Lifecycle.Suspend.restartThreadOnCore restartPerform
    simp only [hT]
    by_cases hI : (tcb.threadState == .Inactive) = true
    · simp only [hI, ↓reduceIte]
      exact Lifecycle.Suspend.resumeThreadOnCore_of_admitted _ _ executingCore
        (resumeAdmitted_retirePendingFault
          (resumeAdmitted_of_inactive hT (by simpa using hI)))
    · simp only [hI, Bool.false_eq_true, ↓reduceIte]
      by_cases hB : (tcb.ipcState != .ready) = true
      · simp only [hB, ↓reduceIte, Lifecycle.Suspend.restartCancelWrites_eq hT]
        cases hA : Lifecycle.Suspend.resumeAdmitted
            (retirePendingFaultForResume (Lifecycle.Suspend.restartCancel st vtid tcb) vtid.val)
            vtid.val with
        | true =>
          obtain ⟨sgi, hR⟩ := Lifecycle.Suspend.resumeThreadOnCore_of_admitted _ _ executingCore hA
          exact ⟨sgi, by simp only [hR, ↓reduceIte]⟩
        | false =>
          obtain ⟨e, hR⟩ := resumeThreadOnCore_error_of_not_admitted (executingCore := executingCore) hA
          exact ⟨none, by simp only [hR, Bool.false_eq_true, ↓reduceIte]⟩
      · simp only [hB, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, rfl⟩

/-- **A restart of no thread is refused** with `invalidArgument`. -/
theorem restartThreadOnCore_of_refused (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : Concurrency.CoreId) (h : Lifecycle.Suspend.suspendAdmitted st vtid.val = false) :
    Lifecycle.Suspend.restartThreadOnCore st vtid executingCore = .error (.invalidArgument 0) := by
  unfold Lifecycle.Suspend.suspendAdmitted at h
  unfold Lifecycle.Suspend.restartThreadOnCore
  cases hT : st.getTcb? vtid.val with
  | none => rfl
  | some _ => rw [hT] at h; cases h

/-! ## The register operations, checks before writes (WS-SX SX74.1) -/

namespace TcbRegistersChecked

open Lifecycle.TcbRegisters

/-- seL4's `suspend` as an option, once the thread is a thread: the admitted
suspend's writes (`suspendThreadOnCore_of_admitted`). -/
theorem suspendIf_eq_perform {st : SystemState} {vtid : SeLe4n.ValidThreadId}
    (b : Bool) (c : Concurrency.CoreId) (h : (st.getTcb? vtid.val).isSome = true) :
    suspendIf b st vtid c = if b then Lifecycle.Suspend.suspendPerform st vtid c else st := by
  unfold suspendIf
  cases b
  · rfl
  obtain ⟨sgi, hS⟩ := Lifecycle.Suspend.suspendThreadOnCore_of_admitted st vtid c h
  simp only [hS, ↓reduceIte]

/-- seL4's `restart` as an option is `restartPerform`'s writes on every state:
a target that is no thread is refused and left, as `restartPerform` leaves it. -/
theorem restartIf_eq_perform (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : Concurrency.CoreId) :
    restartIf b st vtid c = if b then restartPerform st vtid c else st := by
  unfold restartIf
  cases b
  · rfl
  simp only [↓reduceIte]
  cases hA : Lifecycle.Suspend.suspendAdmitted st vtid.val with
  | true =>
    obtain ⟨sgi, hR⟩ := restartThreadOnCore_of_admitted st vtid c hA
    rw [hR]
  | false =>
    rw [restartThreadOnCore_of_refused st vtid c hA]
    unfold Lifecycle.Suspend.suspendAdmitted at hA
    unfold restartPerform
    cases hT : st.getTcb? vtid.val with
    | none => rfl
    | some _ => rw [hT] at hA; cases hA

/-- The core's current thread, read off its code. -/
theorem currentOnCore_of_code {st : SystemState} {c : Concurrency.CoreId}
    (h : (st.scheduler.currentCode.get c != 0) = true) :
    st.scheduler.currentOnCore c = some ⟨st.scheduler.currentCode.get c⟩ := by
  unfold SchedulerState.currentOnCore SeLe4n.ThreadId.ofLinkCode
  rw [ite_eq_right (by simpa using h)]

theorem currentOnCore_none_of_code {st : SystemState} {c : Concurrency.CoreId}
    (h : (st.scheduler.currentCode.get c != 0) = false) :
    st.scheduler.currentOnCore c = none := by
  unfold SchedulerState.currentOnCore SeLe4n.ThreadId.ofLinkCode
  rw [ite_eq_left (by simpa using h)]

/-- **A register read or write of `vtid` is admitted** when the core has a
caller, the target is a thread other than the caller, and no other core holds
it; read off the core's thread code, so nothing is built. -/
@[inline] def readWriteAdmitted (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : Concurrency.CoreId) : Bool :=
  let cc := st.scheduler.currentCode.get c
  cc != 0 && (st.getTcb? vtid.val).isSome && vtid.val.word != cc &&
    !heldElsewhere st c vtid.val

/-- What a refused read or write answers: `.invalidCapability 0` for a target
that is no thread on a core with a caller, `.illegalState` otherwise. -/
@[inline] def readWriteRefusal (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : Concurrency.CoreId) : KernelError :=
  if st.scheduler.currentCode.get c != 0 && !(st.getTcb? vtid.val).isSome then
    .invalidCapability 0
  else .illegalState

/-- **The admitted `ReadRegisters`**: the optional suspend, then the reply
from the target's saved context.  Inline, as the write's and the copy's are, so
the arm passes the decoded fields and builds no argument record. -/
@[inline] def readRegistersPerform (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.ReadRegistersArgs) (c : Concurrency.CoreId) :
    SystemState :=
  let caller : SeLe4n.ThreadId := ⟨st.scheduler.currentCode.get c⟩
  let st1 := if args.suspendSource then Lifecycle.Suspend.suspendPerform st vtid c else st
  readRegistersReply st1 caller (contextOf st1 vtid.val) args.count.toNat

/-- **The admitted `WriteRegisters`**: the target's registers written from
the caller's message, then the optional restart. -/
@[inline] def writeRegistersPerform (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.WriteRegistersArgs) (c : Concurrency.CoreId) :
    SystemState :=
  let caller : SeLe4n.ThreadId := ⟨st.scheduler.currentCode.get c⟩
  let st1 := writeMessageRegisters st caller vtid.val args.count.toNat
  if args.resumeTarget then restartPerform st1 vtid c else st1

theorem readWrite_checks_of_admitted {st : SystemState} {vtid : SeLe4n.ValidThreadId}
    {c : Concurrency.CoreId} (h : readWriteAdmitted st vtid c = true) :
    st.scheduler.currentOnCore c = some ⟨st.scheduler.currentCode.get c⟩ ∧
      (st.getTcb? vtid.val).isSome = true ∧ vtid.val ≠ ⟨st.scheduler.currentCode.get c⟩ ∧
      heldElsewhere st c vtid.val = false := by
  unfold readWriteAdmitted at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hC, hT⟩, hN⟩, hH⟩ := h
  refine ⟨currentOnCore_of_code hC, hT, ?_, hH⟩
  intro e
  rw [e] at hN
  simp at hN

theorem readRegistersOnCore_of_admitted (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.ReadRegistersArgs) (c : Concurrency.CoreId)
    (h : readWriteAdmitted st vtid c = true) :
    readRegistersOnCore vtid args c st = .ok (readRegistersPerform st vtid args c) := by
  obtain ⟨hC, hT, hN, hH⟩ := readWrite_checks_of_admitted h
  unfold readRegistersOnCore readRegistersPerform
  rw [hC]
  dsimp only
  cases hG : st.getTcb? vtid.val with
  | none => rw [hG] at hT; cases hT
  | some t =>
    dsimp only
    rw [ite_eq_right hN, hH, suspendIf_eq_perform _ _ hT]
    rfl

theorem readRegistersOnCore_of_refused (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.ReadRegistersArgs) (c : Concurrency.CoreId)
    (h : readWriteAdmitted st vtid c = false) :
    readRegistersOnCore vtid args c st = .error (readWriteRefusal st vtid c) := by
  unfold readRegistersOnCore readWriteRefusal
  unfold readWriteAdmitted at h
  cases hC : (st.scheduler.currentCode.get c != 0)
  · rw [currentOnCore_none_of_code hC]; rfl
  rw [currentOnCore_of_code hC]
  dsimp only
  cases hG : st.getTcb? vtid.val with
  | none => simp
  | some t =>
    simp only [hC, hG, Option.isSome_some, Bool.true_and, Bool.and_eq_false_iff,
      Bool.not_eq_false', bne_eq_false_iff_eq] at h
    simp only [Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rcases h with hE | hH
    · have : vtid.val = ⟨st.scheduler.currentCode.get c⟩ := by
        cases hv : vtid.val; rw [hv] at hE; simp only at hE; rw [hE]
      rw [ite_eq_left this]
    · by_cases hE : vtid.val = ⟨st.scheduler.currentCode.get c⟩
      · rw [ite_eq_left hE]
      · rw [ite_eq_right hE, ite_eq_left hH]

theorem writeRegistersOnCore_of_admitted (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.WriteRegistersArgs) (c : Concurrency.CoreId)
    (h : readWriteAdmitted st vtid c = true) :
    writeRegistersOnCore vtid args c st = .ok (writeRegistersPerform st vtid args c) := by
  obtain ⟨hC, hT, hN, hH⟩ := readWrite_checks_of_admitted h
  unfold writeRegistersOnCore writeRegistersPerform
  rw [hC]
  dsimp only
  cases hG : st.getTcb? vtid.val with
  | none => rw [hG] at hT; cases hT
  | some t =>
    dsimp only
    rw [ite_eq_right hN, hH, restartIf_eq_perform, writeMessageRegisters_eq]
    rfl

theorem writeRegistersOnCore_of_refused (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.WriteRegistersArgs) (c : Concurrency.CoreId)
    (h : readWriteAdmitted st vtid c = false) :
    writeRegistersOnCore vtid args c st = .error (readWriteRefusal st vtid c) := by
  unfold writeRegistersOnCore readWriteRefusal
  unfold readWriteAdmitted at h
  cases hC : (st.scheduler.currentCode.get c != 0)
  · rw [currentOnCore_none_of_code hC]; rfl
  rw [currentOnCore_of_code hC]
  dsimp only
  cases hG : st.getTcb? vtid.val with
  | none => simp
  | some t =>
    simp only [hC, hG, Option.isSome_some, Bool.true_and, Bool.and_eq_false_iff,
      Bool.not_eq_false', bne_eq_false_iff_eq] at h
    simp only [Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rcases h with hE | hH
    · have : vtid.val = ⟨st.scheduler.currentCode.get c⟩ := by
        cases hv : vtid.val; rw [hv] at hE; simp only at hE; rw [hE]
      rw [ite_eq_left this]
    · by_cases hE : vtid.val = ⟨st.scheduler.currentCode.get c⟩
      · rw [ite_eq_left hE]
      · rw [ite_eq_right hE, ite_eq_left hH]

/-- **A register copy is admitted** when the core has a caller, both threads
are threads, and no other core holds either. -/
@[inline] def copyAdmitted (st : SystemState) (dest src : SeLe4n.ValidThreadId)
    (c : Concurrency.CoreId) : Bool :=
  st.scheduler.currentCode.get c != 0 && (st.getTcb? dest.val).isSome &&
    (st.getTcb? src.val).isSome && !heldElsewhere st c src.val && !heldElsewhere st c dest.val

/-- What a refused copy answers, in its checks' order. -/
@[inline] def copyRefusal (st : SystemState) (dest src : SeLe4n.ValidThreadId)
    (c : Concurrency.CoreId) : KernelError :=
  if st.scheduler.currentCode.get c == 0 then .illegalState
  else if !(st.getTcb? dest.val).isSome then .invalidCapability 0
  else if !(st.getTcb? src.val).isSome then .invalidCapability 1
  else .illegalState

/-- **The admitted `CopyRegisters`**: the optional suspend of the source and
restart of the target, the copy (into the core's bank too while the target runs
there), and the caller's core flagged when it is the target. -/
@[inline] def copyRegistersPerform (st : SystemState) (dest src : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.CopyRegistersArgs) (c : Concurrency.CoreId) :
    SystemState :=
  let cc := st.scheduler.currentCode.get c
  let st1 := if args.suspendSource then Lifecycle.Suspend.suspendPerform st src c else st
  let st2 := if args.resumeTarget then restartPerform st1 dest c else st1
  let st3 := copyContext
    (writeRunningBankCopied st2 c dest.val (contextOf st2 src.val) args.transferFrame
      args.transferInteger) src.val dest.val args.transferFrame args.transferInteger
  if dest.val.word = cc then st3.markReschedulePendingOnCore c else st3

theorem copyRegistersOnCore_of_admitted (st : SystemState) (dest src : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.CopyRegistersArgs) (c : Concurrency.CoreId)
    (h : copyAdmitted st dest src c = true) :
    copyRegistersOnCore dest src args c st = .ok (copyRegistersPerform st dest src args c) := by
  unfold copyAdmitted at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hC, hD⟩, hS⟩, hHs⟩, hHd⟩ := h
  unfold copyRegistersOnCore copyRegistersPerform
  rw [currentOnCore_of_code hC]
  dsimp only
  cases hGd : st.getTcb? dest.val with
  | none => rw [hGd] at hD; cases hD
  | some td =>
  cases hGs : st.getTcb? src.val with
  | none => rw [hGs] at hS; cases hS
  | some ts =>
  dsimp only
  rw [hHs, hHd, Bool.or_false, ite_eq_right (by simp), suspendIf_eq_perform _ _ hS,
    restartIf_eq_perform, writeRunningBankCopied_eq, copyContext_eq, contextOf_writeRunningBank]
  have hW : (dest.val = ⟨st.scheduler.currentCode.get c⟩) ↔
      dest.val.word = st.scheduler.currentCode.get c := by
    cases dest.val; simp
  by_cases hE : dest.val.word = st.scheduler.currentCode.get c
  · rw [ite_eq_left (hW.mpr hE), ite_eq_left hE]
  · rw [ite_eq_right (fun e => hE (hW.mp e)), ite_eq_right hE]

theorem copyRegistersOnCore_of_refused (st : SystemState) (dest src : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.CopyRegistersArgs) (c : Concurrency.CoreId)
    (h : copyAdmitted st dest src c = false) :
    copyRegistersOnCore dest src args c st = .error (copyRefusal st dest src c) := by
  unfold copyRegistersOnCore copyRefusal
  unfold copyAdmitted at h
  cases hC : (st.scheduler.currentCode.get c != 0)
  · rw [currentOnCore_none_of_code hC]
    simp only [bne_eq_false_iff_eq] at hC
    simp [hC]
  rw [currentOnCore_of_code hC]
  have hC' : (st.scheduler.currentCode.get c == 0) = false := by simpa using hC
  dsimp only
  cases hGd : st.getTcb? dest.val with
  | none => simp [hC']
  | some td =>
  cases hGs : st.getTcb? src.val with
  | none => simp [hC']
  | some ts =>
  simp only [hC, hGd, hGs, Option.isSome_some, Bool.true_and, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at h
  simp only [hC', Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (by rcases h with h | h <;> simp [h])]

end TcbRegistersChecked

/-- WS-SX SX74.1: **the copy's arm, refusal-carrying** — the decode, the
source read as extra capability 0 and resolved in continuation form, so neither
an `Option` nor a capability pair is built, then the checks read before any
write (`TcbRegistersChecked`).  The checked dispatch runs it behind the label
rule (`tcbRegistersLabelGate`). -/
@[inline] def copyRegistersArmR (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (objId : SeLe4n.ObjId) :
    RefusalCarrying Unit :=
  fun st =>
      match decodeCopyRegistersArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun srcCPtr =>
        resolveCallerCapObjectK tid srcCPtr (some .read) st
          (KernelError.argumentCapRefusal 1 (fun e => .error (e, st)))
          (fun _ srcId =>
            match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
            | .error e => .error (e, st)
            | .ok dest =>
              match validateThreadIdArg (⟨srcId.word⟩ : ThreadId) with
              | .error _ => .error (.invalidCapability 1, st)
              | .ok src =>
                RefusalCarrying.ofCheckedExact (TcbRegistersChecked.copyAdmitted st dest src executingCore)
                  (fun st => TcbRegistersChecked.copyRegistersPerform st dest src args executingCore)
                  (fun st => TcbRegistersChecked.copyRefusal st dest src executingCore) st)

set_option maxHeartbeats 800000 in
/-- WS-ZA ZA5.2: `dispatchInvocationBy`, refusal-carrying, with each arm whose
write has been split into its checks and its in-slot write
(`RefusalCarrying.ofCheckedExact`, `RefusalCarrying.ofCheckedRefusing`) reading
the checks first and handing the state to the write alone.  An arm whose checks refuse, and every arm not yet split, is
`ofKernel` of `dispatchInvocationBy`, whose refusal precedes any write
(`dispatchInvocationByR_agrees`).  Where that arm of `dispatchInvocationBy` hands
an operation's refusal on as a refusal of another type, the refused path runs
the operation itself (`RefusalCarrying.ofCheckedThen`), so the operation's
refusal is read where it is, never rebuilt. -/
@[inline] def dispatchInvocationByR (ctx : LabelingContext) (sid : OperationId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
  match sid with
  | .tcbSetPriority =>
    match cap.target with
    | .object objId =>
      match decodeSetPriorityArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        -- WS-SX SX6.4 (D11): the authority is the thread capability the caller
        -- names as extra capability 0, read and resolved in continuation form.
        callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun cptr =>
          match st.getTcb? tid with
          | none => .error (.objectNotFound, st)
          | some callerTcb =>
            lookupSlotK callerTcb cptr st
              (fun t a b c => .error (.lookupRefused t a b c, st))
              fun cnode slot =>
                match priorityAuthorityAt st cnode slot with
                | .error e => .error (e, st)
                | .ok vCallerTid =>
                  match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
                  | .error e => .error (e, st)
                  | .ok vTargetTid =>
                    RefusalCarrying.ofCheckedExact
                      (SchedContext.PriorityManagement.setPriorityAdmitted st vCallerTid vTargetTid
                        (Priority.ofNat args.newPriority) executingCore)
                      (fun st => SchedContext.PriorityManagement.setPriorityPerform st vTargetTid.val
                        (Priority.ofNat args.newPriority) executingCore)
                      (fun st => SchedContext.PriorityManagement.priorityRefusal st vCallerTid
                        (Priority.ofNat args.newPriority)) st
    | _ => .error (.invalidCapability 0, st)
  | .tcbSetMCPriority =>
    match cap.target with
    | .object objId =>
      match decodeSetMCPriorityArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        -- WS-SX SX6.4 (D11): the authority is the thread capability the caller
        -- names as extra capability 0, read and resolved in continuation form.
        callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun cptr =>
          match st.getTcb? tid with
          | none => .error (.objectNotFound, st)
          | some callerTcb =>
            lookupSlotK callerTcb cptr st
              (fun t a b c => .error (.lookupRefused t a b c, st))
              fun cnode slot =>
                match priorityAuthorityAt st cnode slot with
                | .error e => .error (e, st)
                | .ok vCallerTid =>
                  match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
                  | .error e => .error (e, st)
                  | .ok vTargetTid =>
                    RefusalCarrying.ofCheckedExact
                      (SchedContext.PriorityManagement.setMCPriorityAdmitted st vCallerTid vTargetTid
                        (Priority.ofNat args.newMCP))
                      (fun st => SchedContext.PriorityManagement.setMCPriorityPerform st
                        vTargetTid.val (Priority.ofNat args.newMCP) executingCore)
                      (fun st => SchedContext.PriorityManagement.priorityRefusal st vCallerTid
                        (Priority.ofNat args.newMCP)) st
    | _ => .error (.invalidCapability 0, st)
  | .tcbSetIPCBuffer =>
    match cap.target with
    | .object objId =>
      match decodeSetIPCBufferArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error (e, st)
        | .ok vtid =>
          -- WS-SX SX6.6: the frame capability is extra capability 0, read and
          -- resolved in continuation form, so no `Option` or slot record is built.
          callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun cptr =>
            match st.getTcb? tid with
            | none => .error (.objectNotFound, st)
            | some callerTcb =>
              lookupSlotK callerTcb cptr st
                (fun t a b c => .error (.lookupRefused t a b c, st))
                fun cnode slot =>
                  RefusalCarrying.ofCheckedExact
                    (Architecture.IpcBufferValidation.setIPCBufferAdmitted st vtid cnode slot
                      args.bufferAddr)
                    (fun st => Architecture.IpcBufferValidation.setIPCBufferPerform executingCore st
                      vtid.val cnode slot args.bufferAddr)
                    (fun st => Architecture.IpcBufferValidation.setIPCBufferRefusal st vtid
                      cnode slot args.bufferAddr) st
    | _ => .error (.invalidCapability 0, st)
  | .tcbSetAffinity =>
    match cap.target with
    | .object objId =>
      match decodeSetAffinityArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error (e, st)
        | .ok vtid =>
          decodeAffinityK args.affinityRaw
            (fun affinity =>
              RefusalCarrying.ofCheckedExact (setAffinityAdmitted st vtid.val affinity)
                (fun st => setAffinityPerform st vtid.val affinity)
                (fun st => setAffinityRefusalAt st vtid.val affinity) st)
            (fun e => .error (e, st))
    | _ => .error (.invalidCapability 0, st)
  | .tcbSuspend =>
    match cap.target with
    | .object objId =>
      match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | .error e => .error (e, st)
      | .ok vtid =>
        RefusalCarrying.ofCheckedExact (Lifecycle.Suspend.suspendAdmitted st vtid.val)
          (fun st => Lifecycle.Suspend.suspendPerform st vtid executingCore)
          (fun _ => .invalidArgument 0) st
    | _ => .error (.invalidCapability 0, st)
  | .tcbResume =>
    match cap.target with
    | .object objId =>
      match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | .error e => .error (e, st)
      | .ok vtid =>
        -- seL4's `restart`: refused only when the target is no thread
        -- (`restartThreadOnCore_of_refused`); otherwise every arm commits as
        -- `restartPerform` (`restartThreadOnCore_of_admitted`).
        RefusalCarrying.ofCheckedExact (Lifecycle.Suspend.suspendAdmitted st vtid.val)
          (fun st => restartPerform st vtid executingCore)
          (fun _ => .invalidArgument 0) st
    | _ => .error (.invalidCapability 0, st)
  | .tcbSetSpace =>
    match cap.target with
    | .object objId =>
      match decodeSetSpaceArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error (e, st)
        | .ok vtid =>
          resolveSetSpaceK st tid xc args (fun e => .error (e, st)) (fun cnC cnS vrC vrS fhC fhS =>
            RefusalCarrying.ofCheckedRunRefusing
              (copyThreadSpacesAdmitted st vtid { cnode := cnC, slot := cnS } { cnode := vrC, slot := vrS }
                args.cspaceRootData { cnode := fhC, slot := fhS })
              (fun st => copyThreadSpacesZombieRunR executingCore st vtid cnC cnS vrC vrS
                args.cspaceRootData fhC fhS)
              (fun st => copyThreadSpacesRefusal st vtid { cnode := cnC, slot := cnS }
                { cnode := vrC, slot := vrS } args.cspaceRootData) st)
    | _ => .error (.invalidCapability 0, st)
  | .tcbSetTimeoutEndpoint =>
    match cap.target with
    | .object objId =>
      match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | .error e => .error (e, st)
      | .ok vtid =>
        -- WS-SX SX68.1: the timeout endpoint is extra capability 0, read in
        -- continuation form; the handler check is exact, so a refused one
        -- answers its refusal read in place and the state whole.
        resolveSetTimeoutEndpointK tid xc st (fun e => .error (e, st)) (fun thC thS =>
          RefusalCarrying.ofCheckedExact
            (setTimeoutEndpointAdmitted st vtid { cnode := thC, slot := thS })
            (fun st => setTimeoutEndpointPerform executingCore st vtid.val thC thS)
            (fun st => setTimeoutEndpointRefusal st vtid) st)
    | _ => .error (.invalidCapability 0, st)
  | .schedContextBind =>
    match cap.target with
    | .object scObjId =>
      -- WS-SX SX6.4: the thread is extra capability 0, read in continuation
      -- form, so no `Option` is built.
      callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun tcbCPtr =>
        match st.getTcb? tid with
        | some callerTcb =>
          lookupSlotK callerTcb tcbCPtr st
            (fun t a b c => KernelError.argumentCapRefusal bindThreadCapNumber (fun e => .error (e, st))
              (.lookupRefused t a b c))
            (fun cnode slot =>
              match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
              | none => .error (.invalidCapability bindThreadCapNumber, st)
              | some tcbCap =>
                if SeLe4n.Kernel.capTargetsReservedKernelObject tcbCap then
                  .error (.invalidCapability bindThreadCapNumber, st)
                else
                  match tcbCap.target with
                  | .object tcbObjId =>
                    -- seL4-MCS's `decodeSchedContext_Bind` on a notification
                    -- capability (`resolveSchedContextBindNotificationCode`).
                    match st.getNotification? tcbObjId with
                    | some _ =>
                      -- D35: the context binds only a notification of its label.
                      if !schedContextBindNotificationLabelAdmits ctx scObjId tcbObjId then
                        .error (.flowDenied, st)
                      else
                      match validateObjIdArg scObjId with
                      | .error e => .error (e, st)
                      | .ok vScId =>
                        RefusalCarrying.ofCheckedExact
                          (schedContextBindNotificationAdmitted st vScId tcbObjId)
                          (fun st => bindNotificationSchedLink st
                            (SeLe4n.SchedContextId.ofObjId vScId.val) tcbObjId)
                          (fun st => schedContextBindNotificationRefusal st vScId tcbObjId) st
                    | none =>
                    match st.getTcb? (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                    | none => .error (.invalidCapability bindThreadCapNumber, st)
                    | some _ =>
                      match validateThreadIdArg (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                      | .error e => .error (e, st)
                      | .ok vThreadId =>
                        -- D35: the label rule (equal labels), read in place.
                        if !schedContextBindLabelAdmits ctx scObjId vThreadId.val then
                          .error (.flowDenied, st)
                        else
                        match validateObjIdArg scObjId with
                        | .error e => .error (e, st)
                        | .ok vScId =>
                          RefusalCarrying.ofCheckedExact
                            (SchedContextOps.schedContextDonateAdmitted st vScId vThreadId)
                            (fun st => SchedContextOps.schedContextBindPerform st vScId vThreadId)
                            (fun st => schedContextBindRefusal st vScId vThreadId) st
                  | _ => .error (.invalidCapability bindThreadCapNumber, st))
        | none => .error (.objectNotFound, st)
    | _ => .error (.invalidCapability 0, st)
  | .schedContextUnbind =>
    match cap.target with
    | .object scObjId =>
      match validateObjIdArg scObjId with
      | .error e => .error (e, st)
      | .ok vScId =>
        RefusalCarrying.ofCheckedExact
          (SchedContextOps.schedContextUnbindAllAdmitted st vScId executingCore)
          (fun st => SchedContextOps.schedContextUnbindAllPerform st vScId)
          (fun st => SchedContextOps.schedContextUnbindRefusal st vScId) st
    | _ => .error (.invalidCapability 0, st)
  | .schedContextUnbindObject =>
    match cap.target with
    | .object scObjId =>
      -- seL4-MCS's `decodeSchedContext_UnbindObject`: extra capability 0, read
      -- in continuation form as the bind reads it, so no `Option` is built.
      callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun tcbCPtr =>
        match st.getTcb? tid with
        | some callerTcb =>
          lookupSlotK callerTcb tcbCPtr st
            (fun t a b c => KernelError.argumentCapRefusal bindThreadCapNumber (fun e => .error (e, st))
              (.lookupRefused t a b c))
            (fun cnode slot =>
              match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
              | none => .error (.invalidCapability bindThreadCapNumber, st)
              | some tcbCap =>
                if SeLe4n.Kernel.capTargetsReservedKernelObject tcbCap then
                  .error (.invalidCapability bindThreadCapNumber, st)
                else
                  match tcbCap.target with
                  | .object tcbObjId =>
                    match st.getNotification? tcbObjId with
                    | some _ =>
                      match validateObjIdArg scObjId with
                      | .error e => .error (e, st)
                      | .ok vScId =>
                        RefusalCarrying.ofCheckedExact
                          (SchedContextOps.schedContextUnbindNotificationObjectAdmitted st vScId
                            tcbObjId)
                          (fun st => unbindSchedContextNotification st
                            (SeLe4n.SchedContextId.ofObjId vScId.val))
                          (fun st => schedContextUnbindNotificationObjectRefusal st vScId) st
                    | none =>
                    match st.getTcb? (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                    | none => .error (.invalidCapability bindThreadCapNumber, st)
                    | some _ =>
                      match validateThreadIdArg (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                      | .error e => .error (e, st)
                      | .ok vThreadId =>
                        match validateObjIdArg scObjId with
                        | .error e => .error (e, st)
                        | .ok vScId =>
                          RefusalCarrying.ofCheckedExact
                            (SchedContextOps.schedContextUnbindThreadObjectAdmitted st vScId
                              vThreadId.val executingCore)
                            (fun st => SchedContextOps.schedContextUnbindPerform st vScId)
                            (fun st => SchedContextOps.schedContextUnbindRefusal st vScId) st
                  | _ => .error (.invalidCapability bindThreadCapNumber, st))
        | none => .error (.objectNotFound, st)
    | _ => .error (.invalidCapability 0, st)
  | .schedContextConsumed =>
    match cap.target with
    | .object scObjId =>
      -- The read-and-write rule (`objectReadWriteLabelGate`), ahead of every
      -- read and write of the context.
      if !objectReadWriteLabelAdmits ctx scObjId tid then .error (.flowDenied, st) else
      match validateObjIdArg scObjId with
      | .error e => .error (e, st)
      | .ok vScId =>
        RefusalCarrying.ofCheckedExact
          (schedContextConsumedAdmitted st (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore)
          (fun st => schedContextConsumedPerform st (SeLe4n.SchedContextId.ofObjId vScId.val)
            executingCore)
          (fun st => schedContextConsumedRefusal st executingCore) st
    | _ => .error (.invalidCapability 0, st)
  | .schedContextYieldTo =>
    match cap.target with
    | .object scObjId =>
      -- The read-and-write rule, ahead of every read and write of the context
      -- and its thread.
      if !objectReadWriteLabelAdmits ctx scObjId tid then .error (.flowDenied, st) else
      match validateObjIdArg scObjId with
      | .error e => .error (e, st)
      | .ok vScId =>
        RefusalCarrying.ofCheckedExact
          (SchedContextOps.schedContextYieldToAdmitted st
            (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore)
          (fun st => SchedContextOps.schedContextYieldToPerform st
            (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore)
          (fun st => SchedContextOps.schedContextYieldToRefusal st
            (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore) st
    | _ => .error (.invalidCapability 0, st)
  -- WS-ZA ZA6.32: the acknowledge refuses only a line that is no device line
  -- of this board (`deviceInterruptLine`, the board's line count), read
  -- before the write, so the mask is written in place.  The line is checked
  -- on the capability's word (`deviceInterruptLineWord`) and read as a number
  -- only once admitted, below the model's line count.
  | .irqHandlerAck =>
    match cap.target with
    | .irqHandler lineW =>
        RefusalCarrying.ofCheckedExact (Architecture.deviceInterruptLineWord st lineW)
          (fun st => Architecture.setInterruptLineMask st (wordToNatSmall lineW) false)
          (fun _ => .invalidIrq) st
    | _ => .error (.invalidCapability 0, st)
  -- WS-ZA ZA6.32: the issue reads the decode, the line checks and the two
  -- slots, then the destination's emptiness, before it writes the line and
  -- the handler capability in place (`irqControlGetPerformAt`, on the slots'
  -- words).
  | .irqControlGet =>
    match cap.target with
    | .irqControl _ =>
      match decodeIrqControlGetArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        -- WS-SX SX6.3 (D10): the destination root is extra capability 0, read
        -- in continuation form, so no `Option` is built.
        callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun rootAddr =>
        match irqControlLineRefusal st args.line with
        | some e => .error (e, st)
        | none =>
          resolveIssuingSlotsAtK tid capAddr rootAddr args.dstIndex args.dstDepth st
            (fun e => .error (e, st))
            (fun srcCnode srcSlot dstCnode dstSlot =>
              RefusalCarrying.ofCheckedExact (irqControlGetAdmittedAt dstCnode dstSlot args.line st)
                (fun st => irqControlGetPerformAt srcCnode srcSlot dstCnode dstSlot args.line st)
                (fun st => irqControlGetDstRefusalAt dstCnode dstSlot st) st)
    | _ => .error (.invalidCapability 0, st)
  -- WS-ZA ZA6.32: the bind reads the decode, the named capability's slot, its
  -- notification and send right, the line's node and the node slot's delete
  -- (a plain one, or the final delete of a notification capability) before any
  -- write, then empties the node slot and copies the capability into it in
  -- place (`irqHandlerSetNotificationBindAtOfNode`).
  | .irqHandlerSetNotification =>
    match cap.target with
    | .irqHandler lineW =>
        -- The line's node, by word: no number is made of the line
        -- (`irqHandlerSetNotificationAdmitted_eq_ofNode`, `irqNodeIdW_eq`).
        let node := irqNodeIdW lineW
      -- WS-SX SX6.4: the notification is extra capability 0, read in
      -- continuation form, so no `Option` is built.
      callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun ntfnCPtr =>
        resolveCallerCapSlotK tid ntfnCPtr (some .write) st
          (KernelError.argumentCapRefusal irqHandlerNotificationCapNumber (fun e => .error (e, st)))
          (fun srcCnode srcSlot ncap _ =>
            RefusalCarrying.ofCheckedRefusing (irqHandlerSetNotificationAdmittedOfNode st node srcCnode ncap)
              (fun st => irqHandlerSetNotificationBindAtOfNode executingCore node srcCnode srcSlot ncap.isNotNull st)
              -- A state neither admitted nor refused is never reached: the
              -- checks are exact (`irqHandlerSetNotificationAdmitted_of_refusalAt_none`).
              (fun st => irqHandlerSetNotificationRefusalAtOfNode st node srcCnode ncap) st)
    | _ => .error (.invalidCapability 0, st)
  -- WS-ZA ZA6.32: the clear reads the line's node, then empties its slot by
  -- the zombie delete every slot delete is (`zombieDeleteRun`).
  | .irqHandlerClear =>
    match cap.target with
    | .irqHandler lineW =>
        RefusalCarrying.ofCheckedRunRefusing (cnodeInvoked (irqNodeAddrW lineW).cnode st)
          (fun st => zombieDeleteRunR executingCore (irqNodeAddrW lineW).cnode (irqNodeAddrW lineW).slot st)
          (fun _ => .objectNotFound) st
    | _ => .error (.invalidCapability 0, st)
  | .tcbBindNotification =>
    match cap.target with
    | .object tcbObjId =>
      -- WS-SX SX6.4: the notification is extra capability 0, read in
      -- continuation form, so no `Option` is built.
      callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun ntfnCPtr =>
        match st.getTcb? tid with
        | some callerTcb =>
          -- seL4's `decodeBindNotification` order: the type, then `CanReceive`,
          -- each refusal `IllegalOperation` (`resolveBindNotificationCap`).
          lookupSlotK callerTcb ntfnCPtr st
            (fun t a b c => .error (.lookupRefused t a b c, st))
            (fun cnode slot =>
              match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
              | none => .error (.illegalState, st)
              | some ntfnCap =>
                if SeLe4n.Kernel.capTargetsReservedKernelObject ntfnCap then
                  .error (.illegalState, st)
                else match ntfnCap.target with
                  | .object notifId =>
                    match st.getNotification? notifId with
                    | none => .error (.illegalState, st)
                    | some _ =>
                      if ntfnCap.hasRight .read then
                        -- The two-way label check (`bindNotificationChecked`),
                        -- before any write.
                        if notificationFlowGate ctx notifId (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) then
                          RefusalCarrying.ofCheckedRefusing
                            (bindNotificationInPlace st notifId (⟨tcbObjId.word⟩ : SeLe4n.ThreadId))
                            (fun st => storeBindNotification st notifId
                              (⟨tcbObjId.word⟩ : SeLe4n.ThreadId))
                            (fun st => bindNotificationRefusalAt notifId
                              (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) st) st
                        else .error (.flowDenied, st)
                      else .error (.illegalState, st)
                  | _ => .error (.illegalState, st))
        | none => .error (.objectNotFound, st)
    | _ => .error (.invalidCapability 0, st)
  | .tcbUnbindNotification =>
    match cap.target with
    | .object tcbObjId =>
      let notificationId : SeLe4n.ObjId :=
        ⟨boundNotificationCodeOf st (⟨tcbObjId.word⟩ : SeLe4n.ThreadId)⟩
      RefusalCarrying.ofCheckedRefusing
        (unbindNotificationAdmitted st (⟨tcbObjId.word⟩ : SeLe4n.ThreadId))
        (fun st => storeUnbindNotification st (⟨tcbObjId.word⟩ : SeLe4n.ThreadId)
          notificationId)
        (fun st => unbindNotificationRefusalAt (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) st) st
    | _ => .error (.invalidCapability 0, st)
  | .cspaceMove =>
    match cap.target with
    | .object cnodeId =>
      match decodeCSpaceMoveArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        if !cnodeInvoked cnodeId st then .error (.objectNotFound, st) else
        resolveCallerCNodeOpSlotsK st tid xc cap args.destIndex args.destDepth
          args.srcIndex args.srcDepth
          (fun e => .error (e, st))
          (fun srcCNode srcSlot dstCNode dstSlot =>
            RefusalCarrying.ofCheckedRefusing
              (securityFlowsTo (ctx.objectLabelOf srcCNode) (ctx.objectLabelOf dstCNode) &&
                cspaceMoveAdmittedAt srcCNode srcSlot dstCNode dstSlot st)
              (fun st => cspaceMovePerformAt srcCNode srcSlot dstCNode dstSlot st)
              (fun st =>
                if securityFlowsTo (ctx.objectLabelOf srcCNode) (ctx.objectLabelOf dstCNode) then
                  cspaceMoveRefusalAt srcCNode srcSlot dstCNode dstSlot st
                else some .flowDenied) st)
    | _ => .error (.invalidCapability 0, st)
  | .cspaceDelete =>
    match cap.target with
    | .object cnodeId =>
      match decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedRunRefusing (cnodeInvoked cnodeId st)
          (fun st => zombieDeleteRunR executingCore cnodeId args.targetSlot st)
          (fun _ => .objectNotFound) st
    | _ => .error (.invalidCapability 0, st)
  | .cspaceRevoke =>
    match cap.target with
    | .object cnodeId =>
      match decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedRunRefusing (cspaceRevokeAdmitted ⟨cnodeId, args.targetSlot⟩ st)
          (fun st => cspaceRevokeRunR executingCore cnodeId args.targetSlot st)
          (fun st => cspaceLookupRefusalAt cnodeId st) st
    | _ => .error (.invalidCapability 0, st)
  | .mintReplyCap =>
    match cap.target with
    | .object cnodeId =>
      match decodeMintReplyCapArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        -- A source slot that holds no capability (a slot word no CNode
        -- addresses among them) is refused as the lookup refuses it, before
        -- any record of the two slots is built.
        if mintReplyCapSourceAbsent cnodeId args.srcSlot st then
          .error (.invalidCapability 0, st)
        else
        RefusalCarrying.ofCheckedRefusing
          (mintReplyCapAdmittedAt cnodeId args.srcSlot args.dstSlot st)
          (fun st => mintReplyCapPerformAt cnodeId args.srcSlot args.dstSlot st)
          (fun st => mintReplyCapRefusalAt cnodeId args.srcSlot args.dstSlot st) st
    | _ => .error (.invalidCapability 0, st)
  | .vspaceMap =>
    match cap.target with
    | .object _ =>
      match decodePageMapArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok words =>
        -- WS-SX SX6.3 (D6): the address space is extra capability 0, read in
        -- continuation form, so no `Option` is built; the root and the
        -- operands are handed on as they resolve (`resolvePageMapOperandsK`).
        callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun rootCPtr =>
        resolvePageMapOperandsK tid capAddr rootCPtr cap words st (fun e => .error (e, st))
          fun rootId args =>
          resolveVSpaceMapFrameK tid args st (fun e => .error (e, st))
            (fun frameCnode frameSlot frameCap frame =>
              -- seL4's `Page_Map` on a capability whose mapping is in place:
              -- every refusal read before any write, in seL4's order
              -- (`vspaceMapOrRemapFromFrameCap_of_remapRefused`); admitted, the
              -- unmap in place, then the map in place on the state it leaves
              -- (`vspaceMapOrRemapFromFrameCap_of_remapAdmitted`).
              if capabilityMappingLive st frameCap then
                match vspaceRemapRefusal st args frameCap frame with
                | .error e => .error (e, st)
                | .ok () =>
                  .ok ((), vspaceMapPerformAt executingCore args.asid args.vaddr frame.base
                    args.perms rootId (frameCapObjId frameCap) frameCnode frameSlot
                    (vspaceUnmapPerformAt executingCore args.asid args.vaddr rootId st))
              else
                -- A fresh mapping: the frame's own refusals first, read before
                -- any write and answered on the state the call was made in
                -- (`vspaceMapOrRemapFromFrameCap_of_frameRefused`), so the
                -- frame's rights and memory-type refusals hold no state.
                match frameMappingAdmissible frameCap frame args.perms with
                | .error e => .error (e, st)
                | .ok () =>
                  -- WS-SX SX53.3 part 3.6: a walk that stops short is refused
                  -- here, on the state the call was made in, with the constant
                  -- refusal (`asidWalkRefused`), not by the specification's arm
                  -- (`vspaceMapOrRemapFromFrameCap_of_walkRefused`).
                  if args.vaddr.inUserWindow && !Architecture.asidTranslationReady st args.asid args.vaddr then
                    match (Architecture.asidWalkRefused st args.asid args.vaddr : Except KernelError Unit) with
                    | .error e => .error (e, st)
                    -- Never taken: the walk's refusal is an error on every state
                    -- (`asidWalkRefused_eq`).
                    | .ok () => .error (.illegalState, st)
                  else
                  RefusalCarrying.ofCheckedRefusing (vspaceMapAdmittedAt st args frameCap frame rootId)
                    (fun st => vspaceMapPerformAt executingCore args.asid args.vaddr frame.base
                      args.perms rootId (frameCapObjId frameCap) frameCnode frameSlot st)
                    -- A state neither admitted nor refused is never reached: the
                    -- checks are exact (`vspaceMapAdmittedAt_of_freshRefusalAt_none`).
                    (fun st => vspaceMapFreshRefusalAt st args frame) st)
    | _ => .error (.invalidCapability 0, st)
  | .vspaceUnmap =>
    match cap.target with
    | .object _ =>
      -- `Page_Unmap`: the invoked capability's slot resolved on its words
      -- (`resolveCallerCapSlotK`), the page its record names taken down on the
      -- record's words (`vspaceUnmapFrameCapTeardownAt`), then the record
      -- dropped where it lies (`vspaceUnmapFrameCap_eq_teardownAt`).  Admitted
      -- (`vspaceUnmapFrameCapAdmittedAt`), the clear's questions are answered
      -- before the teardown, so the state is not held for a refusal and both
      -- writes land in place (`vspaceUnmapFrameCap_eq_performAt`); refused,
      -- the clear's answer is read on the pre-state, since the teardown then
      -- leaves the slot's object no CNode or the slot empty
      -- (`vspaceUnmapFrameCap_eq_refusedAt`).
      resolveCallerCapSlotK tid capAddr (operationRequiredRight .vspaceUnmap) st
        (fun e => .error (e, st)) fun cnode slot _ _ =>
          if vspaceUnmapFrameCapAdmittedAt cnode slot st then
            .ok ((), vspaceUnmapFrameCapPerformAt executingCore cnode slot st)
          else .error (vspaceUnmapFrameCapRefusalAt cnode st, st)
    | _ => .error (.invalidCapability 0, st)
  | .vspaceCleanData =>
    match cap.target with
    | .object rootId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.vspaceFlushAdmittedAt .clean rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushPerformAt .clean rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushRefusalAt .clean rootId args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .vspaceInvalidateData =>
    match cap.target with
    | .object rootId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.vspaceFlushAdmittedAt .invalidate rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushPerformAt .invalidate rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushRefusalAt .invalidate rootId args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .vspaceCleanInvalidateData =>
    match cap.target with
    | .object rootId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.vspaceFlushAdmittedAt .cleanInvalidate rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushPerformAt .cleanInvalidate rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushRefusalAt .cleanInvalidate rootId args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .vspaceUnifyInstruction =>
    match cap.target with
    | .object rootId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.vspaceFlushAdmittedAt .unify rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushPerformAt .unify rootId args.start args.stop st)
          (fun st => Architecture.vspaceFlushRefusalAt .unify rootId args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .pageCleanData =>
    match cap.target with
    | .object frameId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.pageFlushAdmittedAt .clean frameId cap args.start args.stop st)
          (fun st => Architecture.pageFlushPerformAt .clean frameId args.start args.stop st)
          (fun st => Architecture.pageFlushRefusalAt .clean frameId cap args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .pageInvalidateData =>
    match cap.target with
    | .object frameId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.pageFlushAdmittedAt .invalidate frameId cap args.start args.stop st)
          (fun st => Architecture.pageFlushPerformAt .invalidate frameId args.start args.stop st)
          (fun st => Architecture.pageFlushRefusalAt .invalidate frameId cap args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .pageCleanInvalidateData =>
    match cap.target with
    | .object frameId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.pageFlushAdmittedAt .cleanInvalidate frameId cap args.start args.stop st)
          (fun st => Architecture.pageFlushPerformAt .cleanInvalidate frameId args.start args.stop st)
          (fun st => Architecture.pageFlushRefusalAt .cleanInvalidate frameId cap args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .pageUnifyInstruction =>
    match cap.target with
    | .object frameId =>
      match decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        RefusalCarrying.ofCheckedExact
          (Architecture.pageFlushAdmittedAt .unify frameId cap args.start args.stop st)
          (fun st => Architecture.pageFlushPerformAt .unify frameId args.start args.stop st)
          (fun st => Architecture.pageFlushRefusalAt .unify frameId cap args.start args.stop st) st
    | _ => .error (.invalidCapability 0, st)
  | .pageGetAddress =>
    match cap.target with
    | .object frameId =>
      -- The read rule (`objectReadLabelGate`), ahead of every read of the frame.
      if !objectReadLabelAdmits ctx frameId tid then .error (.flowDenied, st) else
      RefusalCarrying.ofCheckedExact (Architecture.pageGetAddressAdmitted st frameId executingCore)
        (fun st => Architecture.pageGetAddressPerform st frameId executingCore)
        (fun st => Architecture.pageGetAddressRefusal st executingCore) st
    | _ => .error (.invalidCapability 0, st)
  -- WS-SX SX77.2: the two object reads; the label rule is read before any
  -- check of the caller or the object (the slot query's after its decode).
  | .untypedDescribe =>
    match cap.target with
    | .object utId =>
      if objectReadLabelAdmits ctx utId tid then
        RefusalCarrying.ofCheckedExact
          (Lifecycle.ObjectQueries.untypedDescribeAdmitted st utId executingCore)
          (fun st => Lifecycle.ObjectQueries.untypedDescribePerform st utId cap.freeIndexWord
            executingCore)
          (fun st => Lifecycle.ObjectQueries.queryRefusal st executingCore) st
      else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)
  | .cnodeSlotOccupied =>
    match cap.target with
    | .object cnodeId =>
      match decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        if objectReadLabelAdmits ctx cnodeId tid then
          RefusalCarrying.ofCheckedExact
            (Lifecycle.ObjectQueries.cnodeSlotOccupiedAdmitted st cnodeId executingCore)
            (fun st => Lifecycle.ObjectQueries.cnodeSlotOccupiedPerform st cnodeId args.targetSlot
              executingCore)
            (fun st => Lifecycle.ObjectQueries.queryRefusal st executingCore) st
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)
  -- WS-SX SX74.1: the register operations, their checks read before any
  -- write (`TcbRegistersChecked`); the copy's source resolved in
  -- continuation form, so neither an `Option` nor a capability pair is built.
  | .tcbReadRegisters =>
    match cap.target with
    | .object objId =>
      match decodeReadRegistersArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        -- The label rule after the decode (`tcbRegistersLabelGate`): the
        -- target's label and the caller's flow both ways, or the read is
        -- refused before any check of the threads.
        if tcbReadRegistersLabelAdmits ctx tid ⟨objId.word⟩ then
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error (e, st)
        | .ok vtid =>
          RefusalCarrying.ofCheckedExact (TcbRegistersChecked.readWriteAdmitted st vtid executingCore)
            (fun st => TcbRegistersChecked.readRegistersPerform st vtid args executingCore)
            (fun st => TcbRegistersChecked.readWriteRefusal st vtid executingCore) st
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)
  | .tcbWriteRegisters =>
    match cap.target with
    | .object objId =>
      match decodeWriteRegistersArgsBy (msgRegOfFile layout regs)
          (Lifecycle.TcbRegisters.messageLengthOf st tid
            (Architecture.RegisterDecode.msgInfoWordLength (readRegWord regs layout.msgInfoReg))) with
      | .error e => .error (e, st)
      | .ok args =>
        -- The label rule after the decode: the caller's label flows to the
        -- target's.
        if tcbRegistersLabelAdmits ctx tid ⟨objId.word⟩ then
        match validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | .error e => .error (e, st)
        | .ok vtid =>
          RefusalCarrying.ofCheckedExact (TcbRegistersChecked.readWriteAdmitted st vtid executingCore)
            (fun st => TcbRegistersChecked.writeRegistersPerform st vtid args executingCore)
            (fun st => TcbRegistersChecked.readWriteRefusal st vtid executingCore) st
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)
  | .tcbCopyRegisters =>
    match cap.target with
    | .object objId =>
      -- The label rule after the decode, in the gate's order
      -- (`tcbRegistersLabelGate`): where the source resolves, its label flows
      -- to the destination's or the copy is refused; every other case is the
      -- arm's own.
      match decodeCopyRegistersArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok _ =>
      callerExtraCapAddrK st tid xc 0
        (fun _ => copyRegistersArmR xc layout regs tid executingCore objId st) fun srcCPtr0 =>
      resolveCallerCapObjectK tid srcCPtr0 (some .read) st
        (fun _ => copyRegistersArmR xc layout regs tid executingCore objId st)
        (fun _ srcId0 =>
          if tcbCopyRegistersLabelAdmits ctx tid ⟨srcId0.word⟩ ⟨objId.word⟩ then
            copyRegistersArmR xc layout regs tid executingCore objId st
          else .error (.flowDenied, st))
    | _ => .error (.invalidCapability 0, st)
  | .pageTableMap =>
    match cap.target with
    | .object objId =>
      match decodePageTableMapArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        -- WS-SX SX6.3: the address space is extra capability 0, read in
        -- continuation form, so no `Option` is built.
        callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun rootCPtr =>
        resolveCallerCapObjectK tid rootCPtr (some .write) st
          (KernelError.argumentCapRefusal Architecture.pageTableMapRootCapNumber (fun e => .error (e, st)))
          (fun _ rootId =>
            -- seL4's `capPTIsMapped` refusal, read in place
            -- (`pageTableMapRecordedAt`), so a recorded table builds no error.
            if pageTableMapRecordedAt st objId rootId then
              .error (.invalidCapability 0, st)
            -- seL4's `vaddr > USER_TOP` refusal, read in place
            -- (`pageTableMapPastUserTopAt`), so the wide address builds no error.
            else if pageTableMapPastUserTopAt st objId rootId args.vaddr then
              .error (.invalidArgument 0, st)
            else
            RefusalCarrying.ofCheckedRefusing (pageTableMapAdmittedAt st objId rootId args.vaddr)
              (fun st => pageTableMapPerformAt objId rootId args.vaddr st)
              (fun st => pageTableMapRefusalAt st objId rootId args.vaddr) st)
    | _ => .error (.invalidCapability 0, st)
  -- WS-SX SX42.1: a table something still translates through is unmapped
  -- with it, as seL4's `performPageTableInvocationUnmap` unmaps it.
  | .pageTableUnmap =>
    match cap.target with
    | .object objId =>
      RefusalCarrying.ofCheckedRefusing (pageTableUnmapAdmittedAt st objId)
        (fun st => pageTableUnmapPerformAt objId st)
        (fun st => pageTableUnmapRefusalAt st objId) st
    | _ => .error (.invalidCapability 0, st)
  -- WS-SX SX53.2 part 3: `ARM_ASIDPool_Assign`, the root read as extra
  -- capability 0 and resolved in continuation form, so neither an `Option`
  -- nor a capability pair is built; then seL4's checks, the label rule (D89)
  -- and the root's store, in the label gate's order.  An admitted assign
  -- (the label rule and `asidPoolAssignAdmitted`, read before any write) is
  -- its in-place writes (`asidPoolAssignPerform`), so the state is handed to
  -- them and nothing is copied; a refusal runs the checks for their error.
  | .asidPoolAssign =>
    match cap.target with
    | .asidPool pool =>
      callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun rootCPtr =>
      resolveCallerCapObjectK tid rootCPtr (some .write) st
        (KernelError.argumentCapRefusal Architecture.asidPoolAssignRootCapNumber
          (fun e => .error (e, st)))
        (fun _ rootId =>
          RefusalCarrying.ofCheckedThen
            (asidPoolAssignLabelAdmits ctx pool rootId &&
              Architecture.asidPoolAssignAdmitted pool rootId st)
            (fun st => Architecture.asidPoolAssignPerform pool rootId st)
            (fun st => Architecture.asidPoolAssignChecks pool rootId st)
            -- Checks that pass are admitted (`asidPoolAssignAdmitted_of_checks`),
            -- so a refusal past them is the label gate's.
            (fun _ => .error .flowDenied) st)
    | _ => .error (.invalidCapability 0, st)
  -- WS-SX SX53.2 part 6: `ARM_ASIDControl_MakePool`, the decode, then the
  -- untyped and the root read as extra capabilities 0 and 1 and the two slots
  -- resolved in continuation form (`resolveIssuingSlotsAtK`, the untyped's slot
  -- and the destination as words), so neither an `Option` nor a slot pair is
  -- built.  An admitted MakePool (`asidControlMakePoolAdmittedAt`, read before
  -- any write) is its in-place writes (`asidControlMakePoolPerformAt`); a
  -- refused one answers the checks' refusal read in place
  -- (`asidControlMakePoolRefusalAt`), so it allocates nothing; a walk that
  -- stops short answers the refusal read in seL4's order
  -- (`asidControlMakePoolWalkRefusalAt`), so no operation runs.
  | .asidControlMakePool =>
    match cap.target with
    | .asidControl _ =>
      match decodeAsidControlMakePoolArgsBy (msgRegOfFile layout regs) with
      | .error e => .error (e, st)
      | .ok args =>
        callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun utAddr =>
        callerExtraCapAddrK st tid xc 1 (fun _ => .error (.truncatedMessage, st)) fun rootAddr =>
        resolveIssuingSlotsAtK tid utAddr rootAddr args.dstIndex args.dstDepth st
          -- A slot the words do not resolve: the refusal read in seL4's order
          -- (the walk's refusal against the untyped's and the root's,
          -- `asidControlMakePoolFromCap_of_walkRefused`).
          (fun _ =>
            .error (asidControlMakePoolWalkRefusalAt tid utAddr rootAddr args.dstIndex
              args.dstDepth st, st))
          (fun pCnode pSlot dCnode dSlot =>
            if Architecture.asidControlMakePoolAdmittedAt pCnode pSlot dCnode dSlot st then
              .ok ((), Architecture.asidControlMakePoolPerformAt pCnode pSlot dCnode dSlot st)
            else
              .error (Architecture.asidControlMakePoolRefusalAt pCnode pSlot dCnode dSlot st, st))
    | _ => .error (.invalidCapability 0, st)
  -- Every other syscall reaches no invocation arm: the specification's
  -- catch-all refusal, a constant.
  | _ => .error (.illegalState, st)

/-- WS-SX SX53.3 part 2: **the invocations whose arm may answer an internal
code at a preemption point** (D94): the delete, the revoke, the IRQ handler
clear and the space change, which run the delete loop, and (WS-UC UC8) the
untyped retype, whose reset clears the region in chunks. -/
noncomputable def invocationPreemptible : OperationId → Bool
  | .cspaceDelete | .cspaceRevoke | .irqHandlerClear | .tcbSetSpace | .untypedRetype => true
  | _ => false

/-- A delete run's three ends agree with a specification that commits the
state the run leaves. -/
theorem RefusalCarrying.agrees_deleteRun {rep s : SystemState}
    {k : Except KernelError (Unit × SystemState)} (stops illegal : Bool)
    (h : k = .ok ((), s)) :
    RefusalCarrying.Agrees rep
      (if stops then deleteRunPreempted s else if illegal then deleteRunStuck s
       else deleteRunDone s) k := by
  subst h
  cases stops
  · cases illegal
    · left; rfl
    · exact .inr ⟨.deleteStuck, s, rfl, rfl, rfl⟩
  · exact .inr ⟨.preempted, s, rfl, rfl, rfl⟩

/-- The copy's refusal-carrying arm is its arm, refusals carrying the state
they were refused in. -/
theorem copyRegistersArmR_eq (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (objId : SeLe4n.ObjId)
    (st : SystemState) :
    copyRegistersArmR xc layout regs tid executingCore objId st =
      RefusalCarrying.ofKernel (copyRegistersArm xc layout regs tid executingCore objId) st := by
  unfold copyRegistersArmR
  cases hD : decodeCopyRegistersArgsBy (msgRegOfFile layout regs) with
  | error e => simp [RefusalCarrying.ofKernel, copyRegistersArm, hD]
  | ok args =>
    dsimp only
    rw [callerExtraCapAddrK_eq]
    cases hX : callerExtraCapAddr? st tid xc 0 with
    | none => simp [RefusalCarrying.ofKernel, copyRegistersArm, hD, hX]
    | some srcCPtr =>
    dsimp only
    rw [resolveCallerCapObjectK_eq]
    cases hRs : resolveCallerCapObject tid srcCPtr (some .read) st with
    | error e => simp [RefusalCarrying.ofKernel, copyRegistersArm, hD, hX, hRs,
        KernelError.argumentCapRefusal]
    | ok pr =>
      obtain ⟨_, srcId⟩ := pr
      dsimp only
      cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | error e => simp [RefusalCarrying.ofKernel, copyRegistersArm, hD, hX, hRs, hT]
      | ok vD =>
        dsimp only
        cases hS : validateThreadIdArg (⟨srcId.word⟩ : ThreadId) with
        | error e => simp [RefusalCarrying.ofKernel, copyRegistersArm, hD, hX, hRs, hT, hS]
        | ok vS =>
          dsimp only
          refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
          · intro hA
            simp only [copyRegistersArm, hD, hX, hRs, hT, hS,
              TcbRegistersChecked.copyRegistersOnCore_of_admitted _ _ _ _ _ hA]
          · intro hRf
            simp only [copyRegistersArm, hD, hX, hRs, hT, hS,
              TcbRegistersChecked.copyRegistersOnCore_of_refused _ _ _ _ _ hRf]

/-- The space change's arm agrees with its specification's admitted writes. -/
theorem copyThreadSpacesZombieRunR_agrees (rep : SystemState) (ec : Concurrency.CoreId)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId)
    (cnSlot : SeLe4n.Slot) (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64)
    (fhCNode : SeLe4n.ObjId) (fhSlot : SeLe4n.Slot) :
    RefusalCarrying.Agrees rep
      (copyThreadSpacesZombieRunR ec st vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode fhSlot)
      (.ok ((), copyThreadSpacesZombiePerform ec st vtid cnCNode cnSlot vrCNode vrSlot cnData
        fhCNode fhSlot)) := by
  unfold copyThreadSpacesZombieRunR copyThreadSpacesZombiePerform
  split
  · left; rfl
  · unfold copyThreadSpacesAfterZombie
    rw [zombieDeleteRunK_eq, zombieDeleteRunK_eq]
    split
    · exact .inr ⟨.preempted, _, rfl, rfl, rfl⟩
    split
    · exact .inr ⟨.deleteStuck, _, rfl, rfl, rfl⟩
    · left; rfl

theorem dispatchInvocationByR_eq_of_ordinary (ctx : LabelingContext) (sid : OperationId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState) (hO : invocationPreemptible sid = false) :
    dispatchInvocationByR ctx sid capAddr xc layout regs tid executingCore cap st =
      RefusalCarrying.ofKernel
        (dispatchInvocationBy ctx sid capAddr xc layout regs tid executingCore cap) st := by
  unfold dispatchInvocationByR
  cases sid
  case tcbSetPriority =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodeSetPriorityArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        dsimp only
        rw [callerExtraCapAddrK_eq]
        cases hX : callerExtraCapAddr? st tid xc 0 with
        | none => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, resolvePriorityAuthority]
        | some cptr =>
          dsimp only
          cases hCT : st.getTcb? tid with
          | none =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hCT, resolvePriorityAuthority]
          | some callerTcb =>
            dsimp only
            rw [lookupSlotK_eq]
            cases hL : lookupSlot callerTcb cptr st with
            | error f =>
              simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hCT, hL,
                resolvePriorityAuthority, KernelError.lookupRefused_word]
            | ok ref =>
              dsimp only
              have hR : resolvePriorityAuthority st tid (callerExtraCapAddr? st tid xc 0) =
                  priorityAuthorityAt st ref.cnode ref.slot := by
                simp [resolvePriorityAuthority, hX, hCT, hL]
              cases hC : priorityAuthorityAt st ref.cnode ref.slot with
              | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hR, hC]
              | ok vC =>
                dsimp only
                cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
                | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hR, hC, hT]
                | ok vT =>
                  dsimp only
                  refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
                  · intro hA
                    obtain ⟨sgi, hS⟩ :=
                      SchedContext.PriorityManagement.setPriorityOnCore_of_admitted _ _ _ _ _ hA
                    simp only [dispatchInvocationBy, hTgt, hD, hR, hC, hT, hS]
                  · intro hRf
                    simp only [dispatchInvocationBy, hTgt, hD, hR, hC, hT,
                      SchedContext.PriorityManagement.setPriorityOnCore_of_refused _ _ _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbSetMCPriority =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodeSetMCPriorityArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        dsimp only
        rw [callerExtraCapAddrK_eq]
        cases hX : callerExtraCapAddr? st tid xc 0 with
        | none => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, resolvePriorityAuthority]
        | some cptr =>
          dsimp only
          cases hCT : st.getTcb? tid with
          | none =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hCT, resolvePriorityAuthority]
          | some callerTcb =>
            dsimp only
            rw [lookupSlotK_eq]
            cases hL : lookupSlot callerTcb cptr st with
            | error f =>
              simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hCT, hL,
                resolvePriorityAuthority, KernelError.lookupRefused_word]
            | ok ref =>
              dsimp only
              have hR : resolvePriorityAuthority st tid (callerExtraCapAddr? st tid xc 0) =
                  priorityAuthorityAt st ref.cnode ref.slot := by
                simp [resolvePriorityAuthority, hX, hCT, hL]
              cases hC : priorityAuthorityAt st ref.cnode ref.slot with
              | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hR, hC]
              | ok vC =>
                dsimp only
                cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
                | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hR, hC, hT]
                | ok vT =>
                  dsimp only
                  refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
                  · intro hA
                    obtain ⟨sgi, hS⟩ :=
                      SchedContext.PriorityManagement.setMCPriorityOnCore_of_admitted _ _ _ _ executingCore hA
                    simp only [dispatchInvocationBy, hTgt, hD, hR, hC, hT, hS]
                  · intro hRf
                    simp only [dispatchInvocationBy, hTgt, hD, hR, hC, hT,
                      SchedContext.PriorityManagement.setMCPriorityOnCore_of_refused _ _ _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbSetIPCBuffer =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodeSetIPCBufferArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hT]
        | ok vT =>
          dsimp only
          rw [callerExtraCapAddrK_eq]
          cases hX : callerExtraCapAddr? st tid xc 0 with
          | none =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hT, hX,
              Architecture.IpcBufferValidation.setIPCBufferOp]
          | some cptr =>
            dsimp only
            cases hC : st.getTcb? tid with
            | none =>
              simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hT, hX, hC,
                Architecture.IpcBufferValidation.setIPCBufferOp]
            | some callerTcb =>
              dsimp only
              rw [lookupSlotK_eq]
              cases hL : lookupSlot callerTcb cptr st with
              | error f =>
                simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hT, hX, hC, hL,
                  Architecture.IpcBufferValidation.setIPCBufferOp, KernelError.lookupRefused_word]
              | ok ref =>
                dsimp only
                refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
                · intro hA
                  simp only [dispatchInvocationBy, hTgt, hD, hT, hX, hC, hL,
                    Architecture.IpcBufferValidation.setIPCBufferOp,
                    Architecture.IpcBufferValidation.setIPCBufferFrom_of_admitted hA]
                · intro hRf
                  simp only [dispatchInvocationBy, hTgt, hD, hT, hX, hC, hL,
                    Architecture.IpcBufferValidation.setIPCBufferOp,
                    Architecture.IpcBufferValidation.setIPCBufferFrom_of_refused hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbSetAffinity =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodeSetAffinityArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hT]
        | ok vT =>
          dsimp only
          rw [decodeAffinityK_eq]
          cases hF : decodeAffinity args.affinityRaw with
          | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hT, hF]
          | ok affinity =>
            dsimp only
            refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
            · intro hA
              obtain ⟨sgi, hS⟩ := setThreadCpuAffinityOnCore_of_admitted _ _ _ executingCore hA
              simp only [dispatchInvocationBy, hTgt, hD, hT, hF, hS]
            · intro hRf
              simp only [dispatchInvocationBy, hTgt, hD, hT, hF, setThreadCpuAffinityOnCore,
                setThreadCpuAffinityWithMigration_of_refused _ _ _ executingCore hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbSuspend =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hT]
      | ok vT =>
        dsimp only
        refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
        · intro hA
          obtain ⟨sgi, hS⟩ := Lifecycle.Suspend.suspendThreadOnCore_of_admitted _ _ executingCore hA
          simp only [dispatchInvocationBy, hTgt, hT, hS]
        · intro hR
          simp only [dispatchInvocationBy, hTgt, hT,
            Lifecycle.Suspend.suspendThreadOnCore_of_refused _ _ executingCore hR]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbResume =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hT]
      | ok vT =>
        dsimp only
        refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
        · intro hA
          obtain ⟨sgi, hS⟩ := restartThreadOnCore_of_admitted _ _ executingCore hA
          simp only [dispatchInvocationBy, hTgt, hT, hS]
        · intro hR
          simp only [dispatchInvocationBy, hTgt, hT, restartThreadOnCore_of_refused _ _ executingCore hR]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbSetSpace => simp [invocationPreemptible] at hO
  case tcbSetTimeoutEndpoint =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hT]
      | ok vT =>
        dsimp only
        rw [resolveSetTimeoutEndpointK_eq]
        cases hR : resolveSetTimeoutEndpoint tid xc st with
        | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hT, hR]
        | ok thSrc =>
          rcases thSrc with ⟨thC, thS⟩
          dsimp only
          refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
          · intro hA
            simp only [dispatchInvocationBy, hTgt, hT, hR, setTimeoutEndpoint_of_admitted hA]
          · intro hRf
            simp only [dispatchInvocationBy, hTgt, hT, hR, setTimeoutEndpoint_of_refused hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case schedContextBind =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      rw [callerExtraCapAddrK_eq]
      cases hX : callerExtraCapAddr? st tid xc 0 with
      | none =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
          schedContextBindArgsOf, hX]
      | some tcbCPtr =>
        have hD : schedContextBindArgsOf st tid xc = .ok { tcbCPtr := tcbCPtr } := by
          simp [schedContextBindArgsOf, hX]
        dsimp only
        cases hC : st.getTcb? tid with
        | none =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
            hD, hC]
        | some callerTcb =>
          dsimp only
          rw [lookupSlotK_eq]
          cases hRes : lookupSlot callerTcb tcbCPtr st with
          | error e =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
              hD, hC, syscallLookupCap, syscallResolveCap, KernelError.lookupRefused_word, syscallLookupArgumentCap, KernelError.argumentCapRefusal, KernelError.forArgumentCap, hRes]
          | ok ref =>
            obtain ⟨cnode, slot⟩ := ref
            dsimp only
            cases hL : SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
            | none =>
              simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
                hD, hC, syscallLookupCap, syscallResolveCap, syscallLookupArgumentCap, KernelError.forArgumentCap, hRes, hL]
            | some tcbCap =>
              dsimp only
              by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject tcbCap = true
              · simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                  resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, KernelError.forArgumentCap,
                  syscallResolveCap, hRes, hL, hIdle]
              · have hRight : Capability.admitsRight tcbCap none = true := rfl
                · cases hTg : tcbCap.target with
                  | object tcbObjId =>
                    cases hNt : st.getNotification? tcbObjId with
                    | some ntfn =>
                      by_cases hNLab : schedContextBindNotificationLabelAdmits ctx objId tcbObjId = true
                      rotate_left
                      · simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                          resolveSchedContextBindNotificationCode, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                          syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hNLab]
                      simp only [hNLab, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases hS : validateObjIdArg objId with
                      | error e =>
                        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                          resolveSchedContextBindNotificationCode, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                          syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hNLab, hS]
                      | ok vScId =>
                        simp only [hIdle, hNt, Bool.false_eq_true, ↓reduceIte]
                        apply RefusalCarrying.ofCheckedExact_eq
                        · intro hA
                          simp only [dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, hD, hC,
                            syscallResolveCap, syscallLookupCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                            hTg, hNt, hNLab, hS, Bool.false_eq_true, ↓reduceIte, SeLe4n.ObjId.ofNat_val,
                            schedContextBindNotification_of_admitted _ _ _ hA]
                        · intro hA
                          simp only [dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, hD, hC,
                            syscallResolveCap, syscallLookupCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                            hTg, hNt, hNLab, hS, Bool.false_eq_true, ↓reduceIte, SeLe4n.ObjId.ofNat_val,
                            schedContextBindNotification_of_refused hA]
                    | none =>
                      cases hT : st.getTcb? (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                      | none =>
                        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                          resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                          syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hT]
                      | some _ =>
                        cases hV : validateThreadIdArg (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                        | error e =>
                          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                            resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                            syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hT, hV]
                        | ok vThreadId =>
                          by_cases hLab : schedContextBindLabelAdmits ctx objId vThreadId.val = true
                          rotate_left
                          · simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                              resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                              syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hT, hV, hLab]
                          cases hS : validateObjIdArg objId with
                          | error e =>
                            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                              resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                              syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hT, hV, hS, hLab]
                          | ok vScId =>
                            simp only [hIdle, hNt, hT, hV, hLab, Bool.not_true, Bool.false_eq_true,
                              ↓reduceIte]
                            apply RefusalCarrying.ofCheckedExact_eq
                            · intro hA
                              simp only [dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC,
                                syscallLookupCap, syscallResolveCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                                hTg, hNt, hT, hV, hS, hLab, Bool.false_eq_true, ↓reduceIte,
                                SchedContextOps.schedContextBind_of_admitted _ _ _ hA]
                            · intro hA
                              simp only [dispatchInvocationBy, hTgt, schedContextBindLabelGate, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC,
                                syscallLookupCap, syscallResolveCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                                hTg, hNt, hT, hV, hS, hLab, Bool.false_eq_true, ↓reduceIte,
                                schedContextBind_of_refused hA]
                  | _ => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, schedContextBindLabelGate,
                    resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                    syscallResolveCap, hRes, hL, hIdle, hRight, hTg]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case schedContextUnbindObject =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      rw [callerExtraCapAddrK_eq]
      cases hX : callerExtraCapAddr? st tid xc 0 with
      | none =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
          schedContextBindArgsOf, hX]
      | some tcbCPtr =>
        have hD : schedContextBindArgsOf st tid xc = .ok { tcbCPtr := tcbCPtr } := by
          simp [schedContextBindArgsOf, hX]
        dsimp only
        cases hC : st.getTcb? tid with
        | none =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
            hD, hC]
        | some callerTcb =>
          dsimp only
          rw [lookupSlotK_eq]
          cases hRes : lookupSlot callerTcb tcbCPtr st with
          | error e =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
              hD, hC, syscallLookupCap, syscallResolveCap, KernelError.lookupRefused_word, syscallLookupArgumentCap, KernelError.argumentCapRefusal, KernelError.forArgumentCap, hRes]
          | ok ref =>
            obtain ⟨cnode, slot⟩ := ref
            dsimp only
            cases hL : SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
            | none =>
              simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread,
                hD, hC, syscallLookupCap, syscallResolveCap, syscallLookupArgumentCap, KernelError.forArgumentCap, hRes, hL]
            | some tcbCap =>
              dsimp only
              by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject tcbCap = true
              · simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt,
                  resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, KernelError.forArgumentCap,
                  syscallResolveCap, hRes, hL, hIdle]
              · have hRight : Capability.admitsRight tcbCap none = true := rfl
                · cases hTg : tcbCap.target with
                  | object tcbObjId =>
                    cases hNt : st.getNotification? tcbObjId with
                    | some ntfn =>
                      cases hS : validateObjIdArg objId with
                      | error e =>
                        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt,
                          resolveSchedContextBindNotificationCode, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                          syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hS]
                      | ok vScId =>
                        simp only [hIdle, hNt, Bool.false_eq_true, ↓reduceIte]
                        apply RefusalCarrying.ofCheckedExact_eq
                        · intro hA
                          simp only [dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, hD, hC,
                            syscallResolveCap, syscallLookupCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                            hTg, hNt, hS, Bool.false_eq_true, ↓reduceIte, SeLe4n.ObjId.ofNat_val,
                            SchedContextOps.schedContextUnbindNotificationObject_of_admitted _ _ _ hA]
                        · intro hA
                          simp only [dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, hD, hC,
                            syscallResolveCap, syscallLookupCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                            hTg, hNt, hS, Bool.false_eq_true, ↓reduceIte, SeLe4n.ObjId.ofNat_val,
                            schedContextUnbindNotificationObject_of_refused hA]
                    | none =>
                      cases hT : st.getTcb? (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                      | none =>
                        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt,
                          resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                          syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hT]
                      | some _ =>
                        cases hV : validateThreadIdArg (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) with
                        | error e =>
                          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt,
                            resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                            syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hT, hV]
                        | ok vThreadId =>
                          cases hS : validateObjIdArg objId with
                          | error e =>
                            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt,
                              resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                              syscallResolveCap, hRes, hL, hIdle, hRight, hTg, hNt, hT, hV, hS]
                          | ok vScId =>
                            simp only [hIdle, hNt, hT, hV, Bool.false_eq_true,
                              ↓reduceIte]
                            refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
                            · intro hA
                              obtain ⟨sgi, hU⟩ :=
                                SchedContextOps.schedContextUnbindThreadObjectOnCore_of_admitted st
                                  vScId vThreadId.val executingCore hA
                              simp only [dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC,
                              syscallLookupCap, syscallResolveCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                              hTg, hNt, hT, hV, hS, Bool.false_eq_true, ↓reduceIte, hU]
                            · intro hRf
                              simp only [dispatchInvocationBy, hTgt, resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC,
                              syscallLookupCap, syscallResolveCap, SyscallGate.lookupSlot_mk, syscallLookupArgumentCap, hRes, hL, hIdle, hRight,
                              hTg, hNt, hT, hV, hS, Bool.false_eq_true, ↓reduceIte,
                                SchedContextOps.schedContextUnbindThreadObjectOnCore_of_refused st
                                  vScId vThreadId.val executingCore hRf]
                  | _ => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt,
                    resolveSchedContextBindNotificationCode, resolveSchedContextBindThread, hD, hC, syscallLookupCap, syscallLookupArgumentCap, 
                    syscallResolveCap, hRes, hL, hIdle, hRight, hTg]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case schedContextUnbind =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hS : validateObjIdArg objId with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hS]
      | ok vScId =>
        dsimp only
        refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
        · intro hA
          obtain ⟨sgi, hU⟩ := SchedContextOps.schedContextUnbindAllOnCore_of_admitted st vScId
            executingCore hA
          simp only [dispatchInvocationBy, hTgt, hS, hU]
        · intro hRf
          simp only [dispatchInvocationBy, hTgt, hS,
            SchedContextOps.schedContextUnbindAllOnCore_of_refused st vScId executingCore hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case schedContextConsumed =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hL : objectReadWriteLabelAdmits ctx objId tid with
      | false =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL]
      | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hS : validateObjIdArg objId with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL, hS]
      | ok vScId =>
        dsimp only
        refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
        · intro hA
          simp only [dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL, ↓reduceIte, hS,
            schedContextConsumedOnCore_of_admitted _ _ _ hA]
        · intro hRf
          simp only [dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL, ↓reduceIte, hS,
            schedContextConsumedOnCore_of_refused _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case schedContextYieldTo =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hL : objectReadWriteLabelAdmits ctx objId tid with
      | false =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL]
      | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hS : validateObjIdArg objId with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL, hS]
      | ok vScId =>
        dsimp only
        refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
        · intro hA
          simp only [dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL, ↓reduceIte, hS,
            SchedContextOps.schedContextYieldToOnCore_of_admitted _ _ _ hA]
        · intro hRf
          simp only [dispatchInvocationBy, hTgt, objectReadWriteLabelGate, hL, ↓reduceIte, hS,
            SchedContextOps.schedContextYieldToOnCore_of_refused _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case irqHandlerAck =>
    cases hTgt : cap.target
    case irqHandler line =>
      dsimp only
      apply RefusalCarrying.ofCheckedExact_eq
      · intro hA
        rw [Architecture.wordToNatSmall_of_deviceInterruptLineWord hA]
        rw [Architecture.deviceInterruptLineWord_eq] at hA
        simp only [dispatchInvocationBy, hTgt, Architecture.irqHandlerAck, hA, ↓reduceIte]
      · intro hA
        rw [Architecture.deviceInterruptLineWord_eq] at hA
        simp only [dispatchInvocationBy, hTgt, irqHandlerAck_of_refused hA]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case irqControlGet =>
    cases hTgt : cap.target
    case irqControl =>
      dsimp only
      cases hD : decodeIrqControlGetArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, irqControlGetFromCap, hD]
      | ok args =>
        dsimp only
        rw [callerExtraCapAddrK_eq]
        cases hX : callerExtraCapAddr? st tid xc 0 with
        | none => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, irqControlGetFromCap, hD, hX]
        | some rootAddr =>
        dsimp only
        cases hL : irqControlLineRefusal st args.line with
        | some e =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, irqControlGetFromCap, hD, hX, hL]
        | none =>
          dsimp only
          rw [resolveIssuingSlotsAtK_eq]
          cases hR : resolveIssuingSlotsAt tid capAddr rootAddr args.dstIndex args.dstDepth st with
          | error e =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, irqControlGetFromCap, hD, hX, hL,
              hR]
          | ok pr =>
            obtain ⟨src, ⟨dc, ds⟩⟩ := pr
            dsimp only
            apply RefusalCarrying.ofCheckedExact_eq
            · intro hA
              simp only [dispatchInvocationBy, hTgt, irqControlGetFromCap, hD, hX, hL, hR,
                irqControlGet_of_admitted hA]
              rfl
            · intro hA
              simp only [dispatchInvocationBy, hTgt, irqControlGetFromCap, hD, hX, hL, hR,
                irqControlGet_of_refused (control := src) hL hA]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case irqHandlerSetNotification =>
    cases hTgt : cap.target
    case irqHandler line =>
      dsimp only
      simp only [irqNodeIdW_eq, ← irqHandlerSetNotificationAdmitted_eq_ofNode,
        ← irqHandlerSetNotificationBindAt_eq_ofNode, ← irqHandlerSetNotificationRefusalAt_eq_ofNode]
      rw [callerExtraCapAddrK_eq]
      cases hX : callerExtraCapAddr? st tid xc 0 with
      | none =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, irqHandlerSetNotificationFromCap,
          irqHandlerSetNotificationArgsOf, hX]
      | some ntfnCPtr =>
        have hD : irqHandlerSetNotificationArgsOf st tid xc = .ok { notificationCPtr := ntfnCPtr } := by
          simp [irqHandlerSetNotificationArgsOf, hX]
        dsimp only
        rw [resolveCallerCapSlotK_eq]
        cases hR : resolveCallerCapSlot tid ntfnCPtr (some .write) st with
        | error e =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, irqHandlerSetNotificationFromCap,
            hD, hR, KernelError.argumentCapRefusal]
        | ok r =>
          obtain ⟨src, ncap, oid⟩ := r
          obtain ⟨_, _, _, hLk, _, _⟩ :=
            resolveCallerCapSlot_ok tid ntfnCPtr (some .write) st src ncap oid hR
          dsimp only
          apply RefusalCarrying.ofCheckedRefusing_eq
          · intro hA
            simp only [dispatchInvocationBy, hTgt, irqHandlerSetNotificationFromCap, hD, hR,
              irqHandlerSetNotification_of_admitted hLk hA]
          · intro _ e hE
            simp only [dispatchInvocationBy, hTgt, irqHandlerSetNotificationFromCap, hD, hR,
              irqHandlerSetNotification_of_refusalAt hLk hE]
          · intro hA hNo
            rw [irqHandlerSetNotificationAdmitted_of_refusalAt_none hNo] at hA
            cases hA
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case irqHandlerClear => simp [invocationPreemptible] at hO
  case tcbBindNotification =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      rw [callerExtraCapAddrK_eq]
      cases hX : callerExtraCapAddr? st tid xc 0 with
      | none => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbBindNotificationArgsOf, hX]
      | some ntfnCPtr =>
        have hD : tcbBindNotificationArgsOf st tid xc = .ok { notificationCPtr := ntfnCPtr } := by
          simp [tcbBindNotificationArgsOf, hX]
        dsimp only
        cases hC : st.getTcb? tid with
        | none => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC]
        | some callerTcb =>
          dsimp only
          rw [lookupSlotK_eq]
          cases hRes : lookupSlot callerTcb ntfnCPtr st with
          | error e =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
              KernelError.lookupRefused_word, hRes]
          | ok ref =>
            obtain ⟨cnode, slot⟩ := ref
            dsimp only
            cases hL : SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
            | none =>
              simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
                hRes, hL]
            | some ntfnCap =>
              dsimp only
              by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject ntfnCap = true
              · simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
                  hRes, hL, hIdle]
              · cases hTg : ntfnCap.target with
                | object notifId =>
                  cases hN : st.getNotification? notifId with
                  | none =>
                    simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
                      hRes, hL, hIdle, hTg, hN]
                  | some ntfn =>
                    by_cases hRight : ntfnCap.hasRight .read = true
                    · by_cases hG : notificationFlowGate ctx notifId
                          (⟨objId.word⟩ : SeLe4n.ThreadId) = true
                      · simp only [hIdle, hRight, hN, hG, Bool.false_eq_true, ↓reduceIte]
                        apply RefusalCarrying.ofCheckedRefusing_eq
                        · intro hA
                          simp only [dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
                            SyscallGate.lookupSlot_mk, hRes, hL, hIdle, hRight, hTg, hN,
                            Bool.false_eq_true, ↓reduceIte, bindNotificationChecked, hG,
                            bindNotification_of_inPlace _ _ _ hA]
                        · intro _ e hE
                          simp only [dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
                            SyscallGate.lookupSlot_mk, hRes, hL, hIdle, hRight, hTg, hN,
                            Bool.false_eq_true, ↓reduceIte, bindNotificationChecked, hG,
                            bindNotification_of_refusalAt hE]
                        · intro hA hNo
                          rw [bindNotificationInPlace_of_refusalAt_none hNo] at hA
                          cases hA
                      · simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC,
                          resolveBindNotificationCap, hRes, hL, hIdle,
                          hTg, hN, hRight, bindNotificationChecked, hG]
                    · simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
                        hRes, hL, hIdle, hTg, hN, hRight]
                | _ => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hC, resolveBindNotificationCap,
                    hRes, hL, hIdle, hTg]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbUnbindNotification =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      apply RefusalCarrying.ofCheckedRefusing_eq
      · intro hA
        simp only [dispatchInvocationBy, hTgt, unbindNotification_of_admitted _ _ hA]
      · intro _ e hE
        simp only [dispatchInvocationBy, hTgt, unbindNotification_of_refusalAt hE]
      · intro hA hNo
        rw [unbindNotificationAdmitted_of_refusalAt_none hNo] at hA
        cases hA
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case cspaceMove =>
    cases hTgt : cap.target
    case object cnodeId =>
      dsimp only
      cases hD : decodeCSpaceMoveArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        dsimp only
        rw [resolveCallerCNodeOpSlotsK_eq, resolveCNodeOpSlotsK_eq]
        cases hR : resolveCNodeOpSlots tid
            cap args.destIndex args.destDepth
            (callerExtraCapAddr? st tid xc 0) args.srcIndex args.srcDepth st with
        | error e =>
          simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hR]
          cases cnodeInvoked cnodeId st <;> rfl
        | ok p =>
          obtain ⟨⟨sc, ss⟩, ⟨dc, ds⟩⟩ := p
          dsimp only [cspaceMoveAdmittedAt, cspaceMovePerformAt]
          rw [show cnodeInvoked cnodeId st = true from
            cnodeInvoked_of_resolveCNodeOpSlots_ok hR hTgt]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hK : dispatchInvocationBy ctx .cspaceMove capAddr xc layout regs tid executingCore
              cap st = cspaceMoveChecked ctx ⟨sc, ss⟩ ⟨dc, ds⟩ st := by
            simp only [dispatchInvocationBy, hTgt, hD, cnodeInvoked,
              cnodeInvoked_of_resolveCNodeOpSlots_ok hR hTgt, hR, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]
          apply RefusalCarrying.ofCheckedRefusing_eq
          · intro hA
            simp only [Bool.and_eq_true] at hA
            rw [hK]
            simp only [cspaceMoveChecked, hA.1, ↓reduceIte, cspaceMove_of_admitted hA.2]
          · intro _ e hE
            rw [hK]
            by_cases hF : securityFlowsTo (ctx.objectLabelOf sc) (ctx.objectLabelOf dc) = true
            · simp only [hF, ↓reduceIte] at hE
              simp only [cspaceMoveChecked, hF, ↓reduceIte]
              exact cspaceMove_of_refusalAt hE
            · simp only [hF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hE
              simp only [cspaceMoveChecked, hF, Bool.false_eq_true, ↓reduceIte, hE]
          · intro hA hN
            exfalso
            by_cases hF : securityFlowsTo (ctx.objectLabelOf sc) (ctx.objectLabelOf dc) = true
            · simp only [hF, ↓reduceIte] at hN
              simp [hF, cspaceMoveAdmitted_of_refusalAt_none hN] at hA
            · simp [hF] at hN
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case cspaceDelete => simp [invocationPreemptible] at hO
  case cspaceRevoke => simp [invocationPreemptible] at hO
  case mintReplyCap =>
    cases hTgt : cap.target
    case object cnodeId =>
      dsimp only
      cases hD : decodeMintReplyCapArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        by_cases hAbs : mintReplyCapSourceAbsent cnodeId args.srcSlot st = true
        · simp only [hAbs, ↓reduceIte, RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD,
            cnodeInvoked_of_mintReplyCapSourceAbsent hAbs, Bool.not_true, Bool.false_eq_true,
            mintReplyCapWithCdt_of_sourceAbsent hAbs]
        simp only [Bool.not_eq_true] at hAbs
        simp only [hAbs, Bool.false_eq_true, ↓reduceIte]
        apply RefusalCarrying.ofCheckedRefusing_eq
        · intro hA
          dsimp only [mintReplyCapAdmittedAt, mintReplyCapPerformAt] at hA ⊢
          simp only [dispatchInvocationBy, hTgt, hD, cnodeInvoked_of_mintReplyCapAdmitted hA,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, mintReplyCapWithCdt_of_admitted hA]
        · intro _ e hE
          cases hI : cnodeInvoked cnodeId st
          · have hL := lookupSlotCap_none_of_not_cnodeInvoked (slot := args.srcSlot) hI
            simp only [mintReplyCapRefusalAt, hL, cspaceLookupRefusalAt, hI, Bool.false_eq_true,
              ↓reduceIte, Option.some.injEq] at hE
            simp only [dispatchInvocationBy, hTgt, hD, hI, Bool.not_false, ↓reduceIte, hE]
          · simp only [dispatchInvocationBy, hTgt, hD, hI, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact mintReplyCapWithCdt_of_refusalAt hE
        · intro hA hN
          have := mintReplyCapRefusalAt_isSome hA
          rw [hN] at this; cases this
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case vspaceMap =>
    cases hTgt : cap.target
    case object oid =>
      dsimp only
      cases hD : decodePageMapArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok words =>
        dsimp only
        rw [callerExtraCapAddrK_eq]
        cases hX : callerExtraCapAddr? st tid xc 0 with
        | none => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX]
        | some rootCPtr =>
        dsimp only
        rw [resolvePageMapOperandsK_eq]
        cases hO : resolvePageMapOperands tid capAddr rootCPtr
            cap words st with
        | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hO]
        | ok pr =>
          obtain ⟨rootId, args⟩ := pr
          dsimp only
          rw [resolveVSpaceMapFrameK_eq]
          cases hRs : resolveVSpaceMapFrame tid args st with
          | error e =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hO,
              vspaceMapOrRemapFromFrameCap, hRs]
          | ok triple =>
            obtain ⟨frameSlot, frameCap, frame⟩ := triple
            dsimp only
            split
            · next hLive =>
              cases hRf : vspaceRemapRefusal st args frameCap frame with
              | error e =>
                simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hO,
                  vspaceMapOrRemapFromFrameCap_of_remapRefused tid executingCore args st
                    frameSlot frameCap frame e hRs hLive hRf]
              | ok u =>
                cases u
                dsimp only
                obtain ⟨_, _, _, _, _, _, r, hRA⟩ := resolvePageMapOperands_ok hO
                simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hO,
                  vspaceMapOrRemapFromFrameCap_of_remapAdmitted tid executingCore args st
                    frameSlot frameCap frame rootId hRs hLive hRf
                    (vspaceUnmapAdmittedAt_of_remap hRA hLive hRf)]
            · next hLive =>
              have hLive' : capabilityMappingLive st frameCap = false := by simpa using hLive
              cases hFA : frameMappingAdmissible frameCap frame args.perms with
              | error e =>
                simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hO,
                  vspaceMapOrRemapFromFrameCap_of_frameRefused tid executingCore args st
                    frameSlot frameCap frame e hRs hLive' hFA]
              | ok u =>
                cases u
                dsimp only
                split
                · next hC =>
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
                  simp only [Architecture.asidWalkRefused_eq, RefusalCarrying.ofKernel,
                    dispatchInvocationBy, hTgt, hD, hX, hO,
                    vspaceMapOrRemapFromFrameCap_of_walkRefused tid executingCore args st
                      frameSlot frameCap frame hRs hLive' hFA hC.1 hC.2]
                · next hC =>
                  have hC' : (args.vaddr.inUserWindow &&
                      !Architecture.asidTranslationReady st args.asid args.vaddr) = false := by
                    simpa using hC
                  apply RefusalCarrying.ofCheckedRefusing_eq
                  · intro hA
                    simp only [dispatchInvocationBy, hTgt, hD, hX, hO,
                      vspaceMapOrRemapFromFrameCap_of_admitted tid executingCore args st frameSlot
                        frameCap frame rootId hRs (by
                          have hWin := hA
                          simp only [vspaceMapAdmittedAt, Bool.and_eq_true] at hWin
                          simpa [hWin.1.1.1.1.1.1.1.1.1.1.2] using hC') hA]
                  · intro _ e hE
                    simp only [dispatchInvocationBy, hTgt, hD, hX, hO, vspaceMapOrRemapFromFrameCap, hRs,
                      hLive', Bool.false_eq_true, ↓reduceIte, hFA, hC',
                      vspaceMapFromFrameCap_of_freshRefusalAt hRs hFA hLive' hE]
                  · intro hA hNo
                    obtain ⟨_, _, _, _, _, _, r, hRA⟩ := resolvePageMapOperands_ok hO
                    rw [vspaceMapAdmittedAt_of_freshRefusalAt_none hFA hLive' hRA hNo] at hA
                    cases hA
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case vspaceUnmap =>
    cases hTgt : cap.target
    case object _ =>
      dsimp only
      rw [resolveCallerCapSlotK_eq]
      cases hR : resolveCallerCapSlot tid capAddr (operationRequiredRight .vspaceUnmap) st with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hR]
      | ok triple =>
        obtain ⟨⟨cnode, slot⟩, _, _⟩ := triple
        simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hR,
          vspaceUnmapFrameCap_eq_teardownAt]
        split
        · next hA => rw [vspaceUnmapFrameCap_eq_performAt executingCore cnode slot st hA]
        · next hA =>
          rw [vspaceUnmapFrameCap_eq_refusedAt executingCore cnode slot st
            (Bool.eq_false_iff.2 hA)]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case vspaceCleanData | vspaceInvalidateData | vspaceCleanInvalidateData
      | vspaceUnifyInstruction =>
    cases hTgt : cap.target
    case object rootId =>
      dsimp only
      cases hD : decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        dsimp only
        apply RefusalCarrying.ofCheckedExact_eq
        · intro hA
          simp only [dispatchInvocationBy, hTgt, hD, Architecture.vspaceFlush_of_admitted hA]
        · intro hA
          simp only [dispatchInvocationBy, hTgt, hD, Architecture.vspaceFlush_of_refused hA]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case pageCleanData | pageInvalidateData | pageCleanInvalidateData | pageUnifyInstruction =>
    cases hTgt : cap.target
    case object frameId =>
      dsimp only
      cases hD : decodeCacheFlushArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        dsimp only
        apply RefusalCarrying.ofCheckedExact_eq
        · intro hA
          simp only [dispatchInvocationBy, hTgt, hD, Architecture.pageFlush_of_admitted hA]
        · intro hA
          simp only [dispatchInvocationBy, hTgt, hD, Architecture.pageFlush_of_refused hA]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case pageGetAddress =>
    cases hTgt : cap.target
    case object frameId =>
      dsimp only
      cases hL : objectReadLabelAdmits ctx frameId tid with
      | false =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadLabelGate, hL]
      | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
      · intro hA
        simp only [dispatchInvocationBy, hTgt, objectReadLabelGate, hL, ↓reduceIte,
          Architecture.pageGetAddressOnCore_of_admitted _ _ _ hA]
      · intro hRf
        simp only [dispatchInvocationBy, hTgt, objectReadLabelGate, hL, ↓reduceIte,
          Architecture.pageGetAddressOnCore_of_refused _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case untypedDescribe =>
    cases hTgt : cap.target
    case object utId =>
      dsimp only
      cases hL : objectReadLabelAdmits ctx utId tid with
      | false => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadLabelGate, hL]
      | true =>
        simp only [ite_true]
        refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
        · intro hA
          simp only [dispatchInvocationBy, hTgt, objectReadLabelGate, hL, ↓reduceIte,
            Lifecycle.ObjectQueries.untypedDescribeOnCore_of_admitted _ _ _ _ hA]
        · intro hRf
          simp only [dispatchInvocationBy, hTgt, objectReadLabelGate, hL, ↓reduceIte,
            Lifecycle.ObjectQueries.untypedDescribeOnCore_of_refused _ _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case cnodeSlotOccupied =>
    cases hTgt : cap.target
    case object cnodeId =>
      dsimp only
      cases hD : decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
      | error e =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadLabelGateAfter, hD]
      | ok args =>
        dsimp only
        cases hL : objectReadLabelAdmits ctx cnodeId tid with
        | false =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, objectReadLabelGateAfter,
            objectReadLabelGate, hD, hL]
        | true =>
          simp only [ite_true]
          refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
          · intro hA
            simp only [dispatchInvocationBy, hTgt, objectReadLabelGateAfter, objectReadLabelGate,
              hL, hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore_of_admitted _ _ _ _ hA]
          · intro hRf
            simp only [dispatchInvocationBy, hTgt, objectReadLabelGateAfter, objectReadLabelGate,
              hL, hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore_of_refused _ _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbReadRegisters =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodeReadRegistersArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hD]
      | ok args =>
        dsimp only
        cases hL : tcbReadRegistersLabelAdmits ctx tid ⟨objId.word⟩ with
        | false =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hD, hL]
        | true =>
        simp only [ite_true]
        cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hL, hD, hT]
        | ok vT =>
          dsimp only
          refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
          · intro hA
            simp only [dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hL, hD, hT,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              TcbRegistersChecked.readRegistersOnCore_of_admitted _ _ _ _ hA]
          · intro hRf
            simp only [dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hL, hD, hT,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              TcbRegistersChecked.readRegistersOnCore_of_refused _ _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbWriteRegisters =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodeWriteRegistersArgsBy (msgRegOfFile layout regs)
          (Lifecycle.TcbRegisters.messageLengthOf st tid
            (Architecture.RegisterDecode.msgInfoWordLength (readRegWord regs layout.msgInfoReg))) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hD]
      | ok args =>
        dsimp only
        cases hL : tcbRegistersLabelAdmits ctx tid ⟨objId.word⟩ with
        | false =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hD, hL]
        | true =>
        simp only [ite_true]
        cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hL, hD, hT]
        | ok vT =>
          dsimp only
          refine RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ ?_ ?_
          · intro hA
            simp only [dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hL, hD, hT,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              TcbRegistersChecked.writeRegistersOnCore_of_admitted _ _ _ _ hA]
          · intro hRf
            simp only [dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hL, hD, hT,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              TcbRegistersChecked.writeRegistersOnCore_of_refused _ _ _ _ hRf]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case tcbCopyRegisters =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD0 : decodeCopyRegistersArgsBy (msgRegOfFile layout regs) with
      | error e =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hD0,
          copyRegistersArm]
      | ok args0 =>
      dsimp only
      rw [callerExtraCapAddrK_eq]
      cases hX0 : callerExtraCapAddr? st tid xc 0 with
      | none =>
        simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hX0,
          hD0, copyRegistersArmR_eq,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      | some srcCPtr0 =>
      dsimp only
      rw [resolveCallerCapObjectK_eq]
      cases hRs0 : resolveCallerCapObject tid srcCPtr0 (some .read) st with
      | error e =>
        simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hX0,
          hD0, hRs0, copyRegistersArmR_eq,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      | ok pr0 =>
        obtain ⟨_, srcId0⟩ := pr0
        dsimp only
        cases hL : tcbCopyRegistersLabelAdmits ctx tid ⟨srcId0.word⟩ ⟨objId.word⟩ with
        | false =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, tcbRegistersLabelGate, hX0,
            hD0, hRs0, hL]
        | true =>
          simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt,
            tcbRegistersLabelGate, hX0, hD0, hRs0, hL, copyRegistersArmR_eq,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case pageTableMap =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodePageTableMapArgsBy (msgRegOfFile layout regs) with
      | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD]
      | ok args =>
        dsimp only
        rw [callerExtraCapAddrK_eq]
        cases hX : callerExtraCapAddr? st tid xc 0 with
        | none => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX]
        | some rootCPtr =>
        dsimp only
        rw [resolveCallerCapObjectK_eq]
        cases hRs : resolveCallerCapObject tid rootCPtr (some .write) st with
        | error e => simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hRs,
            KernelError.argumentCapRefusal]
        | ok pr =>
          obtain ⟨_, rootId⟩ := pr
          dsimp only
          split
          · next hP =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hRs,
              pageTableMap_of_recordedAt (vaddr := args.vaddr) hP]
          split
          · next hP =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hRs,
              pageTableMap_of_pastUserTopAt hP]
          · apply RefusalCarrying.ofCheckedRefusing_eq
            · intro hA
              simp only [dispatchInvocationBy, hTgt, hD, hX, hRs,
                pageTableMap_of_admitted objId rootId args.vaddr st hA]
            · intro _ e hE
              simp only [dispatchInvocationBy, hTgt, hD, hX, hRs, pageTableMap_of_refusalAt hE]
            · intro hA hNo
              rw [pageTableMapAdmitted_of_refusalAt_none hNo] at hA
              cases hA
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case pageTableUnmap =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      apply RefusalCarrying.ofCheckedRefusing_eq
      · intro hA
        simp only [dispatchInvocationBy, hTgt, pageTableUnmap_of_admitted objId st hA]
      · intro _ e hE
        simp only [dispatchInvocationBy, hTgt, pageTableUnmap_of_refusalAt hE]
      · intro hA hNo
        unfold pageTableUnmapAdmittedAt at hA
        unfold pageTableUnmapRefusalAt at hNo
        cases hT : st.getPageTable? objId <;> simp [hT] at hA hNo
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case asidPoolAssign =>
    cases hTgt : cap.target
    case asidPool pool =>
      dsimp only
      rw [callerExtraCapAddrK_eq]
      cases hX : callerExtraCapAddr? st tid xc 0 with
      | none =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidPoolAssignLabelGate,
          asidPoolAssignFromCap, hX]
      | some rootCPtr =>
      dsimp only
      rw [resolveCallerCapObjectK_eq]
      cases hRs : resolveCallerCapObject tid rootCPtr (some .write) st with
      | error e =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidPoolAssignLabelGate,
          asidPoolAssignFromCap, hX, hRs, KernelError.argumentCapRefusal]
      | ok pr =>
        obtain ⟨_, rootId⟩ := pr
        dsimp only
        unfold RefusalCarrying.ofCheckedThen
        by_cases hAd : (asidPoolAssignLabelAdmits ctx pool rootId &&
            Architecture.asidPoolAssignAdmitted pool rootId st) = true
        · rw [ite_eq_left hAd]
          simp only [Bool.and_eq_true] at hAd
          obtain ⟨root, hC⟩ := Architecture.asidPoolAssignChecks_of_admitted hAd.2
          simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidPoolAssignLabelGate,
            asidPoolAssignFromCap, hX, hRs, hC, hAd.1, ↓reduceIte,
            Architecture.asidPoolAssign_of_admitted hAd.2]
        rw [ite_eq_right hAd]
        cases hC : Architecture.asidPoolAssignChecks pool rootId st with
        | error e =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidPoolAssignLabelGate,
            asidPoolAssignFromCap, Architecture.asidPoolAssign, hX, hRs, hC]
        | ok p =>
          obtain ⟨root, a⟩ := p
          dsimp only
          cases hL : asidPoolAssignLabelAdmits ctx pool rootId with
          | false =>
            simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidPoolAssignLabelGate, hX,
              hRs, hC, hL]
          | true =>
            exact absurd (by rw [hL, Architecture.asidPoolAssignAdmitted_of_checks hC]; rfl) hAd
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  case asidControlMakePool =>
    cases hTgt : cap.target
    case asidControl =>
      dsimp only
      cases hD : decodeAsidControlMakePoolArgsBy (msgRegOfFile layout regs) with
      | error e =>
        simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidControlMakePoolFromCap, hD]
      | ok args =>
        dsimp only
        rw [callerExtraCapAddrK_eq]
        cases hX : callerExtraCapAddr? st tid xc 0 with
        | none =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidControlMakePoolFromCap, hD, hX]
        | some utAddr =>
        dsimp only
        rw [callerExtraCapAddrK_eq]
        cases hY : callerExtraCapAddr? st tid xc 1 with
        | none =>
          simp [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, asidControlMakePoolFromCap, hD,
            hX, hY]
        | some rootAddr =>
        dsimp only
        rw [resolveIssuingSlotsAtK_eq]
        cases hR : resolveIssuingSlotsAt tid utAddr rootAddr args.dstIndex args.dstDepth st with
        | error e =>
          simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hY,
            asidControlMakePoolFromCap_of_walkRefused hR]
        | ok pr =>
          obtain ⟨parent, dst⟩ := pr
          dsimp only
          cases hA : Architecture.asidControlMakePoolAdmitted parent dst st with
          | true =>
            have hA' : Architecture.asidControlMakePoolAdmittedAt parent.cnode parent.slot
                dst.cnode dst.slot st = true := hA
            simp only [hA', ↓reduceIte, RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt, hD, hX, hY,
              asidControlMakePoolFromCap_of_admitted hR hA]
            rfl
          | false =>
            have hA' : Architecture.asidControlMakePoolAdmittedAt parent.cnode parent.slot
                dst.cnode dst.slot st = false := hA
            simp only [hA', Bool.false_eq_true, ↓reduceIte, RefusalCarrying.ofKernel,
              dispatchInvocationBy, hTgt, hD, hX, hY, asidControlMakePoolFromCap_of_refused hR hA]
            rfl
    all_goals simp only [RefusalCarrying.ofKernel, dispatchInvocationBy, hTgt]
  all_goals rfl

/-- WS-SX SX53.3 part 2 (D94): **every invocation arm agrees with its
specification**: the specification itself, refusals reporting the state they
were handed, except that the delete loop's arms answer an internal code with the
state the specification commits where the loop stopped
(`dispatchInvocationByR_eq_of_ordinary` for every other arm). -/
theorem dispatchInvocationByR_agrees (ctx : LabelingContext) (sid : OperationId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability)
    (st : SystemState) :
    RefusalCarrying.Agrees st
      (dispatchInvocationByR ctx sid capAddr xc layout regs tid executingCore cap st)
      (dispatchInvocationBy ctx sid capAddr xc layout regs tid executingCore cap st) := by
  cases hP : invocationPreemptible sid
  · exact RefusalCarrying.agrees_of_eq
      (dispatchInvocationByR_eq_of_ordinary ctx sid capAddr xc layout regs tid executingCore cap st hP)
  unfold dispatchInvocationByR
  cases sid <;> simp only [invocationPreemptible, Bool.false_eq_true] at hP
  -- The retype is routed past the invocation dispatch: both sides refuse it.
  case untypedRetype => left; rfl
  case tcbSetSpace =>
    cases hTgt : cap.target
    case object objId =>
      dsimp only
      cases hD : decodeSetSpaceArgsBy (msgRegOfFile layout regs) with
      | error e => left; simp [dispatchInvocationBy, hTgt, hD]
      | ok args =>
        cases hT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
        | error e => left; simp [dispatchInvocationBy, hTgt, hD, hT]
        | ok vT =>
          dsimp only
          rw [resolveSetSpaceK_eq]
          cases hR : resolveSetSpace tid xc args st with
          | error e => left; simp [dispatchInvocationBy, hTgt, hD, hT, hR]
          | ok ids =>
            obtain ⟨cnSrc, vrSrc, fhSrc⟩ := ids
            try dsimp only
            apply RefusalCarrying.ofCheckedRunRefusing_agrees
            · intro hA
              simp only [dispatchInvocationBy, hTgt, hD, hT, hR, copyThreadSpacesZombie_of_admitted hA]
              exact copyThreadSpacesZombieRunR_agrees _ _ _ _ _ _ _ _ _ _ _
            · intro hA
              simp only [dispatchInvocationBy, hTgt, hD, hT, hR, copyThreadSpacesZombie, hA,
                Bool.false_eq_true, ↓reduceIte, copyThreadSpaces_of_refused hA]
    all_goals (left; simp only [dispatchInvocationBy, hTgt])
  case irqHandlerClear =>
    cases hTgt : cap.target
    case irqHandler lineW =>
      dsimp only
      simp only [irqNodeAddrW_eq]
      apply RefusalCarrying.ofCheckedRunRefusing_agrees
      · intro hA
        have hF : cspaceDeleteFinalisingAdmitted (irqNodeAddr lineW.toNat) st = true :=
          cspaceDeleteFinalisingAdmitted_of_cnodeInvoked hA
        have hA' : cnodeInvoked (irqNodeId lineW.toNat) st = true := hA
        simp only [dispatchInvocationBy, hTgt, irqHandlerClear, hA', Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, cspaceDeleteSlotZombie_of_admitted hF]
        unfold zombieDeleteRunR; rw [zombieDeleteRunK_eq]
        exact RefusalCarrying.agrees_deleteRun _ _ rfl
      · intro hA
        have hA' : cnodeInvoked (irqNodeId lineW.toNat) st = false := hA
        simp only [dispatchInvocationBy, hTgt, irqHandlerClear, hA', Bool.not_false, ↓reduceIte]
    all_goals (left; simp only [dispatchInvocationBy, hTgt])
  case cspaceDelete =>
    cases hTgt : cap.target
    case object cnodeId =>
      dsimp only
      cases hD : decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
      | error e => left; simp [dispatchInvocationBy, hTgt, hD]
      | ok args =>
        apply RefusalCarrying.ofCheckedRunRefusing_agrees
        · intro hA
          have hF : cspaceDeleteFinalisingAdmitted { cnode := cnodeId, slot := args.targetSlot } st =
              true := cspaceDeleteFinalisingAdmitted_of_cnodeInvoked hA
          simp only [dispatchInvocationBy, hTgt, hD, hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            cspaceDeleteSlotZombie_of_admitted hF]
          unfold zombieDeleteRunR; rw [zombieDeleteRunK_eq]
          exact RefusalCarrying.agrees_deleteRun _ _ rfl
        · intro hA
          simp only [dispatchInvocationBy, hTgt, hD, hA, Bool.not_false, ↓reduceIte]
    all_goals (left; simp only [dispatchInvocationBy, hTgt])
  case cspaceRevoke =>
    cases hTgt : cap.target
    case object cnodeId =>
      dsimp only
      cases hD : decodeCSpaceDeleteArgsBy (msgRegOfFile layout regs) with
      | error e => left; simp [dispatchInvocationBy, hTgt, hD]
      | ok args =>
        apply RefusalCarrying.ofCheckedRunRefusing_agrees
        · intro hA
          simp only [dispatchInvocationBy, hTgt, hD, cnodeInvoked_of_lookupSlotCap hA, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, cspaceRevokeCdtFinalising_of_admitted hA]
          rw [cspaceRevokeRunR_eq]
          exact RefusalCarrying.agrees_deleteRun _ _ rfl
        · intro hA
          have hL : SystemState.lookupSlotCap st ⟨cnodeId, args.targetSlot⟩ = none := by
            unfold cspaceRevokeAdmitted at hA; simpa using hA
          cases hI : cnodeInvoked cnodeId st
          · simp only [dispatchInvocationBy, hTgt, hD, hI, Bool.not_false, ↓reduceIte,
              cspaceLookupRefusalAt, Bool.false_eq_true]
          · simp only [dispatchInvocationBy, hTgt, hD, hI, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              cspaceLookupRefusalAt, cspaceRevokeCdtFinalising, hL]
            unfold cnodeInvoked at hI
            cases hC : st.getCNode? cnodeId with
            | none => rw [hC] at hI; cases hI
            | some _ => rfl
    all_goals (left; simp only [dispatchInvocationBy, hTgt])

/-- A routed invocation's arm behind the operand check: the gate's type and
right (`operationInvokeTyped`), then `dispatchInvocationBy` reading the caller's own
registers.  Its taint step is the identity (`applySyscallTaintAfter_routed`), so
there is none. -/
@[inline] def invocationOperandArmR (ctx : LabelingContext) (sid : OperationId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (regs : RegisterFile) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !operationTargetAccepted sid st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight (operationRequiredRight sid) then
          dispatchInvocationByR ctx sid capAddr xc SeLe4n.arm64DefaultLayout regs tid
            executingCore cap st
        else .error (operationMissingRightError sid, st)

/-- `dispatchSyscallChecked` for a routed invocation, its operand address, syscall
and arguments read from the caller's register file (`dispatchInvocationCheckedR_agrees`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchInvocationCheckedR (ctx : LabelingContext) (sid : OperationId)
    (capAddr : SeLe4n.CPtr) (regs : RegisterFile) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (invocationOperandArmR ctx sid capAddr xc regs tid executingCore)

theorem dispatchInvocationCheckedR_agrees (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (regs : RegisterFile) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (hRouted : routedInvocation decoded.operation = true)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : truncationMinimum decoded.operation ≤ decoded.msgInfo.length)
    (hInfo : decoded.operation = .tcbWriteRegisters →
      decoded.msgInfo.length = Architecture.RegisterDecode.msgInfoWordLength
        (readRegWord regs SeLe4n.arm64DefaultLayout.msgInfoReg)) (st : SystemState) :
    RefusalCarrying.Agrees st
      (dispatchInvocationCheckedR ctx decoded.operation decoded.capAddr regs tid executingCore
        (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st)
      (dispatchSyscallChecked ctx decoded tid executingCore st) := by
  obtain ⟨-, -, hNotYield⟩ := routedInvocation_classic _ hRouted
  apply dispatchOperandCheckedR_agrees_at ctx decoded tid executingCore _ hNotYield st
    (hNR := fun h => by rw [h] at hRouted; cases hRouted)
  intro tcb ref _ hRef
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (fun h => by rw [h] at hRouted; cases hRouted),
    operationInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef,
    applySyscallTaintAfter_routed st tid decoded hRouted]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · left; rfl
  · simp only [invocationOperandArmR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]; left; rfl
    · by_cases hType : operationTargetAccepted decoded.operation st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; left; rfl
      replace hType : operationTargetAccepted decoded.operation st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight (operationRequiredRight decoded.operation) = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]
        rw [operationExtraCapCount_of_routedInvocation hRouted]
        have hA := dispatchInvocationByR_agrees ctx decoded.operation decoded.capAddr
          decoded.msgInfo.extraCaps SeLe4n.arm64DefaultLayout regs tid executingCore cap st
        rw [← dispatchWithCapChecked_eq_invocationBy ctx decoded SeLe4n.arm64DefaultLayout regs
          tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := operationRequiredRight decoded.operation }
          cap st hRouted hRegs hLen hInfo] at hA
        revert hA
        rcases dispatchWithCapChecked ctx decoded tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := operationRequiredRight decoded.operation }
          cap st with _ | ⟨⟨⟩, _⟩ <;> exact id
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]
        left; rfl

/-! ## The scheduling-context configure

WS-ZA ZA5.2.  A configure carries five argument words, one more than the
layout's message registers: the fifth (WS-SX SX6.4: seL4's flags word) is overflow
slot 0 of the caller's IPC buffer, read at the entry (`ipcBufferReadMrK`) and
handed here as the word `w`.  Its taint step is the identity and its rights are
checked in the classic order, as a routed invocation's are.  WS-ZA ZA6.4: the
invoked capability is a core's scheduling control and the context is extra
capability 0 (WS-SX SX6.4; read before any word, as seL4-MCS's
`decodeSchedControl_ConfigureFlags` does, through `callerExtraCapAddrK` in the
refusal-carrying form), resolved by `resolveSchedControlConfigureTarget` (by the
refusal-carrying form through its continuation form
`resolveSchedControlConfigureTargetK`, which allocates nothing) before any write. -/

/-- `dispatchWithCapChecked`'s configure arm, its arguments read from the
register file `regs` through `layout` and then the overflow word `w`
(`dispatchWithCapChecked_eq_configureBy`). -/
@[inline] noncomputable def dispatchConfigureBy (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w : UInt64) (tid : SeLe4n.ThreadId) (xc len : Nat) (cap : Capability) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  match cap.target with
  | .schedControl coreW =>
    let core := coreW.toNat
    match callerExtraCapAddr? st tid xc 0 with
    | none => .error .truncatedMessage
    | some scCPtr =>
    match resolveSchedControlConfigureTarget tid core scCPtr len st with
    | .error e => .error e
    | .ok vScId =>
      match decodeSchedContextConfigureArgsCheckedBy (msgRegOfFileThen layout regs w) with
      | .error e => .error e
      | .ok args =>
        if hCore : core < SeLe4n.Kernel.Concurrency.numCores then
          SchedContextOps.schedControlConfigure ⟨core, hCore⟩ vScId args.budget args.period
            args.extraRefills args.badge args.flags st
        else .error (.invalidCapability 0)
  | _ => .error (.invalidCapability 0)

theorem dispatchWithCapChecked_eq_configureBy (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w : UInt64) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (gate : SyscallGate) (cap : Capability) (st : SystemState)
    (h : decoded.operation = .schedContextConfigure)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (layout.msgRegs.map (readReg regs) ++ #[(⟨w⟩ : RegValue)]) 5)
    (hLen : 5 ≤ decoded.msgInfo.length) :
    dispatchWithCapChecked ctx decoded tid executingCore gate cap st =
      dispatchConfigureBy layout regs w tid decoded.msgInfo.extraCaps
        (truncationMinimum .schedContextConfigure) cap st := by
  have hDec := decodeSchedContextConfigureArgsChecked_eq_by layout regs w decoded hRegs hLen
  have hRes := fun core scCPtr (s : SystemState) =>
    resolveSchedControlConfigureTarget_len_of_le tid core scCPtr s hLen
  rcases decoded with ⟨capAddr, msgInfo, sid, msgRegs, inlineCount, overflowCount⟩
  simp only at h
  subst h
  cases hTgt : cap.target <;>
    simp only [dispatchWithCapChecked, dispatchCapabilityOnly, dispatchConfigureBy, hTgt, hDec, hRes]
  all_goals rfl

/-- `dispatchConfigureBy`, refusal-carrying: the checks read first
(`schedControlConfigureAdmitted`) and the state handed to the in-slot write
alone (`schedControlConfigurePerform`), the move of a context homed on another
core among them; a refused configure answers the refusal read in place
(`schedControlConfigureRefusalAt`), so no operation runs
(`dispatchConfigureByR_eq`). -/
@[inline] def dispatchConfigureByR (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w : UInt64) (tid : SeLe4n.ThreadId) (xc len : Nat) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
  match cap.target with
  | .schedControl coreW =>
    -- The control's core, by word: a word past the core count reads as the
    -- count, which every check below refuses as it refuses the word, so no
    -- number is made of a full-width word (`dispatchConfigureByR_eq`).
    let core := if wordLtNat coreW SeLe4n.Kernel.Concurrency.numCores then wordToNatSmall coreW
      else SeLe4n.Kernel.Concurrency.numCores
    callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun scCPtr =>
    resolveSchedControlConfigureTargetK tid core scCPtr len st
      (fun e => .error (e, st))
      (fun vScId =>
      match decodeSchedContextConfigureArgsCheckedBy (msgRegOfFileThen layout regs w) with
      | .error e => .error (e, st)
      | .ok args =>
        if hCore : core < SeLe4n.Kernel.Concurrency.numCores then
          RefusalCarrying.ofCheckedExact
            (SchedContextOps.schedControlConfigureAdmitted st ⟨core, hCore⟩ vScId args.budget
              args.period args.extraRefills args.badge args.flags)
            (fun st => SchedContextOps.schedControlConfigurePerform st ⟨core, hCore⟩ vScId
              args.budget args.period args.extraRefills args.badge args.flags)
            (fun st => SchedContextOps.schedControlConfigureRefusalAt st ⟨core, hCore⟩ vScId
              args.budget args.period) st
        else .error (.invalidCapability 0, st))
  | _ => .error (.invalidCapability 0, st)

theorem dispatchConfigureByR_eq (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w : UInt64) (tid : SeLe4n.ThreadId) (xc len : Nat) (cap : Capability) (st : SystemState) :
    dispatchConfigureByR layout regs w tid xc len cap st =
      RefusalCarrying.ofKernel (dispatchConfigureBy layout regs w tid xc len cap) st := by
  unfold dispatchConfigureByR
  simp only [RefusalCarrying.ofKernel, dispatchConfigureBy]
  cases cap.target with
  | schedControl coreW =>
    dsimp only
    by_cases hw : coreW.toNat < SeLe4n.Kernel.Concurrency.numCores
    · rw [ite_eq_left ((wordLtNat_iff _ _).mpr hw),
        wordToNatSmall_eq (by have := SeLe4n.Kernel.Concurrency.numCores_lt_word32; omega)]
      generalize coreW.toNat = core
      rw [callerExtraCapAddrK_eq]
      cases callerExtraCapAddr? st tid xc 0 with
      | none => rfl
      | some scCPtr =>
      dsimp only
      rw [resolveSchedControlConfigureTargetK_eq]
      cases resolveSchedControlConfigureTarget tid core scCPtr len st with
      | error e => rfl
      | ok vScId =>
        dsimp only
        cases decodeSchedContextConfigureArgsCheckedBy (msgRegOfFileThen layout regs w) with
        | error e => rfl
        | ok args =>
          dsimp only
          by_cases hCore : core < SeLe4n.Kernel.Concurrency.numCores
          · simp only [dite_eq_left hCore]
            rw [RefusalCarrying.ofCheckedExact_eq _ _ _ _ _ (fun hA =>
              SchedContextOps.schedControlConfigure_of_admitted _ _ _ _ _ _ _ _ hA) (fun hA =>
              SchedContextOps.schedControlConfigure_of_refused _ _ _ _ _ _ _ _ hA)]
            rfl
          · simp only [dite_eq_right hCore]
    · -- Both cores are past the count: every check refuses them alike.
      have hwL : wordLtNat coreW SeLe4n.Kernel.Concurrency.numCores = false := by
        cases h : wordLtNat coreW SeLe4n.Kernel.Concurrency.numCores
        · rfl
        · exact absurd ((wordLtNat_iff _ _).mp h) hw
      rw [ite_eq_right (by simp [hwL])]
      rw [callerExtraCapAddrK_eq]
      cases callerExtraCapAddr? st tid xc 0 with
      | none => rfl
      | some scCPtr =>
      dsimp only
      rw [resolveSchedControlConfigureTargetK_eq,
        resolveSchedControlConfigureTarget_core_past (Nat.lt_irrefl _) hw]
      cases resolveSchedControlConfigureTarget tid coreW.toNat scCPtr len st with
      | error e => rfl
      | ok vScId =>
        dsimp only
        cases decodeSchedContextConfigureArgsCheckedBy (msgRegOfFileThen layout regs w) with
        | error e => rfl
        | ok args =>
          dsimp only
          simp only [dite_eq_right (Nat.lt_irrefl _), dite_eq_right hw]
  | _ => rfl


/-- A configure's taint step leaves the state as its arm left it. -/
theorem applySyscallTaintAfter_configure (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .schedContextConfigure)
    (preEpoch : Nat) (preLength : Nat) (preTaint : TaintMap)
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength preTaint post =
      post := by
  simp only [applySyscallTaintAfter, syscallTaintPlan, h, contentFlowClass,
    operationRecordsDeclassification, Bool.false_eq_true, ↓reduceIte, applyOrigination,
    applyTaintStep, List.foldl, List.filter]

/-- The configure's arm behind the operand check: the gate's type and right,
then `dispatchConfigureByR`. -/
@[inline] def configureOperandArmR (regs : RegisterFile) (w : UInt64) (tid : SeLe4n.ThreadId)
    (xc : Nat) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !operationTargetAccepted .schedContextConfigure st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight (operationRequiredRight .schedContextConfigure) then
          dispatchConfigureByR SeLe4n.arm64DefaultLayout regs w tid xc
            (truncationMinimum .schedContextConfigure) cap st
        else .error (operationMissingRightError .schedContextConfigure, st)

/-- `dispatchSyscallChecked` for a configure whose fifth word is `w`
(`dispatchConfigureCheckedR_eq`). -/
@[inline] noncomputable def dispatchConfigureCheckedR (capAddr : SeLe4n.CPtr) (regs : RegisterFile)
    (w : UInt64) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat) :
    RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc (configureOperandArmR regs w tid xc)

theorem dispatchConfigureCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (regs : RegisterFile) (w : UInt64)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.operation = .schedContextConfigure)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs) ++ #[(⟨w⟩ : RegValue)]) 5)
    (hLen : 5 ≤ decoded.msgInfo.length) :
    dispatchConfigureCheckedR decoded.capAddr regs w tid executingCore (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) := by
  have hNotYield : decoded.operation ≠ .yield := by
    rw [hSid]; exact fun h => OperationId.noConfusion h
  have hXc : operationExtraCapCount .schedContextConfigure decoded.msgInfo.extraCaps =
      decoded.msgInfo.extraCaps := rfl
  apply dispatchOperandCheckedR_eq ctx decoded tid executingCore _ hNotYield
    (hNR := by rw [hSid]; decide)
  intro st tcb ref _ hRef
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hSid]; decide), RefusalCarrying.ofKernel, 
    operationInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef,
    applySyscallTaintAfter_configure st tid decoded hSid]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [configureOperandArmR, hSid]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : operationTargetAccepted .schedContextConfigure st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : operationTargetAccepted .schedContextConfigure st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight (operationRequiredRight .schedContextConfigure) = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]
        rw [dispatchConfigureByR_eq, hXc]
        simp only [RefusalCarrying.ofKernel]
        rw [← dispatchWithCapChecked_eq_configureBy ctx decoded SeLe4n.arm64DefaultLayout regs w
          tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := operationRequiredRight .schedContextConfigure }
          cap st hSid hRegs hLen]
        rcases dispatchWithCapChecked ctx decoded tid executingCore _ cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-! ## The CNode copy

A CNode copy carries five argument words, seL4's: the two slots' index and
depth, then the rights word, overflow slot 0 of the caller's IPC buffer, read
at the entry and handed here as the word `w`.  Its source root is extra
capability 0, the address the caller's message names (`callerExtraCapAddr?`,
the count `xc`).  Its taint step is the identity and its rights are checked in
the classic order. -/

/-- `dispatchWithCapChecked`'s CNode-copy arm, its arguments read from the
register file `regs` through `layout` and then the overflow word `w`
(`dispatchWithCapChecked_eq_copyBy`). -/
noncomputable def dispatchCopyBy (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (w : UInt64) (cap : Capability)
    (st : SystemState) : Except KernelError (Unit × SystemState) :=
  match cap.target with
  | .object cnodeId =>
    match decodeCSpaceCopyArgsBy (msgRegOfFileThen layout regs w) with
    | .error e => .error e
    | .ok args =>
      if !cnodeInvoked cnodeId st then .error .objectNotFound else
      match resolveCNodeOpSlots tid cap args.destIndex args.destDepth
          (callerExtraCapAddr? st tid xc 0) args.srcIndex args.srcDepth st with
      | .error e => .error e
      | .ok (src, dst) => cspaceCopyChecked ctx src dst args.rights st
  | _ => .error (.invalidCapability 0)

theorem dispatchWithCapChecked_eq_copyBy (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w : UInt64) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (gate : SyscallGate) (cap : Capability) (st : SystemState)
    (h : decoded.operation = .cspaceCopy)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (layout.msgRegs.map (readReg regs) ++ #[(⟨w⟩ : RegValue)]) 5)
    (hLen : 5 ≤ decoded.msgInfo.length) :
    dispatchWithCapChecked ctx decoded tid executingCore gate cap st =
      dispatchCopyBy ctx tid decoded.msgInfo.extraCaps layout regs w cap st := by
  have hDec := decodeCSpaceCopyArgs_eq_by layout regs w decoded hRegs hLen
  rcases decoded with ⟨capAddr, msgInfo, sid, msgRegs, inlineCount, overflowCount⟩
  simp only at h
  subst h
  cases hTgt : cap.target <;>
    simp only [dispatchWithCapChecked, dispatchCapabilityOnly, dispatchCopyBy, hTgt, hDec]
  all_goals rfl

/-- `dispatchCopyBy`, refusal-carrying: the slots resolved, then the checks read
first (the flow check and `cspaceCopyAdmittedAt`) and the state handed to the
write alone (`cspaceCopyPerformAt`); a refusal is in the state handed in
(`dispatchCopyByR_eq`). -/
@[inline] def dispatchCopyByR (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (w : UInt64) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
  match cap.target with
  | .object cnodeId =>
    match decodeCSpaceCopyArgsBy (msgRegOfFileThen layout regs w) with
    | .error e => .error (e, st)
    | .ok args =>
      if !cnodeInvoked cnodeId st then .error (.objectNotFound, st) else
      resolveCallerCNodeOpSlotsK st tid xc cap args.destIndex args.destDepth
        args.srcIndex args.srcDepth
        (fun e => .error (e, st))
        (fun srcCNode srcSlot dstCNode dstSlot =>
          RefusalCarrying.ofCheckedRefusing
            (securityFlowsTo (ctx.objectLabelOf srcCNode) (ctx.objectLabelOf dstCNode) &&
              cspaceCopyAdmittedAt srcCNode srcSlot dstCNode dstSlot args.rights st)
            (fun st => cspaceCopyPerformAt srcCNode srcSlot dstCNode dstSlot args.rights st)
            (fun st =>
              if securityFlowsTo (ctx.objectLabelOf srcCNode) (ctx.objectLabelOf dstCNode) then
                cspaceCopyRefusalAt srcCNode srcSlot dstCNode dstSlot args.rights st
              else some .flowDenied) st)
  | _ => .error (.invalidCapability 0, st)

theorem dispatchCopyByR_eq (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (w : UInt64) (cap : Capability)
    (st : SystemState) :
    dispatchCopyByR ctx tid xc layout regs w cap st =
      RefusalCarrying.ofKernel (dispatchCopyBy ctx tid xc layout regs w cap) st := by
  unfold dispatchCopyByR
  cases hT : cap.target with
  | object cnodeId =>
    dsimp only
    cases hD : decodeCSpaceCopyArgsBy (msgRegOfFileThen layout regs w) with
    | error e => simp [RefusalCarrying.ofKernel, dispatchCopyBy, hT, hD]
    | ok args =>
      dsimp only
      rw [resolveCallerCNodeOpSlotsK_eq, resolveCNodeOpSlotsK_eq]
      cases hR : resolveCNodeOpSlots tid cap args.destIndex args.destDepth
          (callerExtraCapAddr? st tid xc 0) args.srcIndex args.srcDepth st with
      | error e =>
        simp only [RefusalCarrying.ofKernel, dispatchCopyBy, hT, hD, hR]
        cases cnodeInvoked cnodeId st <;> rfl
      | ok p =>
        obtain ⟨⟨sc, ss⟩, ⟨dc, ds⟩⟩ := p
        dsimp only [cspaceCopyAdmittedAt, cspaceCopyPerformAt]
        rw [show cnodeInvoked cnodeId st = true from
          cnodeInvoked_of_resolveCNodeOpSlots_ok hR hT]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hK : dispatchCopyBy ctx tid xc layout regs w cap st =
            cspaceCopyChecked ctx ⟨sc, ss⟩ ⟨dc, ds⟩ args.rights st := by
          simp only [dispatchCopyBy, hT, hD, cnodeInvoked,
            cnodeInvoked_of_resolveCNodeOpSlots_ok hR hT, hR, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
        apply RefusalCarrying.ofCheckedRefusing_eq
        · intro hA
          simp only [Bool.and_eq_true] at hA
          rw [hK]
          simp only [cspaceCopyChecked, hA.1, ↓reduceIte, cspaceCopy_of_admitted hA.2]
        · intro _ e hE
          rw [hK]
          by_cases hF : securityFlowsTo (ctx.objectLabelOf sc) (ctx.objectLabelOf dc) = true
          · simp only [hF, ↓reduceIte] at hE
            simp only [cspaceCopyChecked, hF, ↓reduceIte]
            exact cspaceCopy_of_refusalAt hE
          · simp only [hF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hE
            simp only [cspaceCopyChecked, hF, Bool.false_eq_true, ↓reduceIte, hE]
        · intro hA hN
          exfalso
          by_cases hF : securityFlowsTo (ctx.objectLabelOf sc) (ctx.objectLabelOf dc) = true
          · simp only [hF, Bool.true_and] at hA
            simp only [hF, ↓reduceIte] at hN
            have hS := cspaceCopyRefusalAt_isSome (srcCNode := sc) (srcSlot := ss)
              (dstCNode := dc) (dstSlot := ds) (mask := args.rights) (st := st) hA
            rw [hN] at hS; cases hS
          · simp [hF] at hN
  | _ => simp [RefusalCarrying.ofKernel, dispatchCopyBy, hT]

/-- A CNode copy's taint step leaves the state as its arm left it. -/
theorem applySyscallTaintAfter_cspaceCopy (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .cspaceCopy)
    (preEpoch : Nat) (preLength : Nat) (preTaint : TaintMap)
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength preTaint post =
      post := by
  simp only [applySyscallTaintAfter, syscallTaintPlan, h, contentFlowClass,
    operationRecordsDeclassification, Bool.false_eq_true, ↓reduceIte, applyOrigination,
    applyTaintStep, List.foldl, List.filter]

/-- The CNode copy's arm behind the operand check: the gate's type and right,
then `dispatchCopyByR`. -/
@[inline] def copyOperandArmR (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (regs : RegisterFile) (w : UInt64) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !operationTargetAccepted .cspaceCopy st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight (operationRequiredRight .cspaceCopy) then
          dispatchCopyByR ctx tid xc SeLe4n.arm64DefaultLayout regs w cap st
        else .error (operationMissingRightError .cspaceCopy, st)

/-- `dispatchSyscallChecked` for a CNode copy whose fifth word is `w`
(`dispatchCopyCheckedR_eq`). -/
@[inline] noncomputable def dispatchCopyCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (regs : RegisterFile) (w : UInt64) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc (copyOperandArmR ctx tid xc regs w)

theorem dispatchCopyCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (regs : RegisterFile) (w : UInt64)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.operation = .cspaceCopy)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs) ++ #[(⟨w⟩ : RegValue)]) 5)
    (hLen : 5 ≤ decoded.msgInfo.length) :
    dispatchCopyCheckedR ctx decoded.capAddr regs w tid executingCore (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) := by
  have hNotYield : decoded.operation ≠ .yield := by
    rw [hSid]; exact fun h => OperationId.noConfusion h
  have hXc : operationExtraCapCount .cspaceCopy decoded.msgInfo.extraCaps =
      decoded.msgInfo.extraCaps := rfl
  apply dispatchOperandCheckedR_eq ctx decoded tid executingCore _ hNotYield
    (hNR := by rw [hSid]; decide)
  intro st tcb ref _ hRef
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hSid]; decide), RefusalCarrying.ofKernel,
    operationInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef,
    applySyscallTaintAfter_cspaceCopy st tid decoded hSid]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [copyOperandArmR, hSid]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : operationTargetAccepted .cspaceCopy st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : operationTargetAccepted .cspaceCopy st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight (operationRequiredRight .cspaceCopy) = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]
        rw [dispatchCopyByR_eq, hXc]
        simp only [RefusalCarrying.ofKernel]
        rw [← dispatchWithCapChecked_eq_copyBy ctx decoded SeLe4n.arm64DefaultLayout
          regs w tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := operationRequiredRight .cspaceCopy }
          cap st hSid hRegs hLen]
        rcases dispatchWithCapChecked ctx decoded tid executingCore _ cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-! ## The CNode mint

A CNode mint carries six argument words, seL4's: a copy's five (the two slots'
index and depth, and the rights word, overflow slot 0) and the badge, overflow
slot 1 of the caller's IPC buffer, read at the entry and handed here as the
words `w0` and `w1`.  Its source root is extra capability 0, as a copy's.  Its
taint step is the identity and its rights are checked in the classic order.
The rights are the request masked by the source capability's
(`mintMaskedRights`, seL4's `maskCapRights`), so a mint never refuses a mask. -/

/-- `dispatchWithCapChecked`'s CNode-mint arm, its arguments read from the
register file `regs` through `layout` and then the overflow words `w0` and `w1`
(`dispatchWithCapChecked_eq_mintBy`). -/
noncomputable def dispatchMintBy (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (w0 w1 : UInt64) (cap : Capability)
    (st : SystemState) : Except KernelError (Unit × SystemState) :=
  match cap.target with
  | .object cnodeId =>
    match decodeCSpaceMintArgsBy (msgRegOfFileThenTwo layout regs w0 w1) with
    | .error e => .error e
    | .ok args =>
      if !cnodeInvoked cnodeId st then .error .objectNotFound else
      match resolveCNodeOpSlots tid cap args.destIndex args.destDepth
          (callerExtraCapAddr? st tid xc 0) args.srcIndex args.srcDepth st with
      | .error e => .error e
      | .ok (src, dst) =>
        let badge : Option SeLe4n.Badge :=
          if args.badge.word = 0 then none else some args.badge
        cspaceMintChecked ctx src dst (mintMaskedRights st src args.rights) badge st
  | _ => .error (.invalidCapability 0)

theorem dispatchWithCapChecked_eq_mintBy (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w0 w1 : UInt64) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (gate : SyscallGate) (cap : Capability) (st : SystemState)
    (h : decoded.operation = .cspaceMint)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (layout.msgRegs.map (readReg regs) ++ #[(⟨w0⟩ : RegValue), ⟨w1⟩]) 6)
    (hLen : 6 ≤ decoded.msgInfo.length) :
    dispatchWithCapChecked ctx decoded tid executingCore gate cap st =
      dispatchMintBy ctx tid decoded.msgInfo.extraCaps layout regs w0 w1 cap st := by
  have hDec := decodeCSpaceMintArgs_eq_by layout regs w0 w1 decoded hRegs hLen
  rcases decoded with ⟨capAddr, msgInfo, sid, msgRegs, inlineCount, overflowCount⟩
  simp only at h
  subst h
  cases hTgt : cap.target <;>
    simp only [dispatchWithCapChecked, dispatchCapabilityOnly, dispatchMintBy, hTgt, hDec]
  all_goals rfl

/-- `dispatchMintBy`, refusal-carrying: the slots resolved, then the checks read
first (the flow check and `cspaceMintAdmittedAt`) and the state handed to the
write alone (`cspaceMintPerformAt`); a refusal is in the state handed in
(`dispatchMintByR_eq`). -/
@[inline] def dispatchMintByR (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (w0 w1 : UInt64) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
  match cap.target with
  | .object cnodeId =>
    match decodeCSpaceMintArgsBy (msgRegOfFileThenTwo layout regs w0 w1) with
    | .error e => .error (e, st)
    | .ok args =>
      if !cnodeInvoked cnodeId st then .error (.objectNotFound, st) else
      resolveCallerCNodeOpSlotsK st tid xc cap args.destIndex args.destDepth
        args.srcIndex args.srcDepth
        (fun e => .error (e, st))
        (fun srcCNode srcSlot dstCNode dstSlot =>
          if securityFlowsTo (ctx.objectLabelOf srcCNode) (ctx.objectLabelOf dstCNode) &&
              cspaceMintDataRefused ⟨srcCNode, srcSlot⟩
                (mintMaskedRights st ⟨srcCNode, srcSlot⟩ args.rights) args.badge.word st
          then .error (.illegalState, st) else
          RefusalCarrying.ofCheckedRefusing
            (securityFlowsTo (ctx.objectLabelOf srcCNode) (ctx.objectLabelOf dstCNode) &&
              cspaceMintAdmittedAt srcCNode srcSlot dstCNode dstSlot
                (mintMaskedRights st ⟨srcCNode, srcSlot⟩ args.rights) args.badge st)
            (fun st' => cspaceMintPerformAt srcCNode srcSlot dstCNode dstSlot
                (mintMaskedRights st ⟨srcCNode, srcSlot⟩ args.rights) args.badge st')
            (fun st' =>
              if securityFlowsTo (ctx.objectLabelOf srcCNode) (ctx.objectLabelOf dstCNode) then
                cspaceMintRefusalAt srcCNode srcSlot dstCNode dstSlot
                  (mintMaskedRights st ⟨srcCNode, srcSlot⟩ args.rights) args.badge.word st'
              else some .flowDenied) st)
  | _ => .error (.invalidCapability 0, st)

theorem dispatchMintByR_eq (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (w0 w1 : UInt64) (cap : Capability)
    (st : SystemState) :
    dispatchMintByR ctx tid xc layout regs w0 w1 cap st =
      RefusalCarrying.ofKernel (dispatchMintBy ctx tid xc layout regs w0 w1 cap) st := by
  unfold dispatchMintByR
  cases hT : cap.target with
  | object cnodeId =>
    dsimp only
    cases hD : decodeCSpaceMintArgsBy (msgRegOfFileThenTwo layout regs w0 w1) with
    | error e => simp [RefusalCarrying.ofKernel, dispatchMintBy, hT, hD]
    | ok args =>
      dsimp only
      rw [resolveCallerCNodeOpSlotsK_eq, resolveCNodeOpSlotsK_eq]
      cases hR : resolveCNodeOpSlots tid cap args.destIndex args.destDepth
          (callerExtraCapAddr? st tid xc 0) args.srcIndex args.srcDepth st with
      | error e =>
        simp only [RefusalCarrying.ofKernel, dispatchMintBy, hT, hD, hR]
        cases cnodeInvoked cnodeId st <;> rfl
      | ok p =>
        obtain ⟨⟨sc, ss⟩, ⟨dc, ds⟩⟩ := p
        dsimp only [cspaceMintAdmittedAt, cspaceMintPerformAt]
        rw [show cnodeInvoked cnodeId st = true from
          cnodeInvoked_of_resolveCNodeOpSlots_ok hR hT]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hRef : (securityFlowsTo (ctx.objectLabelOf sc) (ctx.objectLabelOf dc) &&
            cspaceMintDataRefused ⟨sc, ss⟩ (mintMaskedRights st ⟨sc, ss⟩ args.rights)
              args.badge.word st) = true
        · rw [ite_eq_left hRef]
          simp only [Bool.and_eq_true] at hRef
          have hR2 := hRef.2
          rw [← mintDataWord_ofRegister] at hR2
          simp only [RefusalCarrying.ofKernel, dispatchMintBy, hT, hD, cspaceMintChecked,
            hRef.1, ↓reduceIte, cnodeInvoked, cnodeInvoked_of_resolveCNodeOpSlots_ok hR hT, hR,
            Bool.not_true, Bool.false_eq_true, cspaceMintWithCdt_of_dataRefused hR2]
        rw [ite_eq_right hRef]
        have hK : dispatchMintBy ctx tid xc layout regs w0 w1 cap st =
            cspaceMintChecked ctx ⟨sc, ss⟩ ⟨dc, ds⟩ (mintMaskedRights st ⟨sc, ss⟩ args.rights)
              (if args.badge.word = 0 then none else some args.badge) st := by
          simp only [dispatchMintBy, hT, hD, cnodeInvoked,
            cnodeInvoked_of_resolveCNodeOpSlots_ok hR hT, hR, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
        apply RefusalCarrying.ofCheckedRefusing_eq
        · intro hA
          simp only [Bool.and_eq_true] at hA
          have hA2 := hA.2
          rw [← mintDataWord_ofRegister] at hA2
          rw [hK]
          simp only [cspaceMintChecked, hA.1, ↓reduceIte, cspaceMintWithCdt_of_admitted hA2]
        · intro _ e hE
          rw [hK]
          by_cases hF : securityFlowsTo (ctx.objectLabelOf sc) (ctx.objectLabelOf dc) = true
          · simp only [hF, ↓reduceIte] at hE
            rw [← mintDataWord_ofRegister] at hE
            simp only [cspaceMintChecked, hF, ↓reduceIte]
            exact cspaceMintWithCdt_of_refusalAt hE
          · simp only [hF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hE
            simp only [cspaceMintChecked, hF, Bool.false_eq_true, ↓reduceIte, hE]
        · intro hA hN
          exfalso
          by_cases hF : securityFlowsTo (ctx.objectLabelOf sc) (ctx.objectLabelOf dc) = true
          · simp only [hF, Bool.true_and] at hA
            simp only [hF, ↓reduceIte] at hN
            have hS := cspaceMintRefusalAt_isSome (srcCNode := sc) (srcSlot := ss)
              (dstCNode := dc) (dstSlot := ds) (badge := args.badge) (st := st) hA
            rw [hN] at hS; cases hS
          · simp [hF] at hN
  | _ => simp [RefusalCarrying.ofKernel, dispatchMintBy, hT]

/-- A CNode mint's taint step leaves the state as its arm left it. -/
theorem applySyscallTaintAfter_cspaceMint (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .cspaceMint)
    (preEpoch : Nat) (preLength : Nat) (preTaint : TaintMap)
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength preTaint post =
      post := by
  simp only [applySyscallTaintAfter, syscallTaintPlan, h, contentFlowClass,
    operationRecordsDeclassification, Bool.false_eq_true, ↓reduceIte, applyOrigination,
    applyTaintStep, List.foldl, List.filter]

/-- The CNode mint's arm behind the operand check: the gate's type and right,
then `dispatchMintByR`. -/
@[inline] def mintOperandArmR (ctx : LabelingContext) (tid : SeLe4n.ThreadId) (xc : Nat)
    (regs : RegisterFile) (w0 w1 : UInt64) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !operationTargetAccepted .cspaceMint st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight (operationRequiredRight .cspaceMint) then
          dispatchMintByR ctx tid xc SeLe4n.arm64DefaultLayout regs w0 w1 cap st
        else .error (operationMissingRightError .cspaceMint, st)

/-- `dispatchSyscallChecked` for a CNode mint whose fifth and sixth words are
`w0` and `w1` (`dispatchMintCheckedR_eq`). -/
@[inline] noncomputable def dispatchMintCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (regs : RegisterFile) (w0 w1 : UInt64) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc (mintOperandArmR ctx tid xc regs w0 w1)

theorem dispatchMintCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (regs : RegisterFile) (w0 w1 : UInt64)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.operation = .cspaceMint)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs) ++
        #[(⟨w0⟩ : RegValue), ⟨w1⟩]) 6)
    (hLen : 6 ≤ decoded.msgInfo.length) :
    dispatchMintCheckedR ctx decoded.capAddr regs w0 w1 tid executingCore (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) := by
  have hNotYield : decoded.operation ≠ .yield := by
    rw [hSid]; exact fun h => OperationId.noConfusion h
  have hXc : operationExtraCapCount .cspaceMint decoded.msgInfo.extraCaps =
      decoded.msgInfo.extraCaps := rfl
  apply dispatchOperandCheckedR_eq ctx decoded tid executingCore _ hNotYield
    (hNR := by rw [hSid]; decide)
  intro st tcb ref _ hRef
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hSid]; decide), RefusalCarrying.ofKernel,
    operationInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef,
    applySyscallTaintAfter_cspaceMint st tid decoded hSid]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [mintOperandArmR, hSid]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : operationTargetAccepted .cspaceMint st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : operationTargetAccepted .cspaceMint st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight (operationRequiredRight .cspaceMint) = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]
        rw [dispatchMintByR_eq, hXc]
        simp only [RefusalCarrying.ofKernel]
        rw [← dispatchWithCapChecked_eq_mintBy ctx decoded SeLe4n.arm64DefaultLayout
          regs w0 w1 tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := operationRequiredRight .cspaceMint }
          cap st hSid hRegs hLen]
        rcases dispatchWithCapChecked ctx decoded tid executingCore _ cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-! ## The untyped retype (WS-SX SX6.3, D9)

An untyped retype carries seL4's six argument words (the type, the size, the
destination node's index and depth, the window's offset and object count); the
last two are overflow slots 0 and 1 of the caller's IPC buffer, read at the
entry and handed here as `w0` and `w1`.  The kernel chooses each object's id
(WS-SX SX53.1, D87).
Its destination root is extra capability 0.  Its taint step is the identity and
its rights are checked in the classic order. -/

/-- `dispatchWithCapChecked`'s untyped-retype arm, its arguments read from the
register file `regs` through `layout` and then the overflow words `w0` and `w1`
(`dispatchWithCapChecked_eq_retypeBy`). -/
@[inline] noncomputable def dispatchRetypeBy (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w0 w1 : UInt64) (cap : Capability) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  match cap.target with
  | .object _ =>
    untypedRetypeFromCap tid executingCore capAddr (callerExtraCapAddr? st tid xc 0)
      (decodeUntypedRetypeArgsBy (msgRegOfFileThenTwo layout regs w0 w1)) st
  | _ => .error (.invalidCapability 0)

theorem dispatchWithCapChecked_eq_retypeBy (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w0 w1 : UInt64) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (gate : SyscallGate) (cap : Capability) (st : SystemState)
    (h : decoded.operation = .untypedRetype)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (layout.msgRegs.map (readReg regs) ++ #[(⟨w0⟩ : RegValue), ⟨w1⟩]) 6)
    (hLen : 6 ≤ decoded.msgInfo.length) :
    dispatchWithCapChecked ctx decoded tid executingCore gate cap st =
      dispatchRetypeBy tid executingCore decoded.capAddr decoded.msgInfo.extraCaps layout regs
        w0 w1 cap st := by
  have hDec := decodeUntypedRetypeArgs_eq_by layout regs w0 w1 decoded hRegs hLen
  rcases decoded with ⟨capAddr, msgInfo, sid, msgRegs, inlineCount, overflowCount⟩
  simp only at h
  subst h
  cases hTgt : cap.target <;>
    simp only [dispatchWithCapChecked, dispatchCapabilityOnly, dispatchRetypeBy, hTgt, hDec]
  all_goals rfl

/-- A retype whose reset stopped at a preemption point: the internal code
`preempted` with the state the reset reached, which the seam answers by
restarting the call. -/
@[inline] def retypeResetPreempted (s : SystemState) : DeleteRunResult := .error (.preempted, s)

/-- `dispatchRetypeBy`, refusal-carrying: the root read in continuation form
(`callerExtraCapAddrK`), the request as words (`carveRequestWordsK`), read by
the window's checks and carves (`untypedRetypeWindowRefusalCodeW`,
`untypedRetypeWindowResultCodeW`), so no request is built, and the slots in
continuation form (`resolveRetypeSlotsK`); a refusal is in the state handed in.
An admitted retype runs the reset first and answers `preempted` in the state
the reset leaves while the region is still being cleared, where the
specification commits that state (`dispatchRetypeByR_agrees`). -/
@[inline] def dispatchRetypeByR (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w0 w1 : UInt64) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
  match cap.target with
  | .object _ =>
    callerExtraCapAddrK st tid xc 0 (fun _ => .error (.truncatedMessage, st)) fun rootAddr =>
    match decodeUntypedRetypeArgsBy (msgRegOfFileThenTwo layout regs w0 w1) with
    | .error e => .error (e, st)
    | .ok args =>
      carveRequestWordsK st executingCore args.newType args.sizeBits (fun e => .error (e, st))
        (fun k n dom core =>
          resolveRetypeSlotsK tid capAddr rootAddr args.nodeIndex args.nodeDepth
            (UInt64.ofNat args.nodeOffset) (UInt64.ofNat args.numObjects) st
            (fun e => .error (e, st))
            (fun srcCnode srcSlot dstCnode dstSlot =>
              -- Every refusal of the window, read from the request's words in
              -- the state the arm was handed, before any write
              -- (`untypedRetypeWindowRefusalCodeW`); then the carves, each its
              -- own compiled admission and writes, and the draw of their ids
              -- (`untypedRetypeWindowResultCodeW`).
              -- WS-UC UC7: the loops count the count's word.
              match untypedRetypeWindowRefusalCodeW st ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩
                  k n args.numObjects (UInt64.ofNat args.numObjects) with
              | some e => .error (e, st)
              | none =>
                -- WS-UC UC8: an untyped with no derivation child is reset
                -- first, in chunks; a reset that stops at a preemption point
                -- answers `preempted` with the state it reached, and the
                -- restarted call carries on from the lowered index
                -- (`untypedRetypeInvoke`).
                untypedRetypeResetK
                  (fun st1 => .ok ((), untypedRetypeWindowResultCodeW srcCnode srcSlot dstCnode
                    dstSlot k n dom core args.numObjects (UInt64.ofNat args.numObjects) st1))
                  retypeResetPreempted ⟨srcCnode, srcSlot⟩ (carvesIntoRange k) st))
  | _ => .error (.invalidCapability 0, st)

/-- **The retype arm agrees with its specification**: refusals report the state
handed in, and a reset stopped at a preemption point answers `preempted` with
the state the specification commits. -/
theorem dispatchRetypeByR_agrees (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (layout : SyscallRegisterLayout) (regs : RegisterFile)
    (w0 w1 : UInt64) (cap : Capability) (st : SystemState) :
    RefusalCarrying.Agrees st (dispatchRetypeByR tid executingCore capAddr xc layout regs w0 w1 cap st)
      (dispatchRetypeBy tid executingCore capAddr xc layout regs w0 w1 cap st) := by
  unfold dispatchRetypeByR untypedRetypeResetK retypeResetPreempted
  cases hT : cap.target with
  | object _ =>
    dsimp only
    rw [callerExtraCapAddrK_eq]
    cases hX : callerExtraCapAddr? st tid xc 0 with
    | none => left; simp [dispatchRetypeBy, untypedRetypeFromCap, hT, hX]
    | some rootAddr =>
    dsimp only
    cases hD : decodeUntypedRetypeArgsBy (msgRegOfFileThenTwo layout regs w0 w1) with
    | error e =>
      left; simp [dispatchRetypeBy, untypedRetypeFromCap, hT, hD, hX]
    | ok args =>
      dsimp only
      rw [carveRequestWordsK_eq]
      cases hQ : carveRequestOf? st executingCore args.newType args.sizeBits with
      | error e =>
        left; simp [dispatchRetypeBy, untypedRetypeFromCap, hT, hD, hX, hQ]
      | ok req =>
        dsimp only
        have hW := decodeUntypedRetypeArgsBy_window_le hD
        unfold windowWordBound at hW
        have hN : args.numObjects < 2 ^ 64 := by omega
        rw [resolveRetypeSlotsK_eq _ _ _ _ _ _ _ _ _ _ (by omega) hN]
        cases hR : resolveRetypeSlots tid capAddr rootAddr args.nodeIndex args.nodeDepth
            args.nodeOffset args.numObjects st with
        | error e =>
          left; simp [dispatchRetypeBy, untypedRetypeFromCap, hT, hD, hX, hQ, hR]
        | ok pr =>
          obtain ⟨⟨sc, ss⟩, ⟨dc, ds⟩⟩ := pr
          dsimp only
          rw [untypedRetypeWindowRefusalCodeW_eq _ _ _ _ _ _ hN,
            untypedRetypeWindowResultCodeW_eq _ _ _ _ _ _ _ _ _ _ hN]
          rw [untypedRetypeWindowRefusalCode_eq_req st ⟨sc, ss⟩ ⟨dc, ds⟩ (.ofNat 0) executingCore
            req args.numObjects,
            untypedRetypeWindowResultCode_eq ⟨sc, ss⟩ ⟨dc, ds⟩ ⟨⟨0, by decide⟩⟩ executingCore req
              args.numObjects]
          cases hW : untypedRetypeWindowRefusal st ⟨sc, ss⟩ ⟨dc, ds⟩ req args.numObjects with
          | some e =>
            left; simp [dispatchRetypeBy, untypedRetypeFromCap, untypedRetypeInvoke, hT, hD, hX,
              hQ, hR, hW]
          | none =>
            cases hA : (carvesIntoRange req.kindWord && untypedResetClearsRegion ⟨sc, ss⟩ st) with
            | true =>
              have hP : untypedRetypeStops ⟨sc, ss⟩ req st = true := by
                unfold untypedRetypeStops; rw [hA]; rfl
              right
              refine ⟨.preempted, untypedRetypeReset ⟨sc, ss⟩ st, ?_, by simp, ?_⟩
              · simp
              · simp [dispatchRetypeBy, untypedRetypeFromCap, untypedRetypeInvoke, hT, hD, hX, hQ,
                  hR, hW, hP]
            | false =>
              cases hP0 : untypedResetPending ⟨sc, ss⟩ (untypedRetypeReset ⟨sc, ss⟩ st) with
              | false =>
                have hP : untypedRetypeStops ⟨sc, ss⟩ req st = false := by
                  unfold untypedRetypeStops; rw [hA, hP0]; rfl
                left
                simp [dispatchRetypeBy, untypedRetypeFromCap, untypedRetypeInvoke, hT, hD, hX,
                  hQ, hR, hW, hP]
              | true =>
                have hP : untypedRetypeStops ⟨sc, ss⟩ req st = true := by
                  unfold untypedRetypeStops; rw [hA, hP0]; rfl
                right
                refine ⟨.preempted, untypedRetypeReset ⟨sc, ss⟩ st, ?_, by simp, ?_⟩
                · simp
                · simp [dispatchRetypeBy, untypedRetypeFromCap, untypedRetypeInvoke, hT, hD, hX,
                    hQ, hR, hW, hP]
  | _ => left; simp [dispatchRetypeBy, hT]

/-- An untyped retype's taint step leaves the state as its arm left it. -/
theorem applySyscallTaintAfter_untypedRetype (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.operation = .untypedRetype)
    (preEpoch : Nat) (preLength : Nat) (preTaint : TaintMap)
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength preTaint post =
      post := by
  simp only [applySyscallTaintAfter, syscallTaintPlan, h, contentFlowClass,
    operationRecordsDeclassification, Bool.false_eq_true, ↓reduceIte, applyOrigination,
    applyTaintStep, List.foldl, List.filter]

/-- The untyped retype's arm behind the operand check: the gate's type and
right, then `dispatchRetypeByR`. -/
@[inline] def retypeOperandArmR (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (regs : RegisterFile) (w0 w1 : UInt64) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !operationTargetAccepted .untypedRetype st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight (operationRequiredRight .untypedRetype) then
          dispatchRetypeByR tid executingCore capAddr xc SeLe4n.arm64DefaultLayout regs w0 w1
            cap st
        else .error (operationMissingRightError .untypedRetype, st)

/-- `dispatchSyscallChecked` for an untyped retype whose fifth and sixth words
are `w0` and `w1` (`dispatchRetypeCheckedR_agrees`). -/
@[inline] noncomputable def dispatchRetypeCheckedR (capAddr : SeLe4n.CPtr) (regs : RegisterFile)
    (w0 w1 : UInt64) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (retypeOperandArmR tid executingCore capAddr xc regs w0 w1)

theorem dispatchRetypeCheckedR_agrees (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (regs : RegisterFile) (w0 w1 : UInt64)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.operation = .untypedRetype)
    (hRegs : MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs) ++
        #[(⟨w0⟩ : RegValue), ⟨w1⟩]) 6)
    (hLen : 6 ≤ decoded.msgInfo.length) (st : SystemState) :
    RefusalCarrying.Agrees st
      (dispatchRetypeCheckedR decoded.capAddr regs w0 w1 tid executingCore
        (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st)
      (dispatchSyscallChecked ctx decoded tid executingCore st) := by
  have hNotYield : decoded.operation ≠ .yield := by
    rw [hSid]; exact fun h => OperationId.noConfusion h
  have hXc : operationExtraCapCount .untypedRetype decoded.msgInfo.extraCaps =
      decoded.msgInfo.extraCaps := rfl
  apply dispatchOperandCheckedR_agrees_at ctx decoded tid executingCore _ hNotYield st
    (hNR := by rw [hSid]; decide)
  intro tcb ref _ hRef
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hSid]; decide),
    operationInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef,
    applySyscallTaintAfter_untypedRetype st tid decoded hSid]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · left; rfl
  · simp only [retypeOperandArmR, hSid]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]; left; rfl
    · by_cases hType : operationTargetAccepted .untypedRetype st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; left; rfl
      replace hType : operationTargetAccepted .untypedRetype st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight (operationRequiredRight .untypedRetype) = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte,
          Bool.false_eq_true]
        rw [hXc]
        have hA := dispatchRetypeByR_agrees tid executingCore decoded.capAddr
          decoded.msgInfo.extraCaps SeLe4n.arm64DefaultLayout regs w0 w1 cap st
        rw [← dispatchWithCapChecked_eq_retypeBy ctx decoded SeLe4n.arm64DefaultLayout
          regs w0 w1 tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr,
            requiredRight := operationRequiredRight .untypedRetype }
          cap st hSid hRegs hLen] at hA
        revert hA
        rcases dispatchWithCapChecked ctx decoded tid executingCore _ cap st with
          _ | ⟨⟨⟩, _⟩ <;> exact id
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte,
          Bool.false_eq_true]
        left; rfl

end SeLe4n.Kernel
