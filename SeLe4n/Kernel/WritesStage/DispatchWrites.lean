-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.ArmWrites
import SeLe4n.Kernel.WritesStage.IrqWrites
import SeLe4n.Kernel.WritesStage.KernelKept.Tail3

/-! # The dispatch's physical writes, counted

Every arm the checked dispatch reaches appends at most `armWriteBound` writes
to the ledger.  The count is what the entry needs, so the writes' shapes are
left unconstrained here (`anyWrite`): the writer lemmas' shape premises are
then trivial. -/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture SeLe4n.Kernel.Architecture.IpcBufferRead

namespace WritesStage

/-- No constraint on a write's shape: the dispatch bounds count only. -/
abbrev anyWrite : PhysicalWrite → Prop := fun _ => True

/-- The most physical writes one arm of the checked dispatch appends: the
ledger's capacity, `ledgerCapacity`.  A delete call ends owing at most 1,020
(`deleteLoop`), and a space change sets three slots after its delete. -/
def armWriteBound : Nat := 1024

theorem badgeAny : ∀ rtcb s i b, WritesStage anyWrite 1 s (Kernel.recordUnwrappedBadge s rtcb i b) :=
  fun rtcb s i b => recordUnwrappedBadge s rtcb i b (Nat.le_refl 1) (fun _ _ => trivial)

theorem stageAny : ∀ s tid ci, WritesStage anyWrite maxOverflowSlots s
    (Architecture.stageDeliveredMessage s tid ci) :=
  fun s tid ci => WritesStage.stageDeliveredMessage s tid ci (fun _ _ _ _ _ _ => trivial)

/-- The interrupt acknowledge unmasks its line: one mask write. -/
theorem irqHandlerAck {line : Nat} {st st' : SystemState} {u : Unit}
    (h : Architecture.irqHandlerAck line st = .ok (u, st')) : WritesStage anyWrite 1 st st' := by
  unfold Architecture.irqHandlerAck at h
  split at h
  · cases h; exact setInterruptLineMask st line false trivial
  · cases h

/-- A thread-space copy that deletes first, at the arm bound. -/
theorem copyThreadSpacesZombieArm {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    WritesStage anyWrite armWriteBound st st' :=
  (copyThreadSpacesZombie ec (fun _ _ => trivial) hW h).mono (by decide)

/-- The notification bind's arm over the unchecked bind keeps the ledger. -/
theorem tcbBindNotificationArmPlain {tid : SeLe4n.ThreadId} {xc : Nat} {tcbObjId : SeLe4n.ObjId}
    {st st' : SystemState} {u : Unit}
    (h : Kernel.tcbBindNotificationArm Kernel.bindNotification tid xc tcbObjId st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' :=
  tcbBindNotificationArm (fun hb => of_ledger_eq (LedgerKept.bindNotification_physicalWrites hb)
    (LedgerKept.bindNotification_physicalWritesDrained hb)) h

/-- A retype from its decoded arguments, refused or carved, at the arm bound. -/
theorem untypedRetypeFromCapArm {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SyscallArgDecode.UntypedRetypeArgs} {st st' : SystemState} {u : Unit}
    (h : Kernel.untypedRetypeFromCap tid ec srcAddr root? args? st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  cases args? with
  | error e =>
    unfold Kernel.untypedRetypeFromCap at h
    split at h <;> cases h
  | ok args =>
    exact (untypedRetypeFromCap h (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)).mono (by decide)

/-- ASID control's MakePool from its operands keeps the ledger. -/
theorem asidControlMakePoolFromCapArm {tid : SeLe4n.ThreadId} {ut? root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SyscallArgDecode.AsidControlMakePoolArgs} {st st' : SystemState} {u : Unit}
    (h : Kernel.asidControlMakePoolFromCap tid ut? root? args? st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.asidControlMakePoolFromCap at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · exact asidControlMakePool h
  · cases h

/-- An interrupt handler's notification set from its operands. -/
theorem irqHandlerSetNotificationFromCapArm {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {line : Nat} {args? : Except KernelError SyscallArgDecode.IrqHandlerSetNotificationArgs}
    {st st' : SystemState} {u : Unit} (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.irqHandlerSetNotificationFromCap tid ec line args? st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.irqHandlerSetNotificationFromCap at h
  split at h
  · cases h
  split at h
  · cases h
  · exact (irqHandlerSetNotification ec (fun _ _ => trivial) hW h).mono (by decide)

/-- Setting a thread's IPC buffer sets its buffer slot: one write. -/
theorem setIPCBufferPerform (ec : Concurrency.CoreId) (st : SystemState) (tid : SeLe4n.ThreadId)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (addr : SeLe4n.VAddr) :
    WritesStage anyWrite 1 st (IpcBufferValidation.setIPCBufferPerform ec st tid srcCNode srcSlot addr) := by
  unfold IpcBufferValidation.setIPCBufferPerform
  exact ((threadSlotSet ec (fun _ _ => trivial) _ _ _ _ _ _ _).trans
    (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).mono (by omega)

/-- The IPC-buffer set from a resolved source slot. -/
theorem setIPCBufferFrom {ec : Concurrency.CoreId} {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {srcCNode : SeLe4n.ObjId} {srcSlot : SeLe4n.Slot} {addr : SeLe4n.VAddr}
    (h : IpcBufferValidation.setIPCBufferFrom ec st vtid srcCNode srcSlot addr = .ok st') :
    WritesStage anyWrite 1 st st' := by
  unfold IpcBufferValidation.setIPCBufferFrom at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; exact setIPCBufferPerform _ _ _ _ _ _)

/-- The IPC-buffer set from the caller's operand, at the arm bound. -/
theorem setIPCBufferOpArm {ec : Concurrency.CoreId} {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {caller : SeLe4n.ThreadId} {cap? : Option SeLe4n.CPtr} {addr : SeLe4n.VAddr}
    (h : IpcBufferValidation.setIPCBufferOp ec st vtid caller cap? addr = .ok st') :
    WritesStage anyWrite armWriteBound st st' := by
  unfold IpcBufferValidation.setIPCBufferOp at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (setIPCBufferFrom h).mono (by decide)

/-- WS-SX SX68.1: the timeout-endpoint change sets one thread slot: one write,
at the arm bound. -/
theorem setTimeoutEndpointArm {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {src : CSpaceAddr}
    (h : Kernel.setTimeoutEndpoint ec st vtid src = .ok st') :
    WritesStage anyWrite armWriteBound st st' := by
  obtain ⟨t, -, -, rfl⟩ := setTimeoutEndpoint_ok_perform h
  exact (threadSlotSet ec (fun _ _ => trivial) _ _ _ _ _ _ _).mono (by decide)

/-- The optional suspend of a register operation keeps the ledger. -/
theorem suspendIf_ledger (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : Concurrency.CoreId) :
    (Lifecycle.TcbRegisters.suspendIf b st vtid c).physicalWrites = st.physicalWrites ∧
    (Lifecycle.TcbRegisters.suspendIf b st vtid c).physicalWritesDrained =
      st.physicalWritesDrained := by
  unfold Lifecycle.TcbRegisters.suspendIf
  split
  · cases hSus : Lifecycle.Suspend.suspendThreadOnCore st vtid c with
    | error e => exact ⟨rfl, rfl⟩
    | ok pair =>
      obtain ⟨stU, sgiU⟩ := pair
      exact ⟨LedgerKept.suspendThreadOnCore_physicalWrites hSus, LedgerKept.suspendThreadOnCore_physicalWritesDrained hSus⟩
  · exact ⟨rfl, rfl⟩

/-- ...and so does the optional restart. -/
theorem restartIf_ledger (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : Concurrency.CoreId) :
    (Lifecycle.TcbRegisters.restartIf b st vtid c).physicalWrites = st.physicalWrites ∧
    (Lifecycle.TcbRegisters.restartIf b st vtid c).physicalWritesDrained =
      st.physicalWritesDrained := by
  unfold Lifecycle.TcbRegisters.restartIf
  split
  · cases hRes : Lifecycle.Suspend.restartThreadOnCore st vtid c with
    | error e => exact ⟨rfl, rfl⟩
    | ok pair =>
      obtain ⟨stU, sgiU⟩ := pair
      exact ⟨LedgerKept.restartThreadOnCore_physicalWrites hRes, LedgerKept.restartThreadOnCore_physicalWritesDrained hRes⟩
  · exact ⟨rfl, rfl⟩

/-- A saved-register write keeps the ledger. -/
theorem writeContext_ledger (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    (Lifecycle.TcbRegisters.writeContext st tid f).physicalWrites = st.physicalWrites ∧
    (Lifecycle.TcbRegisters.writeContext st tid f).physicalWritesDrained =
      st.physicalWritesDrained := by
  unfold Lifecycle.TcbRegisters.writeContext
  exact ⟨by ledger_close, by ledger_close⟩

/-- The read's overflow values: one per register past the fourth asked for. -/
theorem readOverflowValues_length (src : SeLe4n.RegisterFile) :
    ∀ i n, (Lifecycle.TcbRegisters.readOverflowValues src i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by
    simp only [Lifecycle.TcbRegisters.readOverflowValues, List.length_cons,
      readOverflowValues_length src (i + 1) n]

/-- `ReadRegisters`'s reply of at most 256 registers appends at most the arm
bound: its overflow words. -/
theorem readRegistersReplyArm (s : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) (hn : n ≤ 256) :
    WritesStage anyWrite armWriteBound s
      (Lifecycle.TcbRegisters.readRegistersReply s caller src n) := by
  rcases Lifecycle.TcbRegisters.readRegistersReply_cases_writes s caller src n with
    e | ⟨t, g, -, e⟩
  · rw [e]; exact refl _ _ _
  · rw [e]
    have hB : (Architecture.overflowDeliveryWrites s t
        (Lifecycle.TcbRegisters.readOverflowValues src 0 (n - 4)) 0).length
          ≤ armWriteBound := by
      refine Nat.le_trans (overflowDeliveryWrites_length_le _ _ _ _) ?_
      rw [readOverflowValues_length]
      unfold armWriteBound; omega
    exact ((recordPhysicalWrites s _ hB (fun _ _ => trivial)).trans
      (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).mono (by omega)

/-- **`ReadRegisters` appends at most the arm bound**: its reply's overflow
words, at most 251 (the count is a byte). -/
theorem readRegistersOnCoreArm {vtid : SeLe4n.ValidThreadId} {args : Architecture.SyscallArgDecode.ReadRegistersArgs}
    {c : Concurrency.CoreId} {st st' : SystemState}
    (h : Lifecycle.TcbRegisters.readRegistersOnCore vtid args c st = .ok st') :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Lifecycle.TcbRegisters.readRegistersOnCore at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  have S1 : WritesStage anyWrite 0 st
      (Lifecycle.TcbRegisters.suspendIf args.suspendSource st vtid c) :=
    of_ledger_eq (suspendIf_ledger _ _ _ _).1 (suspendIf_ledger _ _ _ _).2
  exact (S1.trans (readRegistersReplyArm _ _ _ _ (by have := UInt8.toNat_lt args.count; simp at this; omega))).mono
    (by omega)

/-- `WriteRegisters` and `CopyRegisters` keep the ledger. -/
theorem writeRegistersOnCoreArm {vtid : SeLe4n.ValidThreadId} {args : Architecture.SyscallArgDecode.WriteRegistersArgs}
    {c : Concurrency.CoreId} {st st' : SystemState}
    (h : Lifecycle.TcbRegisters.writeRegistersOnCore vtid args c st = .ok st') :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Lifecycle.TcbRegisters.writeRegistersOnCore at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  exact of_ledger_eq
    (((restartIf_ledger _ _ _ _).1).trans (writeContext_ledger _ _ _).1)
    (((restartIf_ledger _ _ _ _).2).trans (writeContext_ledger _ _ _).2)

theorem copyRegistersOnCoreArm {dest src : SeLe4n.ValidThreadId} {args : Architecture.SyscallArgDecode.CopyRegistersArgs}
    {c : Concurrency.CoreId} {st st' : SystemState}
    (h : Lifecycle.TcbRegisters.copyRegistersOnCore dest src args c st = .ok st') :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Lifecycle.TcbRegisters.copyRegistersOnCore at h
  split at h; · cases h
  split at h <;> try cases h
  split at h; · cases h
  cases h
  have a1 := (restartIf_ledger args.resumeTarget
    (Lifecycle.TcbRegisters.suspendIf args.suspendSource st src c) dest c).1.trans
    (suspendIf_ledger args.suspendSource st src c).1
  have a2 := (restartIf_ledger args.resumeTarget
    (Lifecycle.TcbRegisters.suspendIf args.suspendSource st src c) dest c).2.trans
    (suspendIf_ledger args.suspendSource st src c).2
  generalize Lifecycle.TcbRegisters.restartIf args.resumeTarget
    (Lifecycle.TcbRegisters.suspendIf args.suspendSource st src c) dest c = s2 at a1 a2 ⊢
  generalize hF : (fun rf => Architecture.UserContext.copyUserRegisters
    (Lifecycle.TcbRegisters.contextOf s2 src.val) rf args.transferFrame args.transferInteger) = f
  have b1 : (Lifecycle.TcbRegisters.writeRunningBank s2 c dest.val f).physicalWrites =
      s2.physicalWrites :=
    Lifecycle.TcbRegisters.writeRunningBank_induct (fun s => s.physicalWrites = s2.physicalWrites)
      rfl rfl
  have b2 : (Lifecycle.TcbRegisters.writeRunningBank s2 c dest.val f).physicalWritesDrained =
      s2.physicalWritesDrained :=
    Lifecycle.TcbRegisters.writeRunningBank_induct
      (fun s => s.physicalWritesDrained = s2.physicalWritesDrained) rfl rfl
  have e1 := ((writeContext_ledger _ dest.val f).1.trans b1).trans a1
  have e2 := ((writeContext_ledger _ dest.val f).2.trans b2).trans a2
  split
  · exact of_ledger_eq (by rw [← e1]; ledger_close) (by rw [← e2]; ledger_close)
  · exact of_ledger_eq e1 e2

/-- Closes one leaf of a dispatch arm: a refusal, a step that keeps the ledger,
or a counted writer. -/
syntax "arm_leaf " ident : tactic
macro_rules
  | `(tactic| arm_leaf $h:ident) => `(tactic| first
    | (cases $h:ident; done)
    | (cases $h:ident; refine of_ledger_eq ?_ ?_ <;> (ledger_close; done))
    | (refine of_ledger_eq ?_ ?_ <;> (ledger_ok $h:ident; done))
    | (refine (cspaceDeleteSlotZombie (h := $h:ident) (hP := fun _ _ => trivial)
        (hW := by assumption) ..).mono ?_; decide)
    | (refine (cspaceRevokeCdtFinalising (h := $h:ident) (hP := fun _ _ => trivial)
        (hW := by assumption) ..).mono ?_; decide)
    | (refine (vspaceMapOrRemapFromFrameCap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (vspaceUnmapFrameCap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (irqControlGetFromCap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (exact asidControlMakePool (h := $h:ident))
    | (refine (untypedRetypeFromCap (h := $h:ident) (hR := fun _ _ => trivial)
        (hP := fun _ _ _ _ _ => trivial)).mono ?_; decide)
    | (refine (irqHandlerSetNotification (h := $h:ident) (hP := fun _ _ => trivial)
        (hW := by assumption) ..).mono ?_; decide)
    | (refine (irqHandlerClear (h := $h:ident) (hP := fun _ _ => trivial)
        (hW := by assumption) ..).mono ?_; decide)
    | (refine (pageTableMap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (pageTableUnmap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (vspaceFlush (h := $h:ident) (hP := fun _ => trivial) ..).mono ?_; decide)
    | (refine (pageFlush (h := $h:ident) (hP := fun _ => trivial) ..).mono ?_; decide)
    | (refine (irqHandlerAck $h:ident).mono ?_; decide)
    | (exact tcbBindNotificationArmPlain $h:ident)
    | (cases $h:ident; exact copyThreadSpacesZombieArm (by assumption) (by assumption))
    | (exact untypedRetypeFromCapArm $h:ident)
    | (exact asidControlMakePoolFromCapArm $h:ident)
    | (exact irqHandlerSetNotificationFromCapArm (by assumption) $h:ident)
    | (cases $h:ident; exact setIPCBufferOpArm (by assumption))
    | (cases $h:ident; exact setTimeoutEndpointArm (by assumption))
    | (cases $h:ident; exact readRegistersOnCoreArm (by assumption))
    | (cases $h:ident; exact writeRegistersOnCoreArm (by assumption))
    | (cases $h:ident; exact copyRegistersOnCoreArm (by assumption)))

set_option maxHeartbeats 2000000 in
theorem dispatchCapabilityOnly {decoded : SyscallDecodeResult} {cap : Capability}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {k : Kernel Unit}
    {st st' : SystemState} {u : Unit} (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (hk : Kernel.dispatchCapabilityOnly decoded cap tid c = some k)
    (h : k st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.dispatchCapabilityOnly at hk
  split at hk <;> (try cases hk) <;> (revert h; cases cap.target <;> intro h) <;>
    dsimp only at h <;> (repeat' split at h) <;> (try dsimp only at h) <;> arm_leaf h

set_option maxHeartbeats 16000000 in
/-- Every arm the checked dispatch runs on a resolved capability appends at most
`armWriteBound` writes. -/
theorem dispatchWithCapChecked {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {gate : SyscallGate} {cap : Capability}
    {st st' : SystemState} {u : Unit} (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.dispatchWithCapChecked ctx decoded tid c gate cap st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.dispatchWithCapChecked at h
  cases hk : Kernel.dispatchCapabilityOnly decoded cap tid c with
  | some k =>
    rw [hk] at h
    exact dispatchCapabilityOnlyChecked
      (fun {s'} {v} hk' => dispatchCapabilityOnly hW hk hk')
      (fun {pool s'} {v} hA => asidPoolAssignLabelGate
        (fun v' s'' hk' => dispatchCapabilityOnly hW hk hk') hA) h
  | none =>
    rw [hk] at h
    dsimp only at h
    revert h; cases decoded.operation <;> intro h <;> dsimp only at h <;>
      (try (revert h; cases cap.target <;> intro h)) <;> (try dsimp only at h) <;>
      (repeat' split at h) <;> (try dsimp only at h) <;> first
      | arm_leaf h
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
         first
         | exact ((((of_pair (by assumption) (endpointSendCrossCoreDispatchChecked badgeAny)).trans
              (of_ledger_eq (k := 0) (LedgerKept.clearWokenReceiverStash_physicalWrites (by assumption))
                (LedgerKept.clearWokenReceiverStash_physicalWritesDrained (by assumption)))).trans
              (stageWokenDelivery _ _ _ stageAny)).mono (by decide))
         | exact (((of_pair (by assumption) (endpointCallCrossCoreDispatchChecked badgeAny)).trans
              (stageWokenDelivery _ _ _ stageAny)).mono (by decide))
         | exact (((replyRecvTransferOnCore badgeAny stageAny (by assumption)).trans
              (WritesStage.stageDeliveredMessage _ _ _ (fun _ _ _ _ _ _ => trivial))).mono (by decide))
         | exact ((of_pair (by assumption) notificationSignalBoundCrossCoreDispatchChecked).mono
              (by decide))
         | exact ((of_pair (by assumption) notificationSignalDeclassifiedCrossCoreDispatch).mono
              (by decide)))
      | exact (((of_ledger_eq (k := 0) (by ledger_close) (by ledger_close)).trans
          (receiveResolvedArm badgeAny stageAny h))).mono (by decide)
      | exact (replyRecvCompletesSignalArm badgeAny stageAny h).mono (by decide)
      | exact (replyTransferOnCoreChecked badgeAny stageAny h).mono (by decide)

/-- The checked arm a syscall runs, replyRecv's reply-first order included. -/
theorem dispatchSyscallArmChecked {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {gate : SyscallGate}
    {xf : Option (SeLe4n.CPtr × LookupFault)} {st st' : SystemState} {u : Unit}
    (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.dispatchSyscallArmChecked ctx decoded tid c gate xf st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.dispatchSyscallArmChecked at h
  split at h
  · exact (dispatchReplyRecvAfterReply_writes badgeAny stageAny
      (fun hD => dispatchWithCapChecked hW hD) h).mono (by decide)
  · exact operationInvokeTyped (fun hD => dispatchWithCapChecked hW hD) h

/-- **The checked dispatch appends at most `armWriteBound` physical writes.** -/
theorem dispatchSyscallChecked {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {st st' : SystemState} {u : Unit}
    (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.dispatchSyscallChecked ctx decoded tid c st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.dispatchSyscallChecked at h
  split at h
  · cases h
  split at h
  · exact of_ledger_eq (LedgerKept.dispatchYield_physicalWrites h)
      (LedgerKept.dispatchYield_physicalWritesDrained h)
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i stPost hArm
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact (dispatchSyscallArmChecked hW hArm).trans (k' := 0) checkedArmTaint
  all_goals cases h

end WritesStage

end SeLe4n.Kernel
