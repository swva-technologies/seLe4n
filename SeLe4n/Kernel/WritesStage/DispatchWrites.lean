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

/-- The most physical writes one arm of the checked dispatch appends: a delete
loop's 500 and a thread-space copy's three more, rounded to the loop margin. -/
def armWriteBound : Nat := 512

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
    (h : Kernel.copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    WritesStage anyWrite armWriteBound st st' :=
  (copyThreadSpacesZombie ec (fun _ _ => trivial) h).mono (by decide)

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
    {st st' : SystemState} {u : Unit}
    (h : Kernel.irqHandlerSetNotificationFromCap tid ec line args? st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.irqHandlerSetNotificationFromCap at h
  split at h
  · cases h
  split at h
  · cases h
  · exact (irqHandlerSetNotification ec (fun _ _ => trivial) h).mono (by decide)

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

/-- Closes one leaf of a dispatch arm: a refusal, a step that keeps the ledger,
or a counted writer. -/
syntax "arm_leaf " ident : tactic
macro_rules
  | `(tactic| arm_leaf $h:ident) => `(tactic| first
    | (cases $h:ident; done)
    | (cases $h:ident; refine of_ledger_eq ?_ ?_ <;> (ledger_close; done))
    | (refine of_ledger_eq ?_ ?_ <;> (ledger_ok $h:ident; done))
    | (refine (cspaceDeleteSlotZombie (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (cspaceRevokeCdtFinalising (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (vspaceMapOrRemapFromFrameCap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (vspaceUnmapFrameCap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (irqControlGetFromCap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (exact asidControlMakePool (h := $h:ident))
    | (refine (untypedRetypeFromCap (h := $h:ident) (hR := fun _ _ => trivial)
        (hP := fun _ _ _ _ _ => trivial)).mono ?_; decide)
    | (refine (irqHandlerSetNotification (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (irqHandlerClear (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (pageTableMap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (pageTableUnmap (h := $h:ident) (hP := fun _ _ => trivial) ..).mono ?_; decide)
    | (refine (vspaceUnifyInstructionPage (h := $h:ident) (hP := fun _ => trivial) ..).mono ?_; decide)
    | (refine (irqHandlerAck $h:ident).mono ?_; decide)
    | (exact tcbBindNotificationArmPlain $h:ident)
    | (cases $h:ident; exact copyThreadSpacesZombieArm (by assumption))
    | (exact untypedRetypeFromCapArm $h:ident)
    | (exact asidControlMakePoolFromCapArm $h:ident)
    | (exact irqHandlerSetNotificationFromCapArm $h:ident)
    | (cases $h:ident; exact setIPCBufferOpArm (by assumption)))

set_option maxHeartbeats 2000000 in
theorem dispatchCapabilityOnly {decoded : SyscallDecodeResult} {cap : Capability}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {k : Kernel Unit}
    {st st' : SystemState} {u : Unit}
    (hk : Kernel.dispatchCapabilityOnly decoded cap tid c = some k)
    (h : k st = .ok (u, st')) :
    WritesStage anyWrite armWriteBound st st' := by
  unfold Kernel.dispatchCapabilityOnly at hk
  split at hk <;> (try cases hk) <;> (revert h; cases cap.target <;> intro h) <;>
    dsimp only at h <;> (repeat' split at h) <;> (try dsimp only at h) <;> arm_leaf h

end WritesStage

end SeLe4n.Kernel
