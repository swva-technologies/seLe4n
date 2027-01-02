-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.FrameFinalise
import SeLe4n.Kernel.Architecture.InterruptMask

/-!
# WS-ZA ZA6.32 — the interrupt-control and interrupt-handler invocations

seL4's interrupt interface, over the interrupt nodes the boot installs (one
CNode of one slot per line, `SeLe4n.Model.irqNodeId`):

* `irqControlGet` — `seL4_IRQControl_Get`: a line the board has
  (`Arch_checkIRQ`) and that no handler holds (`isIRQActive`) is put at
  `IRQSignal` and its handler capability is issued into an empty slot, as a
  derivation child of the interrupt-control capability (`cteInsert`), so a
  revocation of that capability reaches every handler it issued.
* `irqHandlerSetNotification` — `seL4_IRQHandler_SetNotification`: the line's
  node slot emptied (`cteDeleteOne`) and a copy of a notification capability
  with the send right inserted there, as a derivation child of the capability
  it copies (`cteInsert`).
* `irqHandlerClear` — `seL4_IRQHandler_Clear`: the node slot emptied.

The handler's last capability's delete ends the line (`retireIrqNode`,
`finaliseCap`'s `deletingIRQHandler` and `deletedIRQHandler`): a handler
capability names its line's node (`Capability.namedObject`), so the final
delete empties the node's slot first and then retires the node, which puts the
line at `IRQInactive`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The board's highest interrupt line**, seL4's `maxIRQ`: the last line
below both the board's line count and the model's. -/
@[inline] def irqControlMaxLine (st : SystemState) : Nat :=
  min st.machine.interruptLineCount Architecture.modelInterruptLineCount - 1

/-- **The line checks of `seL4_IRQControl_Get`**, read before any write: a
line past the board's highest is `RangeError(0, maxIRQ)` (seL4's
`Arch_checkIRQ`, WS-SX SX6.3); `.invalidIrq` for a line at or below it that is
no device line of the board or has no interrupt node; and
`.revocationRequired` for a line a handler already holds (`isIRQActive`,
seL4's `RevokeFirst`). -/
@[inline] def irqControlLineRefusal (st : SystemState) (line : Nat) : Option KernelError :=
  if irqControlMaxLine st < line then some (.rangeError 0 (irqControlMaxLine st).toUInt64)
  else if !Architecture.deviceInterruptLine st line then some .invalidIrq
  else if (st.getCNode? (irqNodeId line)).isNone then some .invalidIrq
  else if st.irqSignalLines.mem line then some .revocationRequired
  else none

/-- The highest line as a word, from the board's line count capped at the
model's (`irqControlMaxLine`): no subtraction on a number. -/
@[inline] def irqControlMaxLineWord (c : Nat) : UInt64 :=
  let w := c.toUInt64
  if w = 0 then 0 else w - 1

/-- `irqControlLineRefusal` with no subtraction on a number: a line is past the
highest exactly when it is at least one and at least the capped count. -/
@[inline] def irqControlLineRefusalImpl (st : SystemState) (line : Nat) : Option KernelError :=
  let c := min st.machine.interruptLineCount Architecture.modelInterruptLineCount
  if 1 ≤ line ∧ c ≤ line then some (.rangeError 0 (irqControlMaxLineWord c))
  else if !Architecture.deviceInterruptLine st line then some .invalidIrq
  else if (st.getCNode? (irqNodeId line)).isNone then some .invalidIrq
  else if st.irqSignalLines.mem line then some .revocationRequired
  else none

@[csimp] theorem irqControlLineRefusal_eq_impl :
    @irqControlLineRefusal = @irqControlLineRefusalImpl := by
  funext st line
  unfold irqControlLineRefusal irqControlLineRefusalImpl irqControlMaxLine
  dsimp only
  have hc : min st.machine.interruptLineCount Architecture.modelInterruptLineCount ≤ 320 :=
    Nat.min_le_right _ _
  have hiff : (min st.machine.interruptLineCount Architecture.modelInterruptLineCount - 1 < line) ↔
      (1 ≤ line ∧ min st.machine.interruptLineCount Architecture.modelInterruptLineCount ≤ line) := by
    omega
  have hw : (min st.machine.interruptLineCount Architecture.modelInterruptLineCount - 1).toUInt64 =
      irqControlMaxLineWord
        (min st.machine.interruptLineCount Architecture.modelInterruptLineCount) := by
    unfold irqControlMaxLineWord
    generalize min st.machine.interruptLineCount Architecture.modelInterruptLineCount = c at hc ⊢
    apply UInt64.toNat_inj.mp
    have hWord : c < 2 ^ 64 := by omega
    by_cases h0 : c = 0
    · subst h0; rfl
    · have hne : c.toUInt64 ≠ 0 := by
        intro e
        have := congrArg UInt64.toNat e
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWord] at this
        exact h0 this
      rw [ite_eq_right hne, UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWord]
        simp; omega)]
      simp [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWord,
        Nat.mod_eq_of_lt (show c - 1 < 2 ^ 64 by omega)]
  by_cases h : 1 ≤ line ∧ min st.machine.interruptLineCount Architecture.modelInterruptLineCount ≤ line
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), hw]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hiff.mp e))]

/-- **`seL4_IRQControl_Get`'s checks**, read before any write: the line
checks (`irqControlLineRefusal`) and the destination's (`cspaceDstAdmitted`, an
addressable empty slot of a CNode, seL4's `ensureEmptySlot`). -/
@[inline] def irqControlGetAdmitted (st : SystemState) (dst : CSpaceAddr) (line : Nat) : Bool :=
  (irqControlLineRefusal st line).isNone && cspaceDstAdmitted dst st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_IRQControl_Get`'s writes**, in place: the line put at `IRQSignal`
(`setIRQState`), then the handler capability installed at `dst` as a derivation
child of the interrupt-control capability's slot `control` (`cteInsert`). -/
@[inline] def irqControlGetPerform (control dst : CSpaceAddr) (line : Nat) (st : SystemState) :
    SystemState :=
  cspaceInstallPerform control dst (Capability.irqHandlerOf (UInt64.ofNat line)) .mint
    (Architecture.setIrqLineSignal st line true)

/-- `irqControlGetAdmitted` on the slots' words, so the live arm builds no
address record. -/
def irqControlGetAdmittedAt (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (line : Nat)
    (st : SystemState) : Bool :=
  irqControlGetAdmitted st ⟨dstCnode, dstSlot⟩ line

/-- `irqControlGetPerform` on the slots' words, so the live arm builds no
address record. -/
def irqControlGetPerformAt (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (line : Nat) (st : SystemState) :
    SystemState :=
  irqControlGetPerform ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩ line st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_IRQControl_Get`**: every check before any write, as seL4's
`decodeIRQControlInvocation` makes them: the line checks
(`irqControlLineRefusal`), then the destination's (`cspaceDstRefusalAt`, seL4's
`ensureEmptySlot`); then the writes (`irqControlGetPerform`): the line put at
`IRQSignal`, the handler capability inserted at `dst`, and the derivation edge
from the interrupt-control capability's slot `control` recorded (`cteInsert`),
so a revocation of that capability reaches every handler it issued. -/
noncomputable def irqControlGet (control dst : CSpaceAddr) (line : Nat) : Kernel Unit :=
  fun st =>
    match irqControlLineRefusal st line with
    | some e => .error e
    | none =>
      match cspaceDstRefusalAt dst.cnode dst.slot st with
      | some e => .error e
      | none => .ok ((), irqControlGetPerform control dst line st)

/-- The line's state is no CNode, so writing it leaves the destination's
refusal as it was. -/
theorem cspaceDstRefusalAt_setIrqLineSignal (dst : CSpaceAddr) (st : SystemState) (line : Nat)
    (b : Bool) :
    cspaceDstRefusalAt dst.cnode dst.slot (Architecture.setIrqLineSignal st line b) =
      cspaceDstRefusalAt dst.cnode dst.slot st := by
  unfold cspaceDstRefusalAt
  simp [SystemState.getCNode?]

/-- **The issue as the line's write and then the insert**: the destination's
checks read the same on the state with the line written, so the issue is the
line checks, the line put at `IRQSignal`, and the handler capability inserted
there (`cspaceInsertSlot`, whose refusals are the destination's) with the
derivation edge recorded. -/
theorem irqControlGet_eq_signalThenInsert (control dst : CSpaceAddr) (line : Nat)
    (st : SystemState) :
    irqControlGet control dst line st =
      match irqControlLineRefusal st line with
      | some e => .error e
      | none =>
        match cspaceInsertSlot dst (Capability.irqHandlerOf (UInt64.ofNat line))
            (Architecture.setIrqLineSignal st line true) with
        | .error e => .error e
        | .ok ((), st') => .ok ((), st'.cdtAddChild control dst .mint) := by
  obtain ⟨dc, ds⟩ := dst
  unfold irqControlGet
  cases irqControlLineRefusal st line with
  | some e => rfl
  | none =>
    simp only
    cases hD : cspaceDstRefusalAt dc ds st with
    | some e =>
      have hD' := (cspaceDstRefusalAt_setIrqLineSignal ⟨dc, ds⟩ st line true).trans hD
      rw [cspaceInsertSlot_of_dstRefusalAt hD']
    | none =>
      have hD' := (cspaceDstRefusalAt_setIrqLineSignal ⟨dc, ds⟩ st line true).trans hD
      rw [cspaceInsertSlot_of_admitted (cspaceDstAdmitted_of_dstRefusalAt hD')]
      rfl

/-- An admitted issue is its in-place writes. -/
theorem irqControlGet_of_admitted {control dst : CSpaceAddr} {line : Nat} {st : SystemState}
    (h : irqControlGetAdmitted st dst line = true) :
    irqControlGet control dst line st = .ok ((), irqControlGetPerform control dst line st) := by
  unfold irqControlGetAdmitted at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hR, hD⟩ := h
  obtain ⟨dc, ds⟩ := dst
  simp only [irqControlGet, hR, cspaceDstRefusalAt_of_admitted hD]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal an issue whose line checks pass answers**: the destination's
(`cspaceDstRefusalAt`); `illegalState` where it has none, which an issue its
checks refuse never reaches (`irqControlGet_of_refused`). -/
@[inline] def irqControlGetDstRefusalAt (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot)
    (st : SystemState) : KernelError :=
  match cspaceDstRefusalAt dstCnode dstSlot st with
  | some e => e
  | none => .illegalState

/-- An issue its line checks pass and its checks refuse fails with the
destination's refusal, read before any write. -/
theorem irqControlGet_of_refused {control : CSpaceAddr} {dstCnode : SeLe4n.ObjId}
    {dstSlot : SeLe4n.Slot} {line : Nat} {st : SystemState}
    (hL : irqControlLineRefusal st line = none)
    (h : irqControlGetAdmitted st ⟨dstCnode, dstSlot⟩ line = false) :
    irqControlGet control ⟨dstCnode, dstSlot⟩ line st =
      .error (irqControlGetDstRefusalAt dstCnode dstSlot st) := by
  unfold irqControlGetAdmitted at h
  unfold irqControlGet irqControlGetDstRefusalAt
  simp only [hL, Option.isNone_none, Bool.true_and] at h ⊢
  cases hD : cspaceDstRefusalAt dstCnode dstSlot st with
  | some e => rfl
  | none => rw [cspaceDstAdmitted_of_dstRefusalAt hD] at h; cases h

/-- **The refusal an acknowledge answers**: a line that is no device line of
the board (`Architecture.irqHandlerAck`). -/
theorem irqHandlerAck_of_refused {line : Nat} {st : SystemState}
    (h : Architecture.deviceInterruptLine st line = false) :
    Architecture.irqHandlerAck line st = .error .invalidIrq := by
  unfold Architecture.irqHandlerAck; simp [h]

/-- **Whether a capability may be bound to an interrupt line**: a notification
capability carrying the send right (seL4's `isNotificationCap` and
`capNtfnCanSend` in `decodeIRQHandlerInvocation`). -/
@[inline] def irqNotificationCapAdmitted (st : SystemState) (cap : Capability) : Bool :=
  match cap.target with
  | .object n => cap.hasRight .write && (st.getNotification? n).isSome
  | _ => false

/-- `irqHandlerSetNotificationInPlace` on whether the source holds a real
capability (`notNull`). -/
@[inline] def irqHandlerSetNotificationInPlaceOf (st : SystemState) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (notNull : Bool) : Bool :=
  notNull && srcCnode != irqNodeId line &&
    cspaceDeleteAdmitted (irqNodeAddr line) st &&
    (match st.getCNode? (irqNodeId line) with
     | some cn => cn.slotAddressable irqNodeSlot
     | none => false)

/-- **When the bind is written in place**: the capability is not null, its slot
is not in the line's node, the node's slot is addressable, and the node slot's
delete is the plain one (`cspaceDeleteAdmitted`: an empty slot, or a capability
that finalises and retires nothing, the first case of `zombieDeleteRun`).  Then
the delete is the slot emptied, after which the copy's checks hold
(`irqHandlerSetNotification_inPlace_copy`), so the bind is its writes. -/
@[inline] def irqHandlerSetNotificationInPlace (st : SystemState) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) : Bool :=
  irqHandlerSetNotificationInPlaceOf st line srcCnode cap.isNotNull

/-- **Whether the line's node slot holds a notification capability**: its
capability names a notification object.  Its delete then finalises at most that
notification, which holds no capability, so the zombie loop does not run
(`zombieSlotClass` is `leaf`) and the delete's teardown has no page or table to
take out. -/
@[inline] def irqNodeHoldsNotificationCap (st : SystemState) (line : Nat) : Bool :=
  match st.slotCapAt ⟨irqNodeId line, irqNodeSlot⟩ with
  | some c =>
    match c.target with
    | .object n => (st.getNotification? n).isSome
    | _ => false
  | none => false

/-- **When the bind over the node slot's notification capability is written in
place**: the capability is not null, its slot is not in the line's node, the
node's slot is addressable, and the node slot holds a notification capability
(`irqNodeHoldsNotificationCap`), whose final delete retires that notification
(seL4's `cteDeleteOne`, which `invokeIRQHandler`'s `SetIRQHandler` runs before
`cteInsert`).  The delete then leaves the copy's checks holding
(`irqHandlerSetNotification_overFinal_copy`), so the bind is its writes. -/
@[inline] def irqHandlerSetNotificationOverFinal (st : SystemState) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) : Bool :=
  cap.isNotNull && srcCnode != irqNodeId line && irqNodeHoldsNotificationCap st line &&
    (match st.getCNode? (irqNodeId line) with
     | some cn => cn.slotAddressable irqNodeSlot
     | none => false)

/-- **`seL4_IRQHandler_SetNotification`'s checks**, read before any write: the
capability the caller named is a notification capability with the send right
(`irqNotificationCapAdmitted`), the line has its node (`cnodeInvoked`), and the
bind is written in place, over a plain delete (`irqHandlerSetNotificationInPlace`)
or over the final delete of a notification capability
(`irqHandlerSetNotificationOverFinal`). -/
@[inline] def irqHandlerSetNotificationAdmitted (st : SystemState) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) : Bool :=
  irqNotificationCapAdmitted st cap && cnodeInvoked (irqNodeId line) st &&
    (irqHandlerSetNotificationInPlace st line srcCnode cap ||
      irqHandlerSetNotificationOverFinal st line srcCnode cap)

/-- **`seL4_IRQHandler_SetNotification`'s writes**, in place: the node slot
emptied by the plain delete (`cspaceDeletePerform`, seL4's `cteDeleteOne` of a
capability that finalises nothing), then the copy of `src` into it
(`cspaceCopyPerform`, `cteInsert`). -/
@[inline] def irqHandlerSetNotificationPerform (line : Nat) (src : CSpaceAddr)
    (st : SystemState) :
    SystemState :=
  cspaceCopyPerform src (irqNodeAddr line) .full (cspaceDeletePerform (irqNodeAddr line) st)

/-- **The bind's writes over the node slot's notification capability**: the
node slot emptied by the zombie delete every slot delete is (`zombieDeleteRun`,
here one finalising delete), then the copy of `src` into it
(`cspaceCopyPerform`). -/
@[inline] def irqHandlerSetNotificationOverFinalPerform (executingCore : Concurrency.CoreId)
    (line : Nat) (src : CSpaceAddr) (st : SystemState) : SystemState :=
  cspaceCopyPerform src (irqNodeAddr line) .full
    (zombieDeleteRun executingCore (irqNodeAddr line).cnode (irqNodeAddr line).slot st)

/-- **The bind's writes**, whichever delete the node slot takes: the plain one
(`irqHandlerSetNotificationPerform`) or the finalising one over a notification
capability (`irqHandlerSetNotificationOverFinalPerform`), on the source slot's
words, so the live arm builds no address record (each perform is inlined, so
every read of the source is a read of its words); of the source's capability it
takes only whether it is a real one (`notNull`).  The live arm runs its
node-keyed form (`irqHandlerSetNotificationBindAtOfNode`). -/
noncomputable def irqHandlerSetNotificationBindAt (executingCore : Concurrency.CoreId) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (notNull : Bool) (st : SystemState) :
    SystemState :=
  if irqHandlerSetNotificationInPlaceOf st line srcCnode notNull then
    irqHandlerSetNotificationPerform line ⟨srcCnode, srcSlot⟩ st
  else irqHandlerSetNotificationOverFinalPerform executingCore line ⟨srcCnode, srcSlot⟩ st

/-- The notification an `.irqHandlerSetNotification` names as extra capability 0: its argument
capability `0` (seL4's `decodeIRQHandlerInvocation` answers a capability that is
no notification capability with the send right `invalidCapNumber = 1`). -/
def irqHandlerNotificationCapNumber : UInt64 := 1

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_IRQHandler_SetNotification`**: the capability in `src` (the
notification capability the caller named) bound to line `line`: refused unless it
is a notification capability with the send right and the line has its node;
then the node slot emptied by its delete (seL4's `cteDeleteOne`) and `src` copied
into it as a derivation child (`cteInsert`).

seL4's `decodeIRQHandlerInvocation` (`src/object/interrupt.c`), on
`IRQSetIRQHandler`, refuses a short message (`seL4_TruncatedMessage`) and a
capability with `cap_get_capType(ntfnCap) != cap_notification_cap ||
!cap_notification_cap_get_capNtfnCanSend(ntfnCap)` (`seL4_InvalidCapability`,
argument 1); its `invokeIRQHandler` is `cteDeleteOne(irqSlot); cteInsert(...)`.
Every refusal of the capability precedes the delete, as there.  The delete is the
plain one (`irqHandlerSetNotificationPerform`) or the final delete of the
notification capability the node slot holds
(`irqHandlerSetNotificationOverFinalPerform`), each written in place and each the
same delete and copy on every state whose object table is well formed
(`irqHandlerSetNotification_inPlace_copy`,
`irqHandlerSetNotification_overFinal_copy`).  Any other state — the capability
in the node itself, a node slot that is not addressable, or a node slot holding
a capability that is neither plainly deletable nor a notification capability —
is refused with `illegalState`: seL4 reaches none of them (its `irq_node` slots
are unaddressable and hold only notification capabilities or nothing), and none
is reachable under the interrupt-node invariant
(`irqHandlerSetNotificationInPlace_or_overFinal`). -/
noncomputable def irqHandlerSetNotification (executingCore : Concurrency.CoreId) (line : Nat)
    (src : CSpaceAddr) : Kernel Unit :=
  fun st =>
    match st.lookupSlotCap src with
    | none => .error (.invalidCapability irqHandlerNotificationCapNumber)
    | some cap =>
      if !irqNotificationCapAdmitted st cap then
        .error (.invalidCapability irqHandlerNotificationCapNumber)
      else if !cnodeInvoked (irqNodeId line) st then .error .objectNotFound
      else if irqHandlerSetNotificationInPlace st line src.cnode cap then
        .ok ((), irqHandlerSetNotificationPerform line src st)
      else if irqHandlerSetNotificationOverFinal st line src.cnode cap then
        .ok ((), irqHandlerSetNotificationOverFinalPerform executingCore line src st)
      else .error .illegalState

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusals a bind answers before its delete**, in
`irqHandlerSetNotification`'s order: a capability that is no notification
capability with the send right (`invalidCapability 1`), a line with no node
(`objectNotFound`), then a node slot the bind cannot write in place
(`illegalState`); `none` where the bind is admitted
(`irqHandlerSetNotificationAdmitted_of_refusalAt_none`). -/
@[inline] def irqHandlerSetNotificationRefusalAt (st : SystemState) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) : Option KernelError :=
  if !irqNotificationCapAdmitted st cap then
    some (.invalidCapability irqHandlerNotificationCapNumber)
  else if !cnodeInvoked (irqNodeId line) st then some .objectNotFound
  else if !(irqHandlerSetNotificationInPlace st line srcCnode cap ||
      irqHandlerSetNotificationOverFinal st line srcCnode cap) then some .illegalState
  else none

/-! ### The bind keyed by its node

The compiled `.irqHandlerSetNotification` arm holds the handler capability's
line as a word.  These forms take the line's node (`irqNodeIdW` of the word)
instead of the line's number, so the arm makes no number of the word; each is
its line form at the line's node (`irqHandlerSetNotificationAdmitted_eq_ofNode`,
`irqHandlerSetNotificationBindAt_eq_ofNode`,
`irqHandlerSetNotificationRefusalAt_eq_ofNode`). -/

/-- `irqHandlerSetNotificationInPlaceOf` at the node `node`. -/
@[inline] def irqHandlerSetNotificationInPlaceOfNode (st : SystemState) (node : SeLe4n.ObjId)
    (srcCnode : SeLe4n.ObjId) (notNull : Bool) : Bool :=
  notNull && srcCnode != node &&
    cspaceDeleteAdmitted ⟨node, irqNodeSlot⟩ st &&
    (match st.getCNode? node with
     | some cn => cn.slotAddressable irqNodeSlot
     | none => false)

/-- `irqNodeHoldsNotificationCap` at the node `node`. -/
@[inline] def irqNodeHoldsNotificationCapOfNode (st : SystemState) (node : SeLe4n.ObjId) : Bool :=
  match st.slotCapAt ⟨node, irqNodeSlot⟩ with
  | some c =>
    match c.target with
    | .object n => (st.getNotification? n).isSome
    | _ => false
  | none => false

/-- `irqHandlerSetNotificationOverFinal` at the node `node`. -/
@[inline] def irqHandlerSetNotificationOverFinalOfNode (st : SystemState) (node : SeLe4n.ObjId)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) : Bool :=
  cap.isNotNull && srcCnode != node && irqNodeHoldsNotificationCapOfNode st node &&
    (match st.getCNode? node with
     | some cn => cn.slotAddressable irqNodeSlot
     | none => false)

/-- `irqHandlerSetNotificationAdmitted` at the node `node`. -/
@[inline] def irqHandlerSetNotificationAdmittedOfNode (st : SystemState) (node : SeLe4n.ObjId)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) : Bool :=
  irqNotificationCapAdmitted st cap && cnodeInvoked node st &&
    (irqHandlerSetNotificationInPlaceOfNode st node srcCnode cap.isNotNull ||
      irqHandlerSetNotificationOverFinalOfNode st node srcCnode cap)

/-- `irqHandlerSetNotificationBindAt` at the node `node`. -/
def irqHandlerSetNotificationBindAtOfNode (executingCore : Concurrency.CoreId)
    (node : SeLe4n.ObjId) (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (notNull : Bool)
    (st : SystemState) : SystemState :=
  if irqHandlerSetNotificationInPlaceOfNode st node srcCnode notNull then
    cspaceCopyPerform ⟨srcCnode, srcSlot⟩ ⟨node, irqNodeSlot⟩ .full
      (cspaceDeletePerform ⟨node, irqNodeSlot⟩ st)
  else
    cspaceCopyPerform ⟨srcCnode, srcSlot⟩ ⟨node, irqNodeSlot⟩ .full
      (zombieDeleteRun executingCore node irqNodeSlot st)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `irqHandlerSetNotificationRefusalAt` at the node `node`. -/
@[inline] def irqHandlerSetNotificationRefusalAtOfNode (st : SystemState) (node : SeLe4n.ObjId)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) : Option KernelError :=
  if !irqNotificationCapAdmitted st cap then
    some (.invalidCapability irqHandlerNotificationCapNumber)
  else if !cnodeInvoked node st then some .objectNotFound
  else if !(irqHandlerSetNotificationInPlaceOfNode st node srcCnode cap.isNotNull ||
      irqHandlerSetNotificationOverFinalOfNode st node srcCnode cap) then some .illegalState
  else none

theorem irqHandlerSetNotificationAdmitted_eq_ofNode (st : SystemState) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) :
    irqHandlerSetNotificationAdmitted st line srcCnode cap =
      irqHandlerSetNotificationAdmittedOfNode st (irqNodeId line) srcCnode cap := rfl

theorem irqHandlerSetNotificationBindAt_eq_ofNode (ec : Concurrency.CoreId) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (notNull : Bool) (st : SystemState) :
    irqHandlerSetNotificationBindAt ec line srcCnode srcSlot notNull st =
      irqHandlerSetNotificationBindAtOfNode ec (irqNodeId line) srcCnode srcSlot notNull st := rfl

theorem irqHandlerSetNotificationRefusalAt_eq_ofNode (st : SystemState) (line : Nat)
    (srcCnode : SeLe4n.ObjId) (cap : Capability) :
    irqHandlerSetNotificationRefusalAt st line srcCnode cap =
      irqHandlerSetNotificationRefusalAtOfNode st (irqNodeId line) srcCnode cap := rfl

/-- A bind its capability or line check refuses fails with that refusal,
before any write. -/
theorem irqHandlerSetNotification_of_refusalAt {ec : Concurrency.CoreId} {line : Nat}
    {src : CSpaceAddr} {cap : Capability} {st : SystemState} {e : KernelError}
    (hL : st.lookupSlotCap src = some cap)
    (h : irqHandlerSetNotificationRefusalAt st line src.cnode cap = some e) :
    irqHandlerSetNotification ec line src st = .error e := by
  unfold irqHandlerSetNotificationRefusalAt at h
  unfold irqHandlerSetNotification
  simp only [hL]
  cases hA : irqNotificationCapAdmitted st cap with
  | false => simp only [hA, Bool.not_false, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
  | true =>
    cases hC : cnodeInvoked (irqNodeId line) st with
    | false =>
      simp only [hA, hC, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h ⊢
      rw [h]
    | true =>
      cases hP : irqHandlerSetNotificationInPlace st line src.cnode cap <;>
        cases hO : irqHandlerSetNotificationOverFinal st line src.cnode cap <;>
        simp_all

/-- **The bind's reader is exact**: a bind it reads no refusal from is admitted. -/
theorem irqHandlerSetNotificationAdmitted_of_refusalAt_none {line : Nat}
    {srcCnode : SeLe4n.ObjId} {cap : Capability} {st : SystemState}
    (h : irqHandlerSetNotificationRefusalAt st line srcCnode cap = none) :
    irqHandlerSetNotificationAdmitted st line srcCnode cap = true := by
  unfold irqHandlerSetNotificationRefusalAt at h
  unfold irqHandlerSetNotificationAdmitted
  cases hA : irqNotificationCapAdmitted st cap <;>
    cases hC : cnodeInvoked (irqNodeId line) st <;>
    cases hP : irqHandlerSetNotificationInPlace st line srcCnode cap <;>
    cases hO : irqHandlerSetNotificationOverFinal st line srcCnode cap <;>
    simp_all

/-- An admitted bind is its in-place writes. -/
theorem irqHandlerSetNotification_of_admitted {ec : Concurrency.CoreId} {line : Nat}
    {src : CSpaceAddr} {cap : Capability} {st : SystemState}
    (hL : st.lookupSlotCap src = some cap)
    (h : irqHandlerSetNotificationAdmitted st line src.cnode cap = true) :
    irqHandlerSetNotification ec line src st =
      .ok ((), irqHandlerSetNotificationBindAt ec line src.cnode src.slot cap.isNotNull st) := by
  unfold irqHandlerSetNotificationAdmitted at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hA, hC⟩, hP⟩ := h
  unfold irqHandlerSetNotificationBindAt
  change _ = Except.ok ((), if irqHandlerSetNotificationInPlace st line src.cnode cap then _ else _)
  by_cases hI : irqHandlerSetNotificationInPlace st line src.cnode cap = true
  · simp only [irqHandlerSetNotification, hL, hA, hC, hI, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
  · have hO : irqHandlerSetNotificationOverFinal st line src.cnode cap = true := by
      rcases hP with h | h
      · exact absurd h hI
      · exact h
    simp only [irqHandlerSetNotification, hL, hA, hC, hI, hO, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]

/-- **The in-place bind's delete is the node slot's delete**: on a plain delete
the zombie delete empties the slot (`zombieDeleteRun`'s first case). -/
theorem irqHandlerSetNotification_inPlace_delete {ec : Concurrency.CoreId} {line : Nat}
    {srcCnode : SeLe4n.ObjId} {cap : Capability} {st : SystemState}
    (hC : cnodeInvoked (irqNodeId line) st = true)
    (hP : irqHandlerSetNotificationInPlace st line srcCnode cap = true) :
    cspaceDeleteSlotZombie ec (irqNodeAddr line) st =
      .ok ((), cspaceDeletePerform (irqNodeAddr line) st) := by
  unfold irqHandlerSetNotificationInPlace irqHandlerSetNotificationInPlaceOf at hP
  simp only [Bool.and_eq_true] at hP
  obtain ⟨⟨_, hD⟩, _⟩ := hP
  rw [cspaceDeleteSlotZombie_of_admitted (cspaceDeleteFinalisingAdmitted_of_cnodeInvoked hC)]
  unfold zombieDeleteRun
  rw [ite_eq_left hD]
  rfl

/-- **After the plain delete of the node slot the copy's checks hold**
(`cspaceCopyAdmitted`): the source slot is in another object, so it still holds
the notification capability, which names no untyped, and the node slot is
addressable and empty; the object table stays well formed. -/
theorem irqHandlerSetNotification_deleteCopyAdmitted {line : Nat} {src : CSpaceAddr}
    {cap : Capability} {st : SystemState} (hInv : st.objects.invExt)
    (hL : st.lookupSlotCap src = some cap) (hA : irqNotificationCapAdmitted st cap = true)
    (hS : src.cnode ≠ irqNodeId line)
    (hSA : (match st.getCNode? (irqNodeId line) with
      | some cn => cn.slotAddressable irqNodeSlot
      | none => false) = true) :
    (cspaceDeletePerform (irqNodeAddr line) st).lookupSlotCap src = some cap ∧
      (∀ n, cap.target = .object n →
        (cspaceDeletePerform (irqNodeAddr line) st).getUntyped? n = none) ∧
      cspaceDstAdmitted (irqNodeAddr line) (cspaceDeletePerform (irqNodeAddr line) st) = true ∧
      (cspaceDeletePerform (irqNodeAddr line) st).objects.invExt := by
  cases hG : st.getCNode? (irqNodeId line) with
  | none => rw [hG] at hSA; cases hSA
  | some cn =>
    rw [hG] at hSA
    have hObj := (SystemState.getCNode?_eq_some_iff st _ cn).mp hG
    have hStore := SystemState.storeObject_cnode_eq_storeCNodeWith hObj (·.remove irqNodeSlot)
    have hInvC := storeObject_preserves_objects_invExt st _ _ _ hInv hStore
    have hAg := (spliceLostCdtNode_agree hInvC
      (st.slotFinalObject (irqNodeId line) irqNodeSlot) (irqNodeAddr line)).1
    have hDel : cspaceDeletePerform (irqNodeAddr line) st =
        spliceDeletedCdtNode ((st.storeCNodeWith (irqNodeId line) (·.remove irqNodeSlot)).loseCarve
          (st.slotFinalObject (irqNodeId line) irqNodeSlot)) (irqNodeAddr line) := by
      unfold cspaceDeletePerform slotCleared
      rw [show (irqNodeAddr line).cnode = irqNodeId line from rfl, hG]
      rfl
    have hNe : ∀ x, x ≠ irqNodeId line →
        (st.storeCNodeWith (irqNodeId line) (·.remove irqNodeSlot)).objects[x]? =
          st.objects[x]? :=
      fun x hx => storeObject_objects_ne st _ _ x _ hx hInv hStore
    have hAt := storeObject_objects_eq st _ _ _ hInv hStore
    rw [← hDel] at hAg
    have hLD : (cspaceDeletePerform (irqNodeAddr line) st).lookupSlotCap src = some cap := by
      rw [hAg.lookupSlotCap src, ← hL]
      unfold SystemState.lookupSlotCap SystemState.lookupCNode
      rw [hNe _ hS]
    unfold irqNotificationCapAdmitted at hA
    have hU : ∀ n, cap.target = .object n →
        (cspaceDeletePerform (irqNodeAddr line) st).getUntyped? n = none := by
      intro n hT
      rw [hT] at hA
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hA
      obtain ⟨_, ntf, hN⟩ := hA
      have hON : st.objects[n]? = some (.notification ntf) := by
        unfold SystemState.getNotification? at hN
        split at hN
        · next h => cases hN; exact h
        · cases hN
      have hn : n ≠ irqNodeId line := by
        rintro rfl; rw [hObj] at hON; cases hON
      rw [hAg.getUntyped?]
      simp [SystemState.getUntyped?, hNe _ hn, hON]
    obtain ⟨cn', hD', hW⟩ := (hAg (irqNodeId line)).cnode_fwd hAt
    have hG' := (SystemState.getCNode?_eq_some_iff _ _ cn').mpr hD'
    have hLk : cn'.lookup irqNodeSlot = none := by
      rw [CNode.proj_eq_of_withoutLinks_eq (·.lookup irqNodeSlot) hW]
      show slotArrayGet (cn.remove irqNodeSlot).cells irqNodeSlot = none
      rw [CNode.cells_remove, slotArrayGet_setIfInBounds]
      simp
    have hAd : cn'.slotAddressable irqNodeSlot = true := by
      rw [CNode.proj_eq_of_withoutLinks_eq (·.slotAddressable irqNodeSlot) hW]
      exact hSA
    refine ⟨hLD, hU, ?_, by rw [hDel]; exact (spliceLostCdtNode_agree hInvC
      (st.slotFinalObject (irqNodeId line) irqNodeSlot) (irqNodeAddr line)).2⟩
    simp only [cspaceDstAdmitted, show (irqNodeAddr line).cnode = irqNodeId line from rfl,
      show (irqNodeAddr line).slot = irqNodeSlot from rfl, hG', hLk, hAd,
      Bool.and_true, Option.isNone_none]

/-- **The copy's checks, from their parts**: the source holds a capability that
is not null and names no untyped, and the destination is admitted. -/
theorem cspaceCopyAdmitted_of_parts {src dst : CSpaceAddr} {cap : Capability} {st : SystemState}
    (hL : st.lookupSlotCap src = some cap) (hNN : cap.isNotNull = true)
    (hU : ∀ n, cap.target = .object n → st.getUntyped? n = none)
    (hD : cspaceDstAdmitted dst st = true) : cspaceCopyAdmitted src dst .full st = true := by
  unfold cspaceCopyAdmitted
  have hR : untypedDeriveRefused st src cap = false := by
    unfold untypedDeriveRefused
    cases hT : cap.target with
    | object n => simp [hU n hT]
    | _ => rfl
  simp [hL, hNN, hR, hD, Capability.maskRights_full]


/-- **The in-place bind's copy is the copy**: after the plain delete of the node
slot the copy's checks hold (`irqHandlerSetNotification_deleteCopyAdmitted`).  So
on a well-formed object table the delete-and-copy of `irqHandlerSetNotification`
is its in-place writes. -/
theorem irqHandlerSetNotification_inPlace_copy {line : Nat} {src : CSpaceAddr}
    {cap : Capability} {st : SystemState} (hInv : st.objects.invExt)
    (hL : st.lookupSlotCap src = some cap) (hA : irqNotificationCapAdmitted st cap = true)
    (hP : irqHandlerSetNotificationInPlace st line src.cnode cap = true) :
    cspaceCopy src (irqNodeAddr line) .full (cspaceDeletePerform (irqNodeAddr line) st) =
      .ok ((), irqHandlerSetNotificationPerform line src st) := by
  unfold irqHandlerSetNotificationInPlace irqHandlerSetNotificationInPlaceOf at hP
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hP
  obtain ⟨⟨⟨hNN, hS⟩, _⟩, hSA⟩ := hP
  obtain ⟨hL', hU, hD, -⟩ := irqHandlerSetNotification_deleteCopyAdmitted hInv hL hA hS hSA
  exact cspaceCopy_of_admitted (cspaceCopyAdmitted_of_parts hL' hNN hU hD)

/-- **The retire after a final delete keeps the copy's parts**: the source's
capability, that it names no untyped, and the destination's admission, when the
retired object is not the destination's CNode.  The node line's retire writes no
object; the finalisation writes no CNode and makes no untyped
(`FinaliseFrameAny`); the retire keeps every CNode slot lookup, makes no untyped,
and erases only the retired object (`finalRetireWrite`). -/
theorem retireFinalisedObject_copyParts (ec : Concurrency.CoreId) (T R : UInt32)
    {src dst : CSpaceAddr} {cap : Capability} {st : SystemState} (hInv : st.objects.invExt)
    (hX : T = 0 ∨ (⟨T⟩ : SeLe4n.ObjId) ≠ dst.cnode)
    (hL : st.lookupSlotCap src = some cap)
    (hU : ∀ n, cap.target = .object n → st.getUntyped? n = none)
    (hD : cspaceDstAdmitted dst st = true) :
    (retireFinalisedObject ec T R st).lookupSlotCap src = some cap ∧
      (∀ n, cap.target = .object n → (retireFinalisedObject ec T R st).getUntyped? n = none) ∧
      cspaceDstAdmitted dst (retireFinalisedObject ec T R st) = true := by
  rcases retireFinalisedObject_cases ec T R st with ⟨-, hR⟩ | ⟨-, hR⟩
  · rw [hR]
    have hO := Architecture.setIrqLineSignal_objects st ((⟨T⟩ : SeLe4n.ObjId).toNat - irqNodeIdBase) false
    unfold retireIrqNode
    refine ⟨?_, fun n hn => ?_, ?_⟩
    · unfold SystemState.lookupSlotCap SystemState.lookupCNode at hL ⊢; rw [hO]; exact hL
    · rw [SystemState.getUntyped?_eq_bind, hO, ← SystemState.getUntyped?_eq_bind]; exact hU n hn
    · unfold cspaceDstAdmitted SystemState.getCNode? at hD ⊢; rw [hO]; exact hD
  · rw [hR]
    have hF := finaliseFinalObject_frame T st hInv
    generalize finaliseFinalObject T st = s1 at hF
    -- the finalisation writes no CNode
    have hCN : ∀ (k : SeLe4n.ObjId) cn, st.objects[k]? = some (KernelObject.cnode cn) →
        s1.objects[k]? = some (KernelObject.cnode cn) := by
      intro k cn hk
      rcases hF.write k with e | ⟨pre, post, hp, hq, ht, -, hw⟩
      · rw [e, hk]
      · rw [hk] at hp; cases hp
        exact absurd rfl hw.not_cnode
    have hL1 : s1.lookupSlotCap src = some cap := by
      unfold SystemState.lookupSlotCap SystemState.lookupCNode at hL ⊢
      cases hk : st.objects[src.cnode]? with
      | none => rw [hk] at hL; cases hL
      | some o =>
        rw [hk] at hL
        cases o with
        | cnode cn => rw [hCN _ _ hk]; exact hL
        | _ => cases hL
    have hU1 : ∀ n, cap.target = .object n → s1.getUntyped? n = none := by
      intro n hn; rw [hF.getUntyped?]; exact hU n hn
    have hD1 : cspaceDstAdmitted dst s1 = true := by
      unfold cspaceDstAdmitted SystemState.getCNode? at hD ⊢
      cases hk : st.objects[dst.cnode]? with
      | none => rw [hk] at hD; cases hD
      | some o =>
        rw [hk] at hD
        cases o with
        | cnode cn => rw [hCN _ _ hk]; exact hD
        | _ => cases hD
    have hInv1 := hF.invExt
    refine ⟨by rw [retireFinalObject_lookupSlotCap ec T R s1 hInv1 src]; exact hL1,
      fun n hn => retireFinalObject_getUntyped?_none ec T R s1 hInv1 (hU1 n hn), ?_⟩
    have hW := (retireFinalObject_frame ec T R s1 hInv1).2.2.2.2
    unfold cspaceDstAdmitted SystemState.getCNode? at hD1 ⊢
    rcases hW dst.cnode with e | ⟨hx, -, -⟩ | ⟨_, _, _, -, -, -, hP0, -, -⟩
    · rw [e]; exact hD1
    · rcases hX with h0 | hne
      · subst h0; rw [retireFinalObject_zero_objects]; exact hD1
      · exact absurd hx.symm hne
    · rw [hP0] at hD1; cases hD1

/-- **The node slot's notification capability, read**: the capability and the
notification it names. -/
theorem irqNodeHoldsNotificationCap_parts {st : SystemState} {line : Nat}
    (h : irqNodeHoldsNotificationCap st line = true) :
    ∃ c n ntf, st.slotCapAt ⟨irqNodeId line, irqNodeSlot⟩ = some c ∧ c.target = .object n ∧
      st.getNotification? n = some ntf := by
  unfold irqNodeHoldsNotificationCap at h
  cases hc : st.slotCapAt ⟨irqNodeId line, irqNodeSlot⟩ with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    dsimp only at h
    cases ht : c.target with
    | object n =>
      rw [ht] at h
      obtain ⟨ntf, hN⟩ := Option.isSome_iff_exists.mp h
      exact ⟨c, n, ntf, rfl, ht, hN⟩
    | _ => rw [ht] at h; cases h

/-- **The zombie delete of a slot holding a notification capability is one
finalising delete**: a notification holds no capability, so the loop does not
run (`zombieSlotClass` is `leaf`), and the capability names no page or table, so
the delete's teardown has nothing to take out. -/
theorem zombieDeleteRun_of_notificationCap (ec : Concurrency.CoreId) {st : SystemState}
    {line : Nat} (hC : cnodeInvoked (irqNodeId line) st = true)
    (h : irqNodeHoldsNotificationCap st line = true) :
    zombieDeleteRun ec (irqNodeAddr line).cnode (irqNodeAddr line).slot st =
      if cspaceDeleteAdmitted (irqNodeAddr line) st then cspaceDeletePerform (irqNodeAddr line) st
      else retireFinalisedObject ec (slotRetireTarget st (irqNodeId line) irqNodeSlot)
        (st.slotFinalObject (irqNodeId line) irqNodeSlot)
        (cspaceDeletePerform (irqNodeAddr line) st) := by
  obtain ⟨c, n, ntf, hc, ht, hN⟩ := irqNodeHoldsNotificationCap_parts h
  have hON : st.objects[n]? = some (.notification ntf) :=
    (SystemState.getNotification?_eq_some_iff st n ntf).mp hN
  unfold zombieDeleteRun
  split
  · rfl
  · next hD =>
    have hCls : zombieSlotClass st (irqNodeId line) irqNodeSlot = .leaf := by
      unfold zombieSlotClass slotRetireTarget
      rw [hc]
      simp only [ht]
      split
      · split
        · rfl
        · simp only [SystemState.getObject?, hON]
          rfl
      · simp
    rw [show (irqNodeAddr line).cnode = irqNodeId line from rfl,
      show (irqNodeAddr line).slot = irqNodeSlot from rfl,
      ite_eq_left hCls]
    unfold zombieDeleteSlot
    rw [ite_eq_left (cspaceDeleteFinalisingAdmitted_of_cnodeInvoked
      (addr := ⟨irqNodeId line, irqNodeSlot⟩) hC)]
    unfold cspaceDeleteFinalisingPerformAt
    rw [ite_eq_right (show ¬ cspaceDeleteAdmitted ⟨irqNodeId line, irqNodeSlot⟩ st = true from hD)]
    unfold cspaceDeleteTeardownAt
    dsimp only
    have hNoPT : st.getPageTable? n = none := by
      unfold SystemState.getPageTable?; rw [hON]
    have hNoF : st.getFrame? n = none := by
      unfold SystemState.getFrame?; rw [hON]
    have hT : slotPageTables st ⟨irqNodeId line, irqNodeSlot⟩ = [] := by
      simp [slotPageTables, hc, capabilityPageTable, ht, hNoPT]
    have hM : slotMappedPages st ⟨irqNodeId line, irqNodeSlot⟩ = [] := by
      cases hm : c.mapping <;> simp [slotMappedPages, hc, capabilityMappedPage, ht, hNoF, hm]
    rw [hT, hM, finaliseDestroyedCapabilitiesState_nil]
    rfl

/-- **The bind's copy over the node slot's notification capability is the
copy**: after the node slot's delete — the plain one, or the final delete that
retires the notification it named — the copy's checks hold, the retired
notification being no CNode.  So on a well-formed object table the
delete-and-copy of `irqHandlerSetNotification` is its writes. -/
theorem irqHandlerSetNotification_overFinal_copy (ec : Concurrency.CoreId) {line : Nat}
    {src : CSpaceAddr} {cap : Capability} {st : SystemState} (hInv : st.objects.invExt)
    (hL : st.lookupSlotCap src = some cap) (hA : irqNotificationCapAdmitted st cap = true)
    (hC : cnodeInvoked (irqNodeId line) st = true)
    (hO : irqHandlerSetNotificationOverFinal st line src.cnode cap = true) :
    cspaceCopy src (irqNodeAddr line) .full
        (zombieDeleteRun ec (irqNodeAddr line).cnode (irqNodeAddr line).slot st) =
      .ok ((), irqHandlerSetNotificationOverFinalPerform ec line src st) := by
  unfold irqHandlerSetNotificationOverFinal at hO
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hO
  obtain ⟨⟨⟨hNN, hS⟩, hN⟩, hSA⟩ := hO
  obtain ⟨hL0, hU0, hD0, hI0⟩ := irqHandlerSetNotification_deleteCopyAdmitted hInv hL hA hS hSA
  unfold irqHandlerSetNotificationOverFinalPerform
  apply cspaceCopy_of_admitted
  rw [zombieDeleteRun_of_notificationCap ec hC hN]
  split
  · exact cspaceCopyAdmitted_of_parts hL0 hNN hU0 hD0
  · obtain ⟨c, n, ntf, hc, ht, hNt⟩ := irqNodeHoldsNotificationCap_parts hN
    have hX : slotRetireTarget st (irqNodeId line) irqNodeSlot = 0 ∨
        (⟨slotRetireTarget st (irqNodeId line) irqNodeSlot⟩ : SeLe4n.ObjId) ≠
          (irqNodeAddr line).cnode := by
      unfold slotRetireTarget
      rw [hc]
      simp only [ht]
      split
      · right
        intro (hE : n = irqNodeId line)
        subst hE
        have hON := (SystemState.getNotification?_eq_some_iff st _ ntf).mp hNt
        unfold cnodeInvoked SystemState.getCNode? at hC
        rw [hON] at hC; cases hC
      · left; rfl
    obtain ⟨hL1, hU1, hD1⟩ := retireFinalisedObject_copyParts ec _ _ hI0 hX hL0 hU0 hD0
    exact cspaceCopyAdmitted_of_parts hL1 hNN hU1 hD1

/-- **The interrupt-node invariant**, seL4's for its `irq_node` slots (they are
unaddressable from user CSpaces and hold a notification capability or
nothing): for every line, the node's one slot is addressable; the slot is empty
or holds a notification capability (`irqNodeHoldsNotificationCap`); and no
capability a CNode slot or a thread's CSpace root holds names a node, so no
capability address reaches a node's slot. -/
def irqNodesWellFormed (st : SystemState) : Prop :=
  ∀ line,
    (∀ cn, st.getCNode? (irqNodeId line) = some cn → cn.slotAddressable irqNodeSlot = true) ∧
    (st.slotCapAt (irqNodeAddr line) = none ∨ irqNodeHoldsNotificationCap st line = true) ∧
    (∀ id cn s c, st.getCNode? id = some cn → cn.lookup s = some c →
      c.target ≠ .object (irqNodeId line)) ∧
    (∀ t tcb root, st.getTcb? t = some tcb → tcb.cspaceRootCap = some root →
      root.target ≠ .object (irqNodeId line))

/-- **No state the bind refuses with `illegalState` is reachable under the
interrupt-node invariant**: for a notification capability with the send right
that a caller's capability address names, on a line with its node, the bind is
written in place over the plain delete or over the final delete of the
notification capability the node slot holds.  The capability is in no node (no
capability address reaches one), the node slot is addressable, and it is empty
(a plain delete) or holds a notification capability. -/
theorem irqHandlerSetNotificationInPlace_or_overFinal {st : SystemState} {line : Nat}
    {t : SeLe4n.ThreadId} {tcb : TCB} {addr : SeLe4n.CPtr} {srcCnode : SeLe4n.ObjId}
    {srcSlot : SeLe4n.Slot} {cap : Capability}
    (hW : irqNodesWellFormed st) (hT : st.getTcb? t = some tcb)
    (hLk : lookupSlot tcb addr st = .ok ⟨srcCnode, srcSlot⟩)
    (hA : irqNotificationCapAdmitted st cap = true)
    (hC : cnodeInvoked (irqNodeId line) st = true) :
    (irqHandlerSetNotificationInPlace st line srcCnode cap ||
      irqHandlerSetNotificationOverFinal st line srcCnode cap) = true := by
  obtain ⟨hAddr, hSlot, hStored, hRoot⟩ := hW line
  have hNull : cap.isNotNull = true := by
    unfold irqNotificationCapAdmitted at hA
    unfold Capability.isNotNull Capability.isNull
    cases hTg : cap.target with
    | object n =>
      rw [hTg] at hA
      simp only [Bool.and_eq_true] at hA
      have hB : cap.rights.word ≠ 0 := by
        intro h0
        have h1 := hA.1
        simp [Capability.hasRight, AccessRightSet.mem, h0] at h1
      simp [hB]
    | _ => rfl
  have hSrc : srcCnode ≠ irqNodeId line := by
    intro hEq
    unfold lookupSlot lookupSlotFrom at hLk
    cases hR : tcb.cspaceRootCap with
    | none => rw [hR] at hLk; cases hLk
    | some root =>
      rw [hR] at hLk
      simp only at hLk
      cases hB : resolveAddressBits root addr 64 st with
      | error f => rw [hB] at hLk; cases hLk
      | ok p =>
        obtain ⟨ref, rem⟩ := p
        rw [hB] at hLk
        simp only [Except.ok.injEq] at hLk
        subst hLk
        rcases resolveAddressBits_cnode_named root addr 64 st _ rem hB with h | ⟨id, cn, s, c, hCn, hL, h⟩
        · exact hRoot t tcb root hT hR (by rw [h, hEq])
        · exact hStored id cn s c hCn hL (by rw [h, hEq])
  obtain ⟨cn, hCn⟩ : ∃ cn, st.getCNode? (irqNodeId line) = some cn := by
    unfold cnodeInvoked at hC
    cases h : st.getCNode? (irqNodeId line) with
    | none => rw [h] at hC; cases hC
    | some cn => exact ⟨cn, rfl⟩
  have hSA : (match st.getCNode? (irqNodeId line) with
      | some cn => cn.slotAddressable irqNodeSlot
      | none => false) = true := by
    rw [hCn]; exact hAddr cn hCn
  have hSrc' : (srcCnode != irqNodeId line) = true := by simpa using hSrc
  rcases hSlot with hE | hN
  · have hD : cspaceDeleteAdmitted (irqNodeAddr line) st = true := by
      have hObj := (SystemState.getCNode?_eq_some_iff st _ cn).mp hCn
      unfold cspaceDeleteAdmitted
      have hE' := hE
      unfold SystemState.slotCapAt at hE'
      simp only [irqNodeAddr, SystemState.getObject?, hObj] at hE' ⊢
      simp [hE', KernelObject.holdsSlots]
    unfold irqHandlerSetNotificationInPlace irqHandlerSetNotificationInPlaceOf
    simp [hNull, hSrc', hD, hSA]
  · unfold irqHandlerSetNotificationOverFinal
    simp [hNull, hSrc', hN, hSA]

/-- **What a successful `seL4_IRQHandler_SetNotification` is**, on any state:
the source admitted, the node slot's delete, then the copy into it, or, on the
in-place branch, the plain delete and the copy's writes. -/
theorem irqHandlerSetNotification_ok_cases {ec : Concurrency.CoreId} {line : Nat}
    {src : CSpaceAddr} {st st' : SystemState}
    (h : irqHandlerSetNotification ec line src st = .ok ((), st')) :
    ∃ cap st1, st.lookupSlotCap src = some cap ∧ irqNotificationCapAdmitted st cap = true ∧
      cnodeInvoked (irqNodeId line) st = true ∧
      cspaceDeleteSlotZombie ec (irqNodeAddr line) st = .ok ((), st1) ∧
      (cspaceCopy src (irqNodeAddr line) .full st1 = .ok ((), st') ∨
        st' = cspaceCopyPerform src (irqNodeAddr line) .full st1) := by
  unfold irqHandlerSetNotification at h
  cases hL : st.lookupSlotCap src with
  | none => rw [hL] at h; cases h
  | some cap =>
    rw [hL] at h
    simp only at h
    by_cases hA : irqNotificationCapAdmitted st cap = true
    · by_cases hC : cnodeInvoked (irqNodeId line) st = true
      · simp only [hA, hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hP : irqHandlerSetNotificationInPlace st line src.cnode cap = true
        · simp only [hP, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
          subst h
          exact ⟨cap, _, rfl, hA, hC, irqHandlerSetNotification_inPlace_delete hC hP, .inr rfl⟩
        · simp only [hP, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hO : irqHandlerSetNotificationOverFinal st line src.cnode cap = true
          · simp only [hO, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
            subst h
            exact ⟨cap, _, rfl, hA, hC, cspaceDeleteSlotZombie_of_admitted
              (cspaceDeleteFinalisingAdmitted_of_cnodeInvoked hC), .inr rfl⟩
          simp only [hO, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      · simp only [Bool.not_eq_true] at hC
        simp [hA, hC] at h
    · simp only [Bool.not_eq_true] at hA
      simp [hA] at h

/-- **What a successful `seL4_IRQHandler_SetNotification` is**, on a
well-formed object table: the source admitted, the node slot's delete, then the
copy into it, the in-place branch being that delete and copy
(`irqHandlerSetNotification_inPlace_copy`). -/
theorem irqHandlerSetNotification_ok {ec : Concurrency.CoreId} {line : Nat}
    {src : CSpaceAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (h : irqHandlerSetNotification ec line src st = .ok ((), st')) :
    ∃ cap st1, st.lookupSlotCap src = some cap ∧ irqNotificationCapAdmitted st cap = true ∧
      cnodeInvoked (irqNodeId line) st = true ∧
      cspaceDeleteSlotZombie ec (irqNodeAddr line) st = .ok ((), st1) ∧
      cspaceCopy src (irqNodeAddr line) .full st1 = .ok ((), st') := by
  unfold irqHandlerSetNotification at h
  cases hL : st.lookupSlotCap src with
  | none => rw [hL] at h; cases h
  | some cap =>
    rw [hL] at h
    simp only at h
    by_cases hA : irqNotificationCapAdmitted st cap = true
    · by_cases hC : cnodeInvoked (irqNodeId line) st = true
      · simp only [hA, hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hP : irqHandlerSetNotificationInPlace st line src.cnode cap = true
        · simp only [hP, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
          subst h
          exact ⟨cap, _, rfl, hA, hC, irqHandlerSetNotification_inPlace_delete hC hP,
            irqHandlerSetNotification_inPlace_copy hObjInv hL hA hP⟩
        · simp only [hP, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hO : irqHandlerSetNotificationOverFinal st line src.cnode cap = true
          · simp only [hO, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
            subst h
            exact ⟨cap, _, rfl, hA, hC, cspaceDeleteSlotZombie_of_admitted
              (cspaceDeleteFinalisingAdmitted_of_cnodeInvoked hC),
              irqHandlerSetNotification_overFinal_copy ec hObjInv hL hA hC hO⟩
          simp only [hO, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      · simp only [Bool.not_eq_true] at hC
        simp [hA, hC] at h
    · simp only [Bool.not_eq_true] at hA
      simp [hA] at h

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_IRQHandler_Clear`**: the line's node slot emptied by the finalising
delete (`cspaceDeleteSlotZombie`, seL4's `cteDeleteOne`), so the line signals
nothing until a notification is set again. -/
noncomputable def irqHandlerClear (executingCore : Concurrency.CoreId) (line : Nat) : Kernel Unit :=
  fun st =>
    if !cnodeInvoked (irqNodeId line) st then .error .objectNotFound
    else cspaceDeleteSlotZombie executingCore (irqNodeAddr line) st

end SeLe4n.Kernel
