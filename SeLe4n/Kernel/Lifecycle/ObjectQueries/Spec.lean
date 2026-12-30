-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.SchedContext.YieldLink

/-!
# Describing an untyped and querying a slot (WS-SX SX77.2)

Two seLe4n extensions, for a component that rebuilds its records after a
restart (Odo's VM manager, Odo X17).  seL4 tells user space an untyped's
address and size once, in its boot information, and has no call that says
whether a slot holds a capability.

* `Untyped_Describe` (label 91), on an untyped capability: the untyped's
  physical start, its size in bytes, whether it covers device memory, and the
  invoked capability's free index (seL4's `capFreeIndex`), in the caller's
  first four message registers.  A capability with no derivation child is
  reset by its next retype (`retypeFreeIndex`), so a nonzero index on a
  capability with no child means that everything carved from it was deleted.
  The model's untyped has a size in bytes, not a power of two, so the size is
  answered in bytes.
* `CNode_SlotOccupied` (label 92), on a CNode capability with its read right:
  `1` in the first message register when the slot the first message word names
  holds a capability, else `0`.  The slot is read as the delete reads it
  (`decodeCSpaceDeleteArgs`), so a slot past the CNode's end reads as empty.

Each reads only the invoked capability and the object it names, and writes
only the caller's reply registers, as `GetAddress` does
(`Architecture.pageGetAddressOnCore`): the reply is written only for a caller
that trapped with `Call`.
-/

namespace SeLe4n.Kernel.Lifecycle.ObjectQueries

open SeLe4n.Model

/-- The message-info word of a four-register kernel reply: length 4, no
capabilities, label `0`. -/
def describeInfoWord : UInt64 :=
  (({ length := 4, extraCaps := 0, label := 0 } : MessageInfo).encode).toUInt64

/-- **A register file after `Untyped_Describe`'s reply** of `a`, `b`, `c` and
`d`: the badge register zeroed, the four-register message info in `x1`, the
words in `x2`-`x5`, unless `callOnly` holds and the file's syscall-number
register does not hold `Call`'s word, when nothing is written (as
`RegisterFile.withConsumedMsg`). -/
@[inline] def describeReplyFile (rf : SeLe4n.RegisterFile) (a b c d : UInt64)
    (callOnly : Bool) : SeLe4n.RegisterFile :=
  let keep := callOnly && !(SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.syscallNumReg ==
    SeLe4n.Model.Syscall.call.word)
  { rf with x0 := if keep then rf.x0 else 0,
            x1 := if keep then rf.x1 else describeInfoWord,
            x2 := if keep then rf.x2 else a,
            x3 := if keep then rf.x3 else b,
            x4 := if keep then rf.x4 else c,
            x5 := if keep then rf.x5 else d }

/-- A thread after `Untyped_Describe`'s reply (`describeReplyFile`). -/
@[inline] def _root_.SeLe4n.Model.TCB.withDescribeReply (t : TCB) (a b c d : UInt64)
    (callOnly : Bool) : TCB :=
  { t with registerContext := describeReplyFile t.registerContext a b c d callOnly }

/-- The device flag as a word. -/
@[inline] def boolWord (b : Bool) : UInt64 := b.toUInt64

/-- **`Untyped_Describe`** on the executing core `c`: the untyped `utId`'s
start, size and device flag and the invoked capability's free index
`freeIndex`, written into the core's current thread's first four message
registers, for a caller that trapped with `Call`.  A core with no current
thread has no caller (`.illegalState`), and an id that names no untyped
`.invalidCapability 0`; neither is met on a well-formed entry. -/
noncomputable def untypedDescribeOnCore (utId : SeLe4n.ObjId) (freeIndex : UInt64)
    (c : Concurrency.CoreId) (st : SystemState) : Except KernelError SystemState :=
  match st.scheduler.currentOnCore c with
  | none => .error .illegalState
  | some caller =>
    match st.getUntyped? utId with
    | none => .error (.invalidCapability 0)
    | some ut => .ok (st.updateTcb caller (TCB.withDescribeReply · ut.regionBase.word
        ut.regionSizeWord (boolWord ut.isDevice) freeIndex true))

/-- A `Untyped_Describe` that succeeds writes the core's current thread's
reply registers and nothing else. -/
theorem untypedDescribeOnCore_ok {utId : SeLe4n.ObjId} {fi : UInt64} {c : Concurrency.CoreId}
    {st st' : SystemState} (h : untypedDescribeOnCore utId fi c st = .ok st') :
    ∃ (caller : SeLe4n.ThreadId) (w : UInt64 × UInt64 × UInt64), st.scheduler.currentOnCore c = some caller ∧
      st' = st.updateTcb caller (TCB.withDescribeReply · w.1 w.2.1 w.2.2 fi true) := by
  unfold untypedDescribeOnCore at h
  split at h
  · cases h
  · rename_i caller hCur
    split at h
    · cases h
    · cases h; exact ⟨caller, (_, _, _), hCur, rfl⟩

/-- **`CNode_SlotOccupied`** on the executing core `c`: `1` in the core's
current thread's first message register when slot `slot` of the CNode
`cnodeId` holds a capability, else `0` (`TCB.withConsumedMsg`, written for a
caller that trapped with `Call`).  A core with no current thread has no caller
(`.illegalState`), and an id that names no CNode `.invalidCapability 0`;
neither is met on a well-formed entry. -/
noncomputable def cnodeSlotOccupiedOnCore (cnodeId : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (c : Concurrency.CoreId) (st : SystemState) : Except KernelError SystemState :=
  match st.scheduler.currentOnCore c with
  | none => .error .illegalState
  | some caller =>
    match st.getCNode? cnodeId with
    | none => .error (.invalidCapability 0)
    | some cn => .ok (st.updateTcb caller
        (TCB.withConsumedMsg · (boolWord (CNode.occupiedAt cn.caps slot)) true))

/-- A `CNode_SlotOccupied` that succeeds writes the core's current thread's
reply registers and nothing else. -/
theorem cnodeSlotOccupiedOnCore_ok {cnodeId : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    {c : Concurrency.CoreId} {st st' : SystemState}
    (h : cnodeSlotOccupiedOnCore cnodeId slot c st = .ok st') :
    ∃ caller w, st.scheduler.currentOnCore c = some caller ∧
      st' = st.updateTcb caller (TCB.withConsumedMsg · w true) := by
  unfold cnodeSlotOccupiedOnCore at h
  split at h
  · cases h
  · rename_i caller hCur
    split at h
    · cases h
    · cases h; exact ⟨caller, _, hCur, rfl⟩

/-! ### Checks read before the write

Each query's checks (a current thread on the core and the object at the
invoked id), its write once they pass, and its refusal otherwise, so the
compiled dispatch reads the checks in place before it writes. -/

/-- `Untyped_Describe`'s checks. -/
@[inline] def untypedDescribeAdmitted (st : SystemState) (utId : SeLe4n.ObjId)
    (c : Concurrency.CoreId) : Bool :=
  (st.scheduler.currentOnCore c).isSome && (st.getUntyped? utId).isSome

/-- `Untyped_Describe`'s write once admitted. -/
@[inline] def untypedDescribePerform (st : SystemState) (utId : SeLe4n.ObjId) (fi : UInt64)
    (c : Concurrency.CoreId) : SystemState :=
  match st.scheduler.currentOnCore c, st.getUntyped? utId with
  | some caller, some ut => st.updateTcb caller (TCB.withDescribeReply · ut.regionBase.word
      ut.regionSizeWord (boolWord ut.isDevice) fi true)
  | _, _ => st

/-- A query's refusal when not admitted, read in place: no caller, or no
object of the kind at the invoked id. -/
@[inline] def queryRefusal (st : SystemState) (c : Concurrency.CoreId) : KernelError :=
  match st.scheduler.currentOnCore c with
  | none => .illegalState
  | some _ => .invalidCapability 0

theorem untypedDescribeOnCore_of_admitted (st : SystemState) (utId : SeLe4n.ObjId) (fi : UInt64)
    (c : Concurrency.CoreId) (h : untypedDescribeAdmitted st utId c = true) :
    untypedDescribeOnCore utId fi c st = .ok (untypedDescribePerform st utId fi c) := by
  unfold untypedDescribeAdmitted at h
  unfold untypedDescribeOnCore untypedDescribePerform
  cases hC : st.scheduler.currentOnCore c with
  | none => rw [hC] at h; cases h
  | some caller =>
    cases hU : st.getUntyped? utId with
    | none => rw [hC, hU] at h; cases h
    | some ut => rfl

theorem untypedDescribeOnCore_of_refused (st : SystemState) (utId : SeLe4n.ObjId) (fi : UInt64)
    (c : Concurrency.CoreId) (h : untypedDescribeAdmitted st utId c = false) :
    untypedDescribeOnCore utId fi c st = .error (queryRefusal st c) := by
  unfold untypedDescribeAdmitted at h
  unfold untypedDescribeOnCore queryRefusal
  cases hC : st.scheduler.currentOnCore c with
  | none => rfl
  | some caller =>
    cases hU : st.getUntyped? utId with
    | none => rfl
    | some ut => rw [hC, hU] at h; cases h

/-- `CNode_SlotOccupied`'s checks. -/
@[inline] def cnodeSlotOccupiedAdmitted (st : SystemState) (cnodeId : SeLe4n.ObjId)
    (c : Concurrency.CoreId) : Bool :=
  (st.scheduler.currentOnCore c).isSome && (st.getCNode? cnodeId).isSome

/-- `CNode_SlotOccupied`'s write once admitted. -/
@[inline] def cnodeSlotOccupiedPerform (st : SystemState) (cnodeId : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (c : Concurrency.CoreId) : SystemState :=
  match st.scheduler.currentOnCore c, st.getCNode? cnodeId with
  | some caller, some cn => st.updateTcb caller
      (TCB.withConsumedMsg · (boolWord (CNode.occupiedAt cn.caps slot)) true)
  | _, _ => st

theorem cnodeSlotOccupiedOnCore_of_admitted (st : SystemState) (cnodeId : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (c : Concurrency.CoreId)
    (h : cnodeSlotOccupiedAdmitted st cnodeId c = true) :
    cnodeSlotOccupiedOnCore cnodeId slot c st = .ok (cnodeSlotOccupiedPerform st cnodeId slot c) := by
  unfold cnodeSlotOccupiedAdmitted at h
  unfold cnodeSlotOccupiedOnCore cnodeSlotOccupiedPerform
  cases hC : st.scheduler.currentOnCore c with
  | none => rw [hC] at h; cases h
  | some caller =>
    cases hN : st.getCNode? cnodeId with
    | none => rw [hC, hN] at h; cases h
    | some cn => rfl

theorem cnodeSlotOccupiedOnCore_of_refused (st : SystemState) (cnodeId : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (c : Concurrency.CoreId)
    (h : cnodeSlotOccupiedAdmitted st cnodeId c = false) :
    cnodeSlotOccupiedOnCore cnodeId slot c st = .error (queryRefusal st c) := by
  unfold cnodeSlotOccupiedAdmitted at h
  unfold cnodeSlotOccupiedOnCore queryRefusal
  cases hC : st.scheduler.currentOnCore c with
  | none => rfl
  | some caller =>
    cases hN : st.getCNode? cnodeId with
    | none => rfl
    | some cn => rw [hC, hN] at h; cases h

end SeLe4n.Kernel.Lifecycle.ObjectQueries
