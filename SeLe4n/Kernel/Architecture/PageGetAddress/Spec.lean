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
# A frame's physical address (WS-SX SX77.1)

seL4's `ARMPageGetAddress` (label 52, `decodeARMFrameInvocation` and
`performPageGetAddress` in 17.0.0's `arch/arm/64/kernel/vspace.c`): the
physical address of the frame the invoked capability names, returned in the
caller's first message register with the badge register zeroed and a
one-register message info, written only when the caller trapped with `Call`
(`performPageGetAddress`'s `if (call)`).  It reads no message word, checks no
right and works on a frame whether or not it is mapped.  The reply has the
shape `setConsumed` writes, so it is `TCB.withConsumedMsg` with `callOnly`.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **seL4's `ARMPageGetAddress`** on the executing core `c`: the frame
`frameId`'s base, written into the core's current thread's first message
register (`TCB.withConsumedMsg`, written for a thread that trapped with
`Call`).  A core with no current thread has no caller (`.illegalState`, as the
Consumed invocation), and an id that names no frame `.invalidCapability 0`;
neither is met on a well-formed entry. -/
noncomputable def pageGetAddressOnCore (frameId : SeLe4n.ObjId) (c : Concurrency.CoreId)
    (st : SystemState) : Except KernelError SystemState :=
  match st.scheduler.currentOnCore c with
  | none => .error .illegalState
  | some caller =>
    match st.getFrame? frameId with
    | none => .error (.invalidCapability 0)
    | some f => .ok (st.updateTcb caller (TCB.withConsumedMsg · f.base.word true))

/-- A `GetAddress` that succeeds writes the core's current thread's reply
registers and nothing else. -/
theorem pageGetAddressOnCore_ok {frameId : SeLe4n.ObjId} {c : Concurrency.CoreId}
    {st st' : SystemState} (h : pageGetAddressOnCore frameId c st = .ok st') :
    ∃ caller w, st.scheduler.currentOnCore c = some caller ∧
      st' = st.updateTcb caller (TCB.withConsumedMsg · w true) := by
  unfold pageGetAddressOnCore at h
  split at h
  · cases h
  · rename_i caller hCur
    split at h
    · cases h
    · cases h; exact ⟨caller, _, hCur, rfl⟩

/-- `GetAddress`'s checks, read before its write: a current thread on the core
and a frame at the invoked object. -/
@[inline] def pageGetAddressAdmitted (st : SystemState) (frameId : SeLe4n.ObjId)
    (c : Concurrency.CoreId) : Bool :=
  (st.scheduler.currentOnCore c).isSome && (st.getFrame? frameId).isSome

/-- `GetAddress`'s write once admitted. -/
@[inline] def pageGetAddressPerform (st : SystemState) (frameId : SeLe4n.ObjId)
    (c : Concurrency.CoreId) : SystemState :=
  match st.scheduler.currentOnCore c, st.getFrame? frameId with
  | some caller, some f => st.updateTcb caller (TCB.withConsumedMsg · f.base.word true)
  | _, _ => st

/-- `GetAddress`'s refusal when not admitted, read in place. -/
@[inline] def pageGetAddressRefusal (st : SystemState) (c : Concurrency.CoreId) : KernelError :=
  match st.scheduler.currentOnCore c with
  | none => .illegalState
  | some _ => .invalidCapability 0

theorem pageGetAddressOnCore_of_admitted (st : SystemState) (frameId : SeLe4n.ObjId)
    (c : Concurrency.CoreId) (h : pageGetAddressAdmitted st frameId c = true) :
    pageGetAddressOnCore frameId c st = .ok (pageGetAddressPerform st frameId c) := by
  unfold pageGetAddressAdmitted at h
  unfold pageGetAddressOnCore pageGetAddressPerform
  cases hC : st.scheduler.currentOnCore c with
  | none => rw [hC] at h; cases h
  | some caller =>
    cases hF : st.getFrame? frameId with
    | none => rw [hC, hF] at h; cases h
    | some f => rfl

theorem pageGetAddressOnCore_of_refused (st : SystemState) (frameId : SeLe4n.ObjId)
    (c : Concurrency.CoreId) (h : pageGetAddressAdmitted st frameId c = false) :
    pageGetAddressOnCore frameId c st = .error (pageGetAddressRefusal st c) := by
  unfold pageGetAddressAdmitted at h
  unfold pageGetAddressOnCore pageGetAddressRefusal
  cases hC : st.scheduler.currentOnCore c with
  | none => rfl
  | some caller =>
    cases hF : st.getFrame? frameId with
    | none => rfl
    | some f => rw [hC, hF] at h; cases h

end SeLe4n.Kernel.Architecture
