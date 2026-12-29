-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.DeleteWrites

/-! # The physical writes the interrupt controls append

Putting a line at `IRQSignal` or `IRQInactive` (`setIrqLineSignal`, in
`DeleteWrites`) records the controller's one mask write; `seL4_IRQControl_Get`
makes that write and then installs the handler capability, which records
nothing.  A handler's bind over a plain delete records nothing; over a
notification capability it runs the zombie delete (≤ 1,020), and so does the
clear.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **`seL4_IRQControl_Get`'s writes append exactly the line's mask write.** -/
theorem irqControlGetPerform (hP : ∀ w, w.teardownShape → P w) (control dst : CSpaceAddr)
    (line : Nat) (st : SystemState) :
    WritesStage P 1 st (Kernel.irqControlGetPerform control dst line st) := by
  unfold Kernel.irqControlGetPerform
  exact (setIrqLineSignal st line true (hP _ trivial)).trans
    (of_ledger_eq (k := 0) (by simp) (by simp))

/-- **`seL4_IRQControl_Get` appends at most one write.** -/
theorem irqControlGet (hP : ∀ w, w.teardownShape → P w) {control dst : CSpaceAddr}
    {line : Nat} {st st' : SystemState}
    (h : Kernel.irqControlGet control dst line st = .ok ((), st')) : WritesStage P 1 st st' := by
  unfold Kernel.irqControlGet at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h;
       exact irqControlGetPerform hP control dst line st)

/-- **The live `seL4_IRQControl_Get` arm appends at most one write.** -/
theorem irqControlGetFromCap (hP : ∀ w, w.teardownShape → P w) {tid : SeLe4n.ThreadId}
    {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SyscallArgDecode.IrqControlGetArgs} {st st' : SystemState}
    (h : Kernel.irqControlGetFromCap tid srcAddr root? args? st = .ok ((), st')) :
    WritesStage P 1 st st' := by
  unfold Kernel.irqControlGetFromCap at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact irqControlGet hP h

/-- **A handler's bind over a plain delete appends nothing.** -/
theorem irqHandlerSetNotificationPerform {k : Nat} (line : Nat) (src : CSpaceAddr)
    (st : SystemState) :
    WritesStage P k st (Kernel.irqHandlerSetNotificationPerform line src st) := by
  unfold Kernel.irqHandlerSetNotificationPerform
  exact of_ledger_eq (by simp) (by simp)

/-- **A handler's bind over a notification capability appends at most 1,020
writes**: the zombie delete of the node slot, then the copy. -/
theorem irqHandlerSetNotificationOverFinalPerform (ec : Concurrency.CoreId)
    (hP : ∀ w, w.teardownShape → P w) (line : Nat) (src : CSpaceAddr) (st : SystemState)
    (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity) :
    WritesStage P 1020 st (Kernel.irqHandlerSetNotificationOverFinalPerform ec line src st) := by
  unfold Kernel.irqHandlerSetNotificationOverFinalPerform
  exact (zombieDeleteRun ec hP (irqNodeAddr line).cnode (irqNodeAddr line).slot st hW).trans
    (of_ledger_eq (k := 0) (by simp) (by simp))

/-- **`seL4_IRQHandler_SetNotification` appends at most 1,020 writes.** -/
theorem irqHandlerSetNotification (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {line : Nat} {src : CSpaceAddr} {st st' : SystemState}
    (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.irqHandlerSetNotification ec line src st = .ok ((), st')) :
    WritesStage P 1020 st st' := by
  unfold Kernel.irqHandlerSetNotification at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h;
       first
        | exact irqHandlerSetNotificationPerform line src st
        | exact irqHandlerSetNotificationOverFinalPerform ec hP line src st hW)

/-- **`seL4_IRQHandler_Clear` appends at most 1,020 writes**: the node slot's
finalising delete. -/
theorem irqHandlerClear (ec : Concurrency.CoreId) (hP : ∀ w, w.teardownShape → P w)
    {line : Nat} {st st' : SystemState}
    (hW : st.pendingPhysicalWrites.length ≤ ledgerCapacity)
    (h : Kernel.irqHandlerClear ec line st = .ok ((), st')) : WritesStage P 1020 st st' := by
  unfold Kernel.irqHandlerClear at h
  split at h
  · cases h
  · exact cspaceDeleteSlotZombie ec hP hW h

end WritesStage

end SeLe4n.Kernel
