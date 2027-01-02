-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Entry
import SeLe4n.Kernel.InformationFlow.Invariant.FinaliseProjection
import SeLe4n.Platform.Boot.InitialThreads

/-!
# The yield links stay labelled across a kernel entry

A yield link carries the context's consumed time into the yielder's saved
registers when it completes, so the information-flow proofs read
`yieldLinksLabelled`: the context's object label flows to the yielder's thread
label.  An entry that sets no yield-to code keeps it: its run-queue stage's live
half says every slot's code is the pre-state's or clear (`YieldToCodesUnset`),
so `RunQueueEntryStage.yieldLinksLabelled` carries it across every such stage.
The timer, reschedule, fault, unknown-syscall, FP/SIMD and interrupt entries
each have one (`perCoreTimerTickEntryState_runQueueEntryStage` and its
siblings).  The syscall entry sets one code, the yieldTo invocation's on its
caller, past the arm's flow gate, so its stage sets only links the labels admit
(`syscallDispatchEntryState_preserves_yieldLinksLabelled`).

The boot installs no link (`bootFromPlatformCheckedStartedFor_yieldLinksLabelled`),
so the invariant holds of the started boot under every labelling.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Platform SeLe4n.Platform.Boot

/-- **A store whose slots name no yield-to context keeps every link labelled**,
under every labelling. -/
theorem yieldLinksLabelled_of_clear {st : SystemState}
    (h : ∀ k : SeLe4n.ObjId, (objYieldCodes st.objects[k]?).1 = 0) (ctx : LabelingContext) :
    yieldLinksLabelled ctx st :=
  fun k hk => absurd (h k) hk

/-- **An object of boot shape names no yield-to context**: a boot thread yields
to nothing. -/
theorem objYieldCodes_fst_of_bootObjectShapeOffLinks {o : KernelObject}
    (h : bootObjectShapeOffLinks o) : (objYieldCodes (some o)).1 = 0 := by
  cases o with
  | tcb t =>
    show t.yieldToCode = 0
    exact ((h.2.2.2.1 t rfl).2.2.2.2.2.2.2.1)
  | _ => rfl

/-- **The state the started boot installs has its yield links labelled under
every labelling**: the checked boot builds no thread yielding to a context, so
no slot names one. -/
theorem bootFromPlatformCheckedStartedFor_yieldLinksLabelled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) (ctx : LabelingContext) :
    yieldLinksLabelled ctx ist.state :=
  yieldLinksLabelled_of_clear (fun k => by
    cases hk : ist.state.objects[k]? with
    | none => rfl
    | some o =>
      exact objYieldCodes_fst_of_bootObjectShapeOffLinks
        ((bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h).1 k o hk)) ctx

/-- **A run-queue entry stage keeps the yield links labelled**: it sets no
yield-to code. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueEntryStage.yieldLinksLabelled
    {ctx : LabelingContext} {st st' : SystemState} (h : SystemState.RunQueueEntryStage st st')
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hY : yieldLinksLabelled ctx st) :
    yieldLinksLabelled ctx st' :=
  hY.of_unset (h.1.live hInv hR).unset

/-- **The syscall entry keeps the yield links labelled**: the one code it may set
is the yieldTo invocation's on its caller, and the arm's flow gate admits the
context named only where its label flows to the caller's. -/
theorem syscallDispatchEntryState_preserves_yieldLinksLabelled (ctx : LabelingContext)
    (e : Concurrency.CoreId) (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (E : EntryPremises st) (hReady : st.retypeReady)
    (hY : yieldLinksLabelled ctx st) :
    yieldLinksLabelled ctx (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2) :=
  hY.of_setOnly (fun _ _ h => h.2)
    ((syscallDispatchEntryState_runQueueEntryStage ctx e trapped frame bytes n st E hReady).1.live
      E.objInv E.refined).unset

end SeLe4n.Kernel
