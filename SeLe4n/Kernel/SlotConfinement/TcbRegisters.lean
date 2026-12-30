/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.SlotConfinement.IpcArms
import SeLe4n.Kernel.IPC.CrossCore.RestartFootprint
import SeLe4n.Kernel.Lifecycle.TcbRegisters.Theorems

/-!
# The cores the restart and the register operations write (WS-SX SX74.1)

The restart (`.tcbResume`, seL4's `restart`) writes the cores its resume
writes: the cancel and the fault retire before it write none.  The register
operations are built from it, the suspend, a write of one thread's saved
context, the read's reply, the running target's bank on the executing core and
the reschedule flag, so each writes the cores of the suspend and the restart it
runs, and `CopyRegisters` also the executing core.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.Lifecycle.Suspend
open SeLe4n.Kernel.Lifecycle.TcbRegisters

/-- The fault retire writes no per-core slot. -/
theorem retirePendingFaultForResume_confinedToCores (s : SystemState) (t : SeLe4n.ThreadId) :
    observableSlotsConfinedToCores s (retirePendingFaultForResume s t) [] :=
  observableSlotsConfinedToCores_nil_of_scheduler_machine_eq
    (retirePendingFaultForResume_scheduler_eq s t) (retirePendingFaultForResume_machine s t)

/-- **The restart writes the cores of its resume** (`restartThreadOnCoreWriteSet`):
the cancel and the fault retire write none, and the resume its home core and
the executing core, the home core read where the resume reads it. -/
theorem restartThreadOnCore_confinedToCores (st st' : SystemState)
    (vtid : SeLe4n.ValidThreadId) (executingCore : CoreId)
    (sgi : Option (CoreId × Concurrency.SgiKind)) (hInv : st.objects.invExt)
    (hStep : restartThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    observableSlotsConfinedToCores st st'
      (restartThreadOnCoreWriteSet st vtid executingCore) := by
  unfold restartThreadOnCore at hStep
  unfold restartThreadOnCoreWriteSet restartCancelledState?
  split at hStep
  · cases hStep
  rename_i tcb hT
  simp only [hT]
  split at hStep
  · rename_i hI
    simp only [hI, ite_true]
    have h := resumeThreadOnCore_confinedToCores _ _ vtid executingCore sgi hStep
    unfold resumeThreadOnCoreWriteSet at h ⊢
    rw [retirePendingFaultForResume_determineTargetCore st vtid.val hInv] at h
    simpa only [List.nil_append] using
      (retirePendingFaultForResume_confinedToCores st vtid.val).append h
  · rename_i hI
    simp only [hI, Bool.false_eq_true, ite_false]
    split at hStep
    · rename_i hB
      simp only [hB, ite_true]
      have hPre := (restartCancel_confinedToCores st vtid tcb).append
        (retirePendingFaultForResume_confinedToCores (restartCancel st vtid tcb) vtid.val)
      simp only [List.nil_append] at hPre
      dsimp only at hStep
      split at hStep
      · rename_i r hR
        cases hStep
        simpa only [List.nil_append] using
          hPre.append (resumeThreadOnCore_confinedToCores _ _ vtid executingCore sgi hR)
      · cases hStep
        exact hPre.mono (by simp)
    · rename_i hB
      simp only [hB, Bool.false_eq_true, ite_false]
      cases hStep
      exact observableSlotsConfinedToCores_refl _ _

/-- The optional suspend writes the suspend's cores when it runs. -/
theorem suspendIf_confinedToCores (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : CoreId) :
    observableSlotsConfinedToCores st (suspendIf b st vtid c)
      (if b then suspendThreadOnCoreWriteSet st vtid c else []) := by
  rcases suspendIf_cases b st vtid c with e | ⟨sgi, e⟩
  · rw [e]; exact observableSlotsConfinedToCores_refl _ _
  · cases b
    · simp only [suspendIf, Bool.false_eq_true, ite_false]
      exact observableSlotsConfinedToCores_refl _ _
    · simpa only [ite_true] using suspendThreadOnCore_confinedToCores _ _ vtid c sgi e

/-- The optional restart writes the restart's cores when it runs. -/
theorem restartIf_confinedToCores (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : CoreId) (hInv : st.objects.invExt) :
    observableSlotsConfinedToCores st (restartIf b st vtid c)
      (if b then restartThreadOnCoreWriteSet st vtid c else []) := by
  rcases restartIf_cases b st vtid c with e | ⟨sgi, e⟩
  · rw [e]; exact observableSlotsConfinedToCores_refl _ _
  · cases b
    · simp only [restartIf, Bool.false_eq_true, ite_false]
      exact observableSlotsConfinedToCores_refl _ _
    · simpa only [ite_true] using restartThreadOnCore_confinedToCores _ _ vtid c sgi hInv e

/-- A write of one thread's saved context writes no per-core slot. -/
theorem writeContext_confinedToCores (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    observableSlotsConfinedToCores st (writeContext st tid f) [] :=
  observableSlotsConfinedToCores_nil_of_scheduler_machine_eq
    (SystemState.updateTcb_scheduler _ _ _) (writeContext_machine st tid f)

/-- The read's reply writes no per-core slot: it records the overflow words and
rewrites the caller's saved context. -/
theorem readRegistersReply_confinedToCores (st : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) :
    observableSlotsConfinedToCores st (readRegistersReply st caller src n) [] := by
  refine observableSlotsConfinedToCores_nil_of_scheduler_machine_eq ?_
    (readRegistersReply_machine st caller src n)
  rcases readRegistersReply_cases_writes st caller src n with h | ⟨t, g, -, h⟩
  · rw [h]
  · rw [h, SystemState.updateTcb_scheduler, Architecture.recordPhysicalWrites_scheduler]

/-- The running target's bank write writes core `c`'s bank alone. -/
theorem writeRunningBank_confinedToCores (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    observableSlotsConfinedToCores st (writeRunningBank st c tid f) [c] := by
  rcases writeRunningBank_cases st c tid f with e | ⟨-, e⟩
  · rw [e]; exact observableSlotsConfinedToCores_refl _ _
  · rw [e]
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun c' hc' => ?_⟩
    have hne : c ≠ c' := fun h => hc' (h ▸ List.mem_singleton_self c)
    show (st.machine.modifyRegsOnCore c f).regsOnCore c' = st.machine.regsOnCore c'
    rw [MachineState.modifyRegsOnCore_eq, MachineState.regsOnCore_setRegsOnCore_ne _ _ _ _ hne]

/-- The reschedule flag is no observable slot. -/
theorem markReschedulePendingOnCore_confinedToCores (st : SystemState) (c : CoreId) :
    observableSlotsConfinedToCores st (st.markReschedulePendingOnCore c) [] :=
  observableSlotsConfinedToCores_nil_of_scheduler_except_reschedule_machine_eq rfl rfl

/-! ## The register operations -/

/-- **The cores `ReadRegisters` writes**: the suspend's, when it suspends the
source. -/
noncomputable def readRegistersWriteSet (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.ReadRegistersArgs) (c : CoreId) : List CoreId :=
  if args.suspendSource then suspendThreadOnCoreWriteSet st vtid c else []

/-- **The cores `WriteRegisters` writes**: the restart's, read off the state
the register write leaves, when it restarts the target. -/
noncomputable def writeRegistersWriteSet (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.WriteRegistersArgs) (c : CoreId) : List CoreId :=
  match st.scheduler.currentOnCore c with
  | none => []
  | some caller =>
    if args.resumeTarget then
      restartThreadOnCoreWriteSet
        (writeContext st vtid.val fun rf =>
          Architecture.UserContext.writeUserRegisters rf args.count.toNat
            fun i => messageWordOf st caller (i + 2)) vtid c
    else []

/-- **The cores `CopyRegisters` writes**: the source's suspend's, the target's
restart's, read off the state the suspend leaves, and the executing core, whose
bank holds the target's registers while it runs there. -/
noncomputable def copyRegistersWriteSet (st : SystemState) (dest src : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.CopyRegistersArgs) (c : CoreId) : List CoreId :=
  (if args.suspendSource then suspendThreadOnCoreWriteSet st src c else []) ++
    (if args.resumeTarget then
      restartThreadOnCoreWriteSet (suspendIf args.suspendSource st src c) dest c
    else []) ++ [c]

/-- `ReadRegisters` writes the cores `readRegistersWriteSet` names. -/
theorem readRegistersOnCore_confinedToCores (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.ReadRegistersArgs) (c : CoreId) (st st' : SystemState)
    (hStep : readRegistersOnCore vtid args c st = .ok st') :
    observableSlotsConfinedToCores st st' (readRegistersWriteSet st vtid args c) := by
  obtain ⟨caller, -, -, -, -, rfl⟩ := readRegistersOnCore_ok hStep
  simpa only [List.append_nil, readRegistersWriteSet] using
    (suspendIf_confinedToCores args.suspendSource st vtid c).append
      (readRegistersReply_confinedToCores _ caller _ _)

/-- `WriteRegisters` writes the cores `writeRegistersWriteSet` names. -/
theorem writeRegistersOnCore_confinedToCores (vtid : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.WriteRegistersArgs) (c : CoreId) (st st' : SystemState)
    (hInv : st.objects.invExt) (hStep : writeRegistersOnCore vtid args c st = .ok st') :
    observableSlotsConfinedToCores st st' (writeRegistersWriteSet st vtid args c) := by
  obtain ⟨caller, hC, -, -, -, rfl⟩ := writeRegistersOnCore_ok hStep
  unfold writeRegistersWriteSet
  rw [hC]
  simpa only [List.nil_append] using
    (writeContext_confinedToCores st vtid.val _).append
      (restartIf_confinedToCores args.resumeTarget _ vtid c
        (writeContext_objects_invExt st vtid.val _ hInv))

/-- `CopyRegisters` writes the cores `copyRegistersWriteSet` names. -/
theorem copyRegistersOnCore_confinedToCores (dest src : SeLe4n.ValidThreadId)
    (args : Architecture.SyscallArgDecode.CopyRegistersArgs) (c : CoreId) (st st' : SystemState)
    (hInv : st.objects.invExt) (hStep : copyRegistersOnCore dest src args c st = .ok st') :
    observableSlotsConfinedToCores st st' (copyRegistersWriteSet st dest src args c) := by
  obtain ⟨caller, -, -, -, -, -, rfl⟩ := copyRegistersOnCore_ok hStep
  have h2 := (suspendIf_confinedToCores args.suspendSource st src c).append
    (restartIf_confinedToCores args.resumeTarget _ dest c
      (suspendIf_objects_invExt args.suspendSource st src c hInv))
  have h3 : ∀ f, observableSlotsConfinedToCores st
      (writeContext (writeRunningBank
        (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c) c dest.val f)
        dest.val f) (copyRegistersWriteSet st dest src args c) := fun f => by
    unfold copyRegistersWriteSet
    simpa only [List.append_nil] using
      (h2.append (writeRunningBank_confinedToCores _ c dest.val f)).append
        (writeContext_confinedToCores _ dest.val f)
  split
  · simpa only [List.append_nil] using (h3 _).append (markReschedulePendingOnCore_confinedToCores _ c)
  · exact h3 _

end SeLe4n.Kernel
