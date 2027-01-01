-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.NotificationBinding
import SeLe4n.Kernel.InformationFlow.VisibleCaller.ObjectReads

/-!
# The register calls, for a caller the observer sees

`TCB_ReadRegisters`, `TCB_WriteRegisters` and `TCB_CopyRegisters`, with no
suspend and no resume asked: those are `suspendThreadOnCore`'s and
`restartThreadOnCore`'s, whose two-run theorems these do not state.

The threads a call names are threads the observer sees.  The flow gate proves
it of a thread whose contents the call reads; of a thread it only writes it is
the authority the capability carries, a premise here.

A write's words past the fourth come from the caller's IPC buffer as the entry
captured them.  They are the caller's own request, as its arguments are, so
two runs of the same request hold the same ones (`sameEntryWords`).  The view
shows neither them nor the physical-write ledger a reply's overflow words go
to; `contextOf_pair` is what says the words delivered are the same.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.Lifecycle.TcbRegisters
open SeLe4n.Kernel.Lifecycle.Suspend
open SeLe4n.Kernel.Architecture.SyscallArgDecode

section RegisterAccess

variable {ctx : LabelingContext} {observer : IfObserver}

/-- A link word names a thread exactly when it decodes to it. -/
theorem threadLinkIs_eq_beq (n : UInt32) (t : SeLe4n.ThreadId) :
    SeLe4n.ThreadId.linkIs n t = (SeLe4n.ThreadId.ofLinkCode n == some t) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, SeLe4n.ThreadId.ofLinkCode_eq_some_iff]

/-- Whether a core's bank holds a thread the observer sees. -/
theorem resident_eq_pair {s₁ s₂ : SystemState} (t : SeLe4n.ThreadId) (c : CoreId)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hT : objectObservable ctx observer t.toObjId = true) :
    (s₁.machine.residentOnCore c == some t) = (s₂.machine.residentOnCore c == some t) := by
  have e : projectResident ctx observer s₁ c = projectResident ctx observer s₂ c :=
    congrFun (congrArg ObservableState.resident (hL c)) c
  unfold projectResident at e
  have k : ∀ o : Option SeLe4n.ThreadId, (o == some t) =
      ((match o with
        | some u => if objectObservable ctx observer u.toObjId then some u else none
        | none => none) == some t) := fun o => by
    cases o with
    | none => rfl
    | some u =>
      by_cases hu : u = t
      · subst hu; simp [hT]
      · dsimp only; split <;> simp [hu]
  exact (k _).trans ((congrArg (· == some t) e).trans (k _).symm)

/-- **Whether another core holds a visible thread's registers.** -/
theorem heldElsewhere_pair {s₁ s₂ : SystemState} (c : CoreId) (t : SeLe4n.ThreadId)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hT : threadObservable ctx observer t = true)
    (hO : objectObservable ctx observer t.toObjId = true) :
    heldElsewhere s₁ c t = heldElsewhere s₂ c t := by
  unfold heldElsewhere
  generalize Concurrency.allCores = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold heldElsewhereOver
    have a := current_eq_pair t d hL hT
    have b := resident_eq_pair t d hL hO
    unfold SchedulerState.currentOnCore at a
    unfold SeLe4n.MachineState.residentOnCore at b
    rw [ih, threadLinkIs_eq_beq, threadLinkIs_eq_beq, threadLinkIs_eq_beq, threadLinkIs_eq_beq, a, b]

/-- **A visible thread's saved registers** are the same in both runs. -/
theorem contextOf_pair {s₁ s₂ : SystemState} {t : SeLe4n.ThreadId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hO : objectObservable ctx observer t.toObjId = true) : contextOf s₁ t = contextOf s₂ t := by
  unfold contextOf
  rcases hL.tcbCases hO with ⟨h₁, h₂⟩ | ⟨a, b, h₁, h₂, hP⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    simp only [projectKernelObject, KernelObject.tcb.injEq] at hP
    exact (congrArg TCB.registerContext hP :)

/-- **The entry captured the same words**: two runs of one request. -/
def sameEntryWords (s₁ s₂ : SystemState) : Prop :=
  s₁.machine.entryWordBytes = s₂.machine.entryWordBytes ∧
    s₁.machine.entryWordCount = s₂.machine.entryWordCount

/-- **The observer sees the frame a thread's IPC buffer lies in**, where its
buffer slot names one. -/
def bufferFrameShown (ctx : LabelingContext) (observer : IfObserver) (st : SystemState)
    (t : SeLe4n.ThreadId) : Prop :=
  ∀ tcb cap id, st.getTcb? t = some tcb → tcb.ipcBufferCap = some cap → cap.target = .object id →
    objectObservable ctx observer id = true

/-- The buffer capability is read off the space words alone. -/
theorem ipcBufferCap_of_spaceCaps {a b : TCB} (h : a.spaceCaps = b.spaceCaps) :
    a.ipcBufferCap = b.ipcBufferCap := by
  rw [TCB.ipcBufferCap_eq_w]; unfold TCB.ipcBufferCapW; rw [h]

/-- **Where a visible thread's IPC buffer is** is the same in both runs. -/
theorem bufferFrameBase_pair {s₁ s₂ : SystemState} {t : SeLe4n.ThreadId} {a b : TCB} (w : Bool)
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (h₁ : s₁.getTcb? t = some a)
    (hP : projectKernelObject ctx observer (.tcb a) = projectKernelObject ctx observer (.tcb b))
    (hF : bufferFrameShown ctx observer s₁ t) :
    Architecture.IpcBufferRead.lookupIPCBuffer w s₁ a =
      Architecture.IpcBufferRead.lookupIPCBuffer w s₂ b := by
  simp only [projectKernelObject, KernelObject.tcb.injEq] at hP
  have eC : a.spaceCaps = b.spaceCaps := (congrArg TCB.spaceCaps hP :)
  have eB : a.ipcBuffer = b.ipcBuffer := (congrArg TCB.ipcBuffer hP :)
  have eS : a.ipcBufferCap = b.ipcBufferCap := ipcBufferCap_of_spaceCaps eC
  have hF' := hF a
  unfold Architecture.IpcBufferRead.lookupIPCBuffer Architecture.IpcBufferRead.bufferFrameBase?
  rw [eS] at hF' ⊢
  rw [eB]
  cases hC : b.ipcBufferCap with
  | none => rfl
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | object id => dsimp only; rw [hL.getFrame? (hF' cap id h₁ hC hT)]
    | _ => rfl

/-- **The words of a visible caller's message** are the same in both runs of
one request. -/
theorem messageWordOf_pair {s₁ s₂ : SystemState} {t : SeLe4n.ThreadId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hO : objectObservable ctx observer t.toObjId = true)
    (hF : bufferFrameShown ctx observer s₁ t) (hW : sameEntryWords s₁ s₂) (k : Nat) :
    messageWordOf s₁ t k = messageWordOf s₂ t k := by
  unfold messageWordOf
  rcases hL.tcbCases hO with ⟨h₁, h₂⟩ | ⟨a, b, h₁, h₂, hP⟩
  · rw [overflowWordAt_eq, overflowWordAt_eq]
    unfold Architecture.IpcBufferRead.ipcBufferReadMr
    rw [h₁, h₂]
  · have eR : a.registerContext = b.registerContext := by
      have e := hP
      simp only [projectKernelObject, KernelObject.tcb.injEq] at e
      exact (congrArg TCB.registerContext e :)
    have eU : ∀ pa, Architecture.IpcBufferRead.userWordAt s₁.machine pa =
        Architecture.IpcBufferRead.userWordAt s₂.machine pa := fun pa => by
      unfold Architecture.IpcBufferRead.userWordAt; rw [hW.1, hW.2]
    rw [overflowWordAt_eq, overflowWordAt_eq]
    unfold Architecture.IpcBufferRead.ipcBufferReadMr
    rw [h₁, h₂]
    dsimp only
    rw [eR, bufferFrameBase_pair false hL h₁ hP hF]
    simp only [eU]

/-- **A physical write recorded** is outside the view. -/
theorem recordPhysicalWrite_lowEquivalent (st : SystemState) (w : Architecture.PhysicalWrite) :
    lowEquivalent_smp ctx observer (st.recordPhysicalWrite w) st :=
  lowEquivalent_smp_pair_of_storeAndQueueWrite (fun _ => rfl)
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl)

/-- The reply's overflow stores are outside the view. -/
theorem readOverflowStore_lowEquivalent (r : SeLe4n.ThreadId) (src : SeLe4n.RegisterFile) :
    ∀ (n i : Nat) (S : SystemState),
      lowEquivalent_smp ctx observer (readOverflowStore S r src i n) S
  | 0, _, _ => fun _ => rfl
  | n + 1, i, S => by
    unfold readOverflowStore
    split
    · exact lowEquivalent_smp_trans (readOverflowStore_lowEquivalent r src n (i + 1) _)
        (recordPhysicalWrite_lowEquivalent S _)
    · exact fun _ => rfl

/-- **The reply of `ReadRegisters`** to a caller the observer sees: the same
registers, delivered alike. -/
theorem readRegistersReply_lowEquivalent_pair {s₁ s₂ : SystemState} {t : SeLe4n.ThreadId}
    (src : SeLe4n.RegisterFile) (n : Nat)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hO : objectObservable ctx observer t.toObjId = true)
    (hF : bufferFrameShown ctx observer s₁ t) :
    lowEquivalent_smp ctx observer (readRegistersReply s₁ t src n)
      (readRegistersReply s₂ t src n) := by
  unfold readRegistersReply
  rcases hL.tcbCases hO with ⟨h₁, h₂⟩ | ⟨a, b, h₁, h₂, hP⟩
  · rw [h₁, h₂]; exact hL
  · have eT : a.trappedCall = b.trappedCall := by
      have e := hP
      simp only [projectKernelObject, KernelObject.tcb.injEq] at e
      have eR : a.registerContext = b.registerContext := (congrArg TCB.registerContext e :)
      unfold TCB.trappedCall; rw [eR]
    rw [h₁, h₂]
    dsimp only
    rw [eT, bufferFrameBase_pair true hL h₁ hP hF]
    split
    · exact hL
    · exact registersWrite_lowEquivalent_pair t (readRegistersReplyFile · n _ src)
        (by rw [readOverflowStore_objects]; exact hI₁)
        (by rw [readOverflowStore_objects]; exact hI₂)
        (lowEquivalent_smp_trans (readOverflowStore_lowEquivalent t src _ _ _)
          (lowEquivalent_smp_trans hL
            (lowEquivalent_smp_symm (readOverflowStore_lowEquivalent t src _ _ _))))

/-- **`TCB_ReadRegisters` tells a visible caller nothing outside the view**,
where it asks for no suspend. -/
theorem readRegistersOnCore_answersAlike {v : SeLe4n.ValidThreadId} {args : ReadRegistersArgs}
    {c : CoreId} {caller : SeLe4n.ThreadId} {s₁ s₂ : SystemState}
    (hS : args.suspendSource = false)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hCallerO : objectObservable ctx observer caller.toObjId = true)
    (hV : threadObservable ctx observer v.val = true)
    (hVO : objectObservable ctx observer v.val.toObjId = true)
    (hF : bufferFrameShown ctx observer s₁ caller) :
    answersAlike ctx observer (readRegistersOnCore v args c s₁)
      (readRegistersOnCore v args c s₂) := by
  unfold readRegistersOnCore suspendIf
  rw [hCur, hL.visibleCaller hCaller hCur, hS, heldElsewhere_pair c v.val hL hV hVO]
  simp only [Bool.false_eq_true, ite_false, contextOf_pair hL hVO]
  rcases hL.tcbCases hVO with ⟨h₁, h₂⟩ | ⟨a, b, h₁, h₂, -⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    dsimp only
    split
    · exact rfl
    · split
      · exact rfl
      · exact readRegistersReply_lowEquivalent_pair _ _ hI₁ hI₂ hL hCallerO hF

/-- **`TCB_WriteRegisters` tells a visible caller nothing outside the view**,
where it asks for no resume. -/
theorem writeRegistersOnCore_answersAlike {v : SeLe4n.ValidThreadId} {args : WriteRegistersArgs}
    {c : CoreId} {caller : SeLe4n.ThreadId} {s₁ s₂ : SystemState}
    (hS : args.resumeTarget = false)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hCallerO : objectObservable ctx observer caller.toObjId = true)
    (hV : threadObservable ctx observer v.val = true)
    (hVO : objectObservable ctx observer v.val.toObjId = true)
    (hF : bufferFrameShown ctx observer s₁ caller) (hW : sameEntryWords s₁ s₂) :
    answersAlike ctx observer (writeRegistersOnCore v args c s₁)
      (writeRegistersOnCore v args c s₂) := by
  unfold writeRegistersOnCore restartIf
  rw [hCur, hL.visibleCaller hCaller hCur, hS, heldElsewhere_pair c v.val hL hV hVO]
  simp only [Bool.false_eq_true, ite_false, messageWordOf_pair hL hCallerO hF hW]
  rcases hL.tcbCases hVO with ⟨h₁, h₂⟩ | ⟨a, b, h₁, h₂, -⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    dsimp only
    split
    · exact rfl
    · split
      · exact rfl
      · exact registersWrite_lowEquivalent_pair v.val
          (fun rf => Architecture.UserContext.writeUserRegisters rf args.count.toNat
            fun i => messageWordOf s₂ caller (i + 2)) hI₁ hI₂ hL

/-- A bank rewritten where a visible thread runs, in both runs or in neither. -/
theorem writeRunningBank_lowEquivalent_pair {s₁ s₂ : SystemState} (c : CoreId)
    (t : SeLe4n.ThreadId) (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (hL : lowEquivalent_smp ctx observer s₁ s₂) (hT : threadObservable ctx observer t = true) :
    lowEquivalent_smp ctx observer (writeRunningBank s₁ c t f) (writeRunningBank s₂ c t f) := by
  have e := current_eq_pair t c hL hT
  have e' : (s₁.scheduler.currentOnCore c = some t) = (s₂.scheduler.currentOnCore c = some t) := by
    exact propext ⟨fun h => beq_iff_eq.mp (e.symm.trans (beq_iff_eq.mpr h)),
      fun h => beq_iff_eq.mp (e.trans (beq_iff_eq.mpr h))⟩
  unfold writeRunningBank
  simp only [e']
  split
  · exact lowEquivalent_smp_modifyRegs_pair c f hL
  · exact hL

/-- A bank write keeps the store. -/
theorem writeRunningBank_objects (st : SystemState) (c : CoreId) (t : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    (writeRunningBank st c t f).objects = st.objects := by
  unfold writeRunningBank; split <;> rfl

/-- **`TCB_CopyRegisters` tells a visible caller nothing outside the view**,
where it asks for no suspend and no resume. -/
theorem copyRegistersOnCore_answersAlike {dest src : SeLe4n.ValidThreadId}
    {args : CopyRegistersArgs} {c : CoreId} {caller : SeLe4n.ThreadId} {s₁ s₂ : SystemState}
    (hS : args.suspendSource = false) (hR : args.resumeTarget = false)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hCur : s₁.scheduler.currentOnCore c = some caller)
    (hCaller : threadObservable ctx observer caller = true)
    (hSrc : threadObservable ctx observer src.val = true)
    (hSrcO : objectObservable ctx observer src.val.toObjId = true)
    (hDst : threadObservable ctx observer dest.val = true)
    (hDstO : objectObservable ctx observer dest.val.toObjId = true) :
    answersAlike ctx observer (copyRegistersOnCore dest src args c s₁)
      (copyRegistersOnCore dest src args c s₂) := by
  unfold copyRegistersOnCore suspendIf restartIf
  rw [hCur, hL.visibleCaller hCaller hCur, hS, hR, heldElsewhere_pair c src.val hL hSrc hSrcO,
    heldElsewhere_pair c dest.val hL hDst hDstO]
  simp only [Bool.false_eq_true, ite_false, contextOf_pair hL hSrcO]
  rcases hL.tcbCases hDstO with ⟨h₁, h₂⟩ | ⟨a, b, h₁, h₂, -⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    rcases hL.tcbCases hSrcO with ⟨g₁, g₂⟩ | ⟨x, y, g₁, g₂, -⟩
    · rw [g₁, g₂]; exact rfl
    · rw [g₁, g₂]
      dsimp only
      split
      · exact rfl
      · have hW := registersWrite_lowEquivalent_pair dest.val
          (fun rf => Architecture.UserContext.copyUserRegisters (contextOf s₂ src.val) rf
            args.transferFrame args.transferInteger)
          (by rw [writeRunningBank_objects]; exact hI₁)
          (by rw [writeRunningBank_objects]; exact hI₂)
          (writeRunningBank_lowEquivalent_pair c dest.val
            (fun rf => Architecture.UserContext.copyUserRegisters (contextOf s₂ src.val) rf
              args.transferFrame args.transferInteger) hL hDst)
        split
        · exact markReschedulePendingOnCore_lowEquivalent_pair c hW
        · exact hW

end RegisterAccess

end SeLe4n.Kernel
