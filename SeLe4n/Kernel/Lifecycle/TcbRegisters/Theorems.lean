-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.TcbRegisters.Spec
import SeLe4n.Kernel.Lifecycle.Invariant.SuspendPreservation
import SeLe4n.Kernel.Lifecycle.ResumeOnCore
import SeLe4n.Kernel.SchedContext.YieldLinkInvariant
import SeLe4n.Kernel.Architecture.TrapFrameSaveInvariant

/-!
# Reading and writing another thread's registers: what each step is (WS-SX SX74.1)

Each register operation that commits is a short chain of steps every proof
family already knows: the suspend (`suspendThreadOnCore`), the restart
(`restartThreadOnCore`), a write of one thread's saved context
(`writeContext`), the read's reply to the caller (`readRegistersReply`: the
overflow words recorded, then the caller's saved context), and the reschedule
flag.  The `_ok` theorems name the chain; the step lemmas below carry the
object store's well-formedness, the IPC bundle and a thread's IPC quiescence
across each step, which the dispatch families compose.
-/

namespace SeLe4n.Kernel.Lifecycle.TcbRegisters

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture.SyscallArgDecode
open SeLe4n.Kernel.Architecture.UserContext (userRegister)
open SeLe4n.Kernel.Concurrency (CoreId)

/-! ## The optional suspend and restart -/

/-- The optional suspend is the state, or a suspend that committed. -/
theorem suspendIf_cases (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId) (c : CoreId) :
    suspendIf b st vtid c = st ∨
      ∃ sgi, Lifecycle.Suspend.suspendThreadOnCore st vtid c = .ok (suspendIf b st vtid c, sgi) := by
  unfold suspendIf
  cases b with
  | false => exact Or.inl rfl
  | true =>
    simp only [ite_true]
    cases h : Lifecycle.Suspend.suspendThreadOnCore st vtid c with
    | error _ => exact Or.inl rfl
    | ok p => exact Or.inr ⟨p.2, by rfl⟩

/-- The optional restart is the state, or a restart that committed. -/
theorem restartIf_cases (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId) (c : CoreId) :
    restartIf b st vtid c = st ∨
      ∃ sgi, Lifecycle.Suspend.restartThreadOnCore st vtid c = .ok (restartIf b st vtid c, sgi) := by
  unfold restartIf
  cases b with
  | false => exact Or.inl rfl
  | true =>
    simp only [ite_true]
    cases h : Lifecycle.Suspend.restartThreadOnCore st vtid c with
    | error _ => exact Or.inl rfl
    | ok p => exact Or.inr ⟨p.2, by rfl⟩

/-- **A property every committed suspend keeps holds across the optional one.** -/
theorem suspendIf_induct (P : SystemState → Prop) {b : Bool} {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {c : CoreId} (hP : P st)
    (h : ∀ st' sgi, Lifecycle.Suspend.suspendThreadOnCore st vtid c = .ok (st', sgi) → P st') :
    P (suspendIf b st vtid c) := by
  rcases suspendIf_cases b st vtid c with e | ⟨sgi, e⟩
  · rw [e]; exact hP
  · exact h _ _ e

/-- **A property every committed restart keeps holds across the optional one.** -/
theorem restartIf_induct (P : SystemState → Prop) {b : Bool} {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {c : CoreId} (hP : P st)
    (h : ∀ st' sgi, Lifecycle.Suspend.restartThreadOnCore st vtid c = .ok (st', sgi) → P st') :
    P (restartIf b st vtid c) := by
  rcases restartIf_cases b st vtid c with e | ⟨sgi, e⟩
  · rw [e]; exact hP
  · exact h _ _ e

/-! ## The chains -/

/-- **A `ReadRegisters` that commits**: the caller is current, the target is
another thread no other core holds, and the reply is written on the state the
optional suspend left, from the target's saved context there. -/
theorem readRegistersOnCore_ok {vtid : SeLe4n.ValidThreadId} {args : ReadRegistersArgs}
    {c : CoreId} {st st' : SystemState} (h : readRegistersOnCore vtid args c st = .ok st') :
    ∃ caller, st.scheduler.currentOnCore c = some caller ∧ vtid.val ≠ caller ∧
      (st.getTcb? vtid.val).isSome ∧ heldElsewhere st c vtid.val = false ∧
      st' = readRegistersReply (suspendIf args.suspendSource st vtid c) caller
        (contextOf (suspendIf args.suspendSource st vtid c) vtid.val) args.count.toNat := by
  unfold readRegistersOnCore at h
  dsimp only at h
  split at h
  · cases h
  rename_i caller hC
  split at h
  · cases h
  rename_i t hT
  split at h
  · cases h
  rename_i hNe
  split at h
  · cases h
  rename_i hH
  cases h
  exact ⟨caller, hC, hNe, by rw [hT]; rfl, by simpa using hH, rfl⟩

/-- **A `WriteRegisters` that commits**: the target's saved context written,
then the optional restart. -/
theorem writeRegistersOnCore_ok {vtid : SeLe4n.ValidThreadId} {args : WriteRegistersArgs}
    {c : CoreId} {st st' : SystemState} (h : writeRegistersOnCore vtid args c st = .ok st') :
    ∃ caller, st.scheduler.currentOnCore c = some caller ∧ vtid.val ≠ caller ∧
      (st.getTcb? vtid.val).isSome ∧ heldElsewhere st c vtid.val = false ∧
      st' = restartIf args.resumeTarget
        (writeContext st vtid.val fun rf =>
          Architecture.UserContext.writeUserRegisters rf
            args.count.toNat
            fun i => messageWordOf st caller (i + 2)) vtid c := by
  unfold writeRegistersOnCore at h
  dsimp only at h
  split at h
  · cases h
  rename_i caller hC
  split at h
  · cases h
  rename_i t hT
  split at h
  · cases h
  rename_i hNe
  split at h
  · cases h
  rename_i hH
  cases h
  exact ⟨caller, hC, hNe, by rw [hT]; rfl, by simpa using hH, rfl⟩

/-- **A `CopyRegisters` that commits**: the optional suspend of the source,
the optional restart of the target, the target's saved context written from
the source's, and the caller's core flagged when the target is the caller. -/
theorem copyRegistersOnCore_ok {dest src : SeLe4n.ValidThreadId} {args : CopyRegistersArgs}
    {c : CoreId} {st st' : SystemState} (h : copyRegistersOnCore dest src args c st = .ok st') :
    ∃ caller, st.scheduler.currentOnCore c = some caller ∧
      (st.getTcb? dest.val).isSome ∧ (st.getTcb? src.val).isSome ∧
      heldElsewhere st c src.val = false ∧ heldElsewhere st c dest.val = false ∧
      st' = (if dest.val = caller then
        (writeContext (writeRunningBank
            (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c) c dest.val
            (fun rf => Architecture.UserContext.copyUserRegisters
              (contextOf (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c)
                src.val) rf args.transferFrame args.transferInteger))
          dest.val (fun rf => Architecture.UserContext.copyUserRegisters
            (contextOf (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c)
              src.val) rf args.transferFrame args.transferInteger)).markReschedulePendingOnCore c
        else writeContext (writeRunningBank
            (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c) c dest.val
            (fun rf => Architecture.UserContext.copyUserRegisters
              (contextOf (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c)
                src.val) rf args.transferFrame args.transferInteger))
          dest.val (fun rf => Architecture.UserContext.copyUserRegisters
            (contextOf (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c)
              src.val) rf args.transferFrame args.transferInteger)) := by
  unfold copyRegistersOnCore at h
  dsimp only at h
  split at h
  · cases h
  rename_i caller hC
  split at h
  · cases h
  · cases h
  rename_i td ts hD hS
  split at h
  · cases h
  rename_i hH
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hH
  exact ⟨caller, hC, by rw [hD]; rfl, by rw [hS]; rfl, hH.1, hH.2, rfl⟩

/-! ## The running target's bank -/

/-- The bank write is the state, or a write of the bank alone while the
thread runs on the core. -/
theorem writeRunningBank_cases (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    writeRunningBank st c tid f = st ∨
      (st.scheduler.currentOnCore c = some tid ∧
        writeRunningBank st c tid f = { st with machine := st.machine.modifyRegsOnCore c f }) := by
  unfold writeRunningBank
  split
  · exact .inr ⟨by assumption, rfl⟩
  · exact .inl rfl

@[simp] theorem writeRunningBank_objects (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    (writeRunningBank st c tid f).objects = st.objects := by
  unfold writeRunningBank; split <;> rfl

@[simp] theorem writeRunningBank_scheduler (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    (writeRunningBank st c tid f).scheduler = st.scheduler := by
  unfold writeRunningBank; split <;> rfl

@[simp] theorem writeRunningBank_getTcb? (st : SystemState) (c : CoreId) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) (t : SeLe4n.ThreadId) :
    (writeRunningBank st c tid f).getTcb? t = st.getTcb? t := by
  unfold writeRunningBank; split <;> rfl

/-- A property of everything but the machine holds across the bank write. -/
theorem writeRunningBank_induct (P : SystemState → Prop) {st : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} {f : SeLe4n.RegisterFile → SeLe4n.RegisterFile} (hP : P st)
    (h : P { st with machine := st.machine.modifyRegsOnCore c f }) :
    P (writeRunningBank st c tid f) := by
  rcases writeRunningBank_cases st c tid f with e | ⟨-, e⟩ <;> rw [e] <;> assumption

/-! ## The object store's well-formedness -/

theorem writeContext_objects_invExt (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) (hInv : st.objects.invExt) :
    (writeContext st tid f).objects.invExt :=
  SystemState.updateTcb_preserves_objects_invExt st tid _ hInv

/-- The reply's overflow words change no object. -/
theorem readOverflowStore_objects (r : SeLe4n.ThreadId) (src : SeLe4n.RegisterFile) :
    ∀ (n i : Nat) (S : SystemState), (readOverflowStore S r src i n).objects = S.objects
  | 0, _, _ => rfl
  | n + 1, i, S => by
    simp only [readOverflowStore]
    split
    · exact (readOverflowStore_objects r src n (i + 1) _).trans rfl
    · rfl

/-- **The reply's overflow values**: user register `i + 4` of `src` for each of
`n` slots from `i`, the words `readOverflowStore` stores, as the list a
delivery writes (`Architecture.overflowDeliveryWrites`). -/
noncomputable def readOverflowValues (src : SeLe4n.RegisterFile) : Nat → Nat → List SeLe4n.RegValue
  | _, 0 => []
  | i, n + 1 => ⟨userRegister src (i + 4)⟩ :: readOverflowValues src (i + 1) n

/-- Recording a write reads the same overflow slots: the slot lookup reads the
thread and its buffer, which the ledger is apart from. -/
theorem overflowSlotOf_recordPhysicalWrite (S : SystemState) (w : Architecture.PhysicalWrite)
    (r : SeLe4n.ThreadId) (i : Nat) :
    overflowSlotOf (S.recordPhysicalWrite w) r i = overflowSlotOf S r i := rfl

/-- **The reply's overflow stores are a delivery's writes**: recorded one by
one against the state as it changes, they are the writes a delivery of the
overflow values to `t` records at once, resolved against any state `S0` whose
slots agree. -/
theorem readOverflowStore_eq_writes (r : SeLe4n.ThreadId) (src : SeLe4n.RegisterFile)
    (S0 : SystemState) (t : TCB) :
    ∀ (n i : Nat) (S : SystemState),
      (∀ j, overflowSlotOf S r j = Architecture.IpcBufferRead.ipcBufferSlotPAddr? S0 t j true) →
      readOverflowStore S r src i n =
        Architecture.recordPhysicalWrites S
          (Architecture.overflowDeliveryWrites S0 t (readOverflowValues src i n) i)
  | 0, _, S, _ => by
    simp only [readOverflowStore, readOverflowValues, Architecture.overflowDeliveryWrites,
      Architecture.recordPhysicalWrites_nil]
  | n + 1, i, S, hS => by
    simp only [readOverflowStore, readOverflowValues, Architecture.overflowDeliveryWrites]
    rw [hS i]
    cases hP : Architecture.IpcBufferRead.ipcBufferSlotPAddr? S0 t i true with
    | some pa =>
      simp only [recordPhysicalWrites_cons]
      exact readOverflowStore_eq_writes r src S0 t n (i + 1) _
        fun j => (overflowSlotOf_recordPhysicalWrite S _ r j).trans (hS j)
    | none => simp only [Architecture.recordPhysicalWrites_nil]

/-- **The read's reply as a delivery**: the state, or the overflow values
recorded as a delivery to the caller writes them and the caller's saved
context rewritten. -/
theorem readRegistersReply_cases_writes (st : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) :
    readRegistersReply st caller src n = st ∨
      ∃ (t : TCB) (g : SeLe4n.RegisterFile → SeLe4n.RegisterFile),
        st.getTcb? caller = some t ∧
        readRegistersReply st caller src n =
          (Architecture.recordPhysicalWrites st
            (Architecture.overflowDeliveryWrites st t (readOverflowValues src 0 (n - 4)) 0)).updateTcb
            caller (fun t => { t with registerContext := g t.registerContext }) := by
  unfold readRegistersReply
  split
  · exact Or.inl rfl
  rename_i t hT
  split
  · exact Or.inl rfl
  refine Or.inr ⟨t, fun rf => readRegistersReplyFile rf n
      (if (Architecture.IpcBufferRead.lookupIPCBuffer true st t).isSome then n else min n 4) src,
    hT, ?_⟩
  rw [readOverflowStore_eq_writes caller src st t _ 0 st fun j => by
    simp only [overflowSlotOf, hT]]

/-- Rewriting a saved context keeps the machine. -/
theorem writeContext_machine (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : SeLe4n.RegisterFile → SeLe4n.RegisterFile) :
    (writeContext st tid f).machine = st.machine :=
  SystemState.updateTcb_machine _ _ _

/-- The reply keeps the machine: it records writes and rewrites a saved
context. -/
theorem readRegistersReply_machine (st : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) :
    (readRegistersReply st caller src n).machine = st.machine := by
  rcases readRegistersReply_cases_writes st caller src n with h | ⟨t, g, -, h⟩
  · rw [h]
  · rw [h, SystemState.updateTcb_machine, Architecture.recordPhysicalWrites_machine]

/-- The read's reply is the state, or the overflow words recorded and the
caller's saved context rewritten. -/
theorem readRegistersReply_cases (st : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) :
    readRegistersReply st caller src n = st ∨
      ∃ (st1 : SystemState) (g : SeLe4n.RegisterFile → SeLe4n.RegisterFile),
        st1.objects = st.objects ∧
        readRegistersReply st caller src n =
          st1.updateTcb caller (fun t => { t with registerContext := g t.registerContext }) := by
  unfold readRegistersReply
  split
  · exact Or.inl rfl
  rename_i t _
  split
  · exact Or.inl rfl
  exact Or.inr ⟨readOverflowStore st caller src 0 (n - 4),
    fun rf => readRegistersReplyFile rf n
      (if (Architecture.IpcBufferRead.lookupIPCBuffer true st t).isSome then n else min n 4) src,
    readOverflowStore_objects caller src _ _ st, rfl⟩

theorem readRegistersReply_objects_invExt (st : SystemState) (caller : SeLe4n.ThreadId)
    (src : SeLe4n.RegisterFile) (n : Nat) (hInv : st.objects.invExt) :
    (readRegistersReply st caller src n).objects.invExt := by
  unfold readRegistersReply
  split
  · exact hInv
  split
  · exact hInv
  exact SystemState.updateTcb_preserves_objects_invExt _ caller _
    (by rw [readOverflowStore_objects]; exact hInv)

/-- A suspend that commits keeps the store well-formed, step by step. -/
theorem suspendThreadOnCore_objects_invExt {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {c : CoreId} {sgi : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : Lifecycle.Suspend.suspendThreadOnCore st vtid c = .ok (st', sgi)) :
    st'.objects.invExt := by
  unfold Lifecycle.Suspend.suspendThreadOnCore at h
  dsimp only at h
  split at h
  case h_2 => cases h
  case h_1 tcb _ =>
    split at h
    case isTrue => cases h; exact hInv
    case isFalse =>
      revert h; generalize SeLe4n.Kernel.Lifecycle.TcbRegisters.suspendKeepsRestartPc _ _ _ _ = keep; intro h
      have h1 := Lifecycle.Suspend.cancelIpcKeepingContexts_preserves_objects_invExt st vtid.val tcb hInv
      have h2 : (descheduleAt (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb) vtid.val
          (placedCoreOf? st vtid.val)).objects.invExt := by
        unfold descheduleAt; split
        · exact removeRunnableOnCore_objects_invExt _ _ _ h1
        · exact h1
      have h3 := Lifecycle.Suspend.clearPendingState_preserves_objects_invExt _ vtid.val h2
      have h4 := SystemState.updateTcb_preserves_objects_invExt _ vtid.val
        (TCB.suspended keep) h3
      have h5 := Lifecycle.Suspend.releaseRemoveThread_objects_invExt _ vtid.val h4
      have h6 := SystemState.cancelYieldTo_preserves_objects_invExt _ vtid.val h5
      exact Lifecycle.Suspend.suspendRescheduleOnCore_preserves_objects_invExt _ _ _ _ _ _ h6 h

theorem suspendIf_objects_invExt (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : CoreId) (hInv : st.objects.invExt) : (suspendIf b st vtid c).objects.invExt :=
  suspendIf_induct (fun s => s.objects.invExt) hInv
    fun _ _ h => suspendThreadOnCore_objects_invExt hInv h

/-- A resume that commits found its target `.Inactive`. -/
theorem resumeThreadOnCore_target_inactive {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {c : CoreId} {sgi : Option (CoreId × Concurrency.SgiKind)}
    (h : Lifecycle.Suspend.resumeThreadOnCore st vtid c = .ok (st', sgi)) :
    ∃ tcb, st.getTcb? vtid.val = some tcb ∧ tcb.threadState = .Inactive := by
  unfold Lifecycle.Suspend.resumeThreadOnCore at h
  dsimp only at h
  split at h
  · rename_i y hy
    split at h
    · cases h
    · rename_i hIn
      exact ⟨y, hy, by simpa using hIn⟩
  · cases h

/-- A restart that commits keeps the store well-formed: the cancel, the retire
and the resume each do. -/
theorem restartThreadOnCore_objects_invExt {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {c : CoreId} {sgi : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : Lifecycle.Suspend.restartThreadOnCore st vtid c = .ok (st', sgi)) :
    st'.objects.invExt :=
  Lifecycle.Suspend.restartThreadOnCore_preserves (P := fun s => s.objects.invExt)
    (fun s tcb hs _ => Lifecycle.Suspend.restartCancel_preserves_objects_invExt s vtid tcb hs)
    (fun s hs => retirePendingFaultForResume_preserves_objects_invExt s _ hs)
    (fun s s' g hs h' => by
      obtain ⟨tcb, hT, hI⟩ := resumeThreadOnCore_target_inactive h'
      exact CoreDispatch.resumeThreadOnCore_preserves_objects_invExt _ vtid c tcb s' g hT hI
        (retirePendingFaultForResume_preserves_objects_invExt s _ hs) h') hInv h

theorem restartIf_objects_invExt (b : Bool) (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (c : CoreId) (hInv : st.objects.invExt) : (restartIf b st vtid c).objects.invExt :=
  restartIf_induct (fun s => s.objects.invExt) hInv
    fun _ _ h => restartThreadOnCore_objects_invExt hInv h

/-! ## A thread's IPC quiescence -/

/-- A write of one thread's saved context keeps every thread's IPC fields. -/
theorem writeContext_threadIpcFieldsQuiescent {st : SystemState} {tid t : SeLe4n.ThreadId}
    {f : SeLe4n.RegisterFile → SeLe4n.RegisterFile} (hInv : st.objects.invExt)
    (hQ : threadIpcFieldsQuiescent st t) : threadIpcFieldsQuiescent (writeContext st tid f) t := by
  unfold writeContext
  by_cases hK : tid.toObjId = t.toObjId
  · have he := SeLe4n.ThreadId.toObjId_injective _ _ hK
    subst he
    have hG := SystemState.updateTcb_getTcb?_self st tid
      (fun x => { x with registerContext := f x.registerContext }) hInv
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
    · rw [hG] at hy
      cases hT : st.getTcb? tid with
      | none => rw [hT] at hy; cases hy
      | some x =>
        rw [hT] at hy; cases hy
        first | exact hQ.ready x hT | exact hQ.noStash x hT | exact hQ.noPendingMsg x hT
  · have hG := SystemState.updateTcb_getTcb?_ne st tid
      (fun x => { x with registerContext := f x.registerContext }) hInv t hK
    exact ⟨fun y hy => hQ.ready y (hG ▸ hy), fun y hy => hQ.noStash y (hG ▸ hy),
      fun y hy => hQ.noPendingMsg y (hG ▸ hy)⟩

/-! ## The IPC bundle -/

theorem writeContext_ipcInvariantFull {st : SystemState} {tid : SeLe4n.ThreadId}
    {f : SeLe4n.RegisterFile → SeLe4n.RegisterFile} (hInv : st.objects.invExt)
    (h : ipcInvariantFull st) : ipcInvariantFull (writeContext st tid f) :=
  Architecture.updateTcbContext_preserves_ipcInvariantFull st tid f hInv h

theorem readRegistersReply_ipcInvariantFull {st : SystemState} {caller : SeLe4n.ThreadId}
    {src : SeLe4n.RegisterFile} {n : Nat} (hInv : st.objects.invExt)
    (h : ipcInvariantFull st) : ipcInvariantFull (readRegistersReply st caller src n) := by
  rcases readRegistersReply_cases st caller src n with e | ⟨st1, g, hO, e⟩ <;> rw [e]
  · exact h
  · exact Architecture.updateTcbContext_preserves_ipcInvariantFull _ caller g
      (by rw [hO]; exact hInv) (ipcInvariantFull_of_objects_eq hO h)

theorem suspendIf_ipcInvariantFull {b : Bool} {st : SystemState} {vtid : SeLe4n.ValidThreadId}
    {c : CoreId} (hInv : st.objects.invExt) (hQ : threadIpcFieldsQuiescent st vtid.val)
    (h : ipcInvariantFull st) : ipcInvariantFull (suspendIf b st vtid c) :=
  suspendIf_induct ipcInvariantFull h fun _ sgi hS =>
    suspendThreadOnCore_preserves_ipcInvariantFull st _ vtid c sgi hInv hQ h hS

theorem restartIf_ipcInvariantFull {b : Bool} {st : SystemState} {vtid : SeLe4n.ValidThreadId}
    {c : CoreId} (hInv : st.objects.invExt) (hQ : threadIpcFieldsQuiescent st vtid.val)
    (h : ipcInvariantFull st) : ipcInvariantFull (restartIf b st vtid c) :=
  restartIf_induct ipcInvariantFull h fun st' sgi hRes => by
    rcases Lifecycle.Suspend.restartThreadOnCore_cases_of_ready hQ.ready hRes with hRes | ⟨rfl, _⟩
    · exact resumeThreadOnCore_preserves_ipcInvariantFull
        (retirePendingFaultForResume st vtid.val) st' vtid _ sgi
        (retirePendingFaultForResume_preserves_objects_invExt st _ hInv)
        (threadIpcFieldsQuiescent_retirePendingFaultForResume st _ hInv hQ)
        (retirePendingFaultForResume_noFault st _ hInv)
        (retirePendingFaultForResume_preserves_ipcInvariantFull st _ hInv h) hRes
    · exact h

/-- **`ReadRegisters` keeps the IPC bundle**, its target quiescent in IPC. -/
theorem readRegistersOnCore_preserves_ipcInvariantFull {vtid : SeLe4n.ValidThreadId}
    {args : ReadRegistersArgs} {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hQ : threadIpcFieldsQuiescent st vtid.val) (h : ipcInvariantFull st)
    (hStep : readRegistersOnCore vtid args c st = .ok st') : ipcInvariantFull st' := by
  obtain ⟨caller, -, -, -, -, rfl⟩ := readRegistersOnCore_ok hStep
  exact readRegistersReply_ipcInvariantFull (suspendIf_objects_invExt _ _ _ _ hInv)
    (suspendIf_ipcInvariantFull hInv hQ h)

/-- **`WriteRegisters` keeps the IPC bundle**, its target quiescent in IPC. -/
theorem writeRegistersOnCore_preserves_ipcInvariantFull {vtid : SeLe4n.ValidThreadId}
    {args : WriteRegistersArgs} {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hQ : threadIpcFieldsQuiescent st vtid.val) (h : ipcInvariantFull st)
    (hStep : writeRegistersOnCore vtid args c st = .ok st') : ipcInvariantFull st' := by
  obtain ⟨caller, -, -, -, -, rfl⟩ := writeRegistersOnCore_ok hStep
  exact restartIf_ipcInvariantFull (writeContext_objects_invExt _ _ _ hInv)
    (writeContext_threadIpcFieldsQuiescent hInv hQ) (writeContext_ipcInvariantFull hInv h)

/-- **`CopyRegisters` keeps the IPC bundle**: its source quiescent in IPC, and
its target in the state the optional suspend leaves. -/
theorem copyRegistersOnCore_preserves_ipcInvariantFull {dest src : SeLe4n.ValidThreadId}
    {args : CopyRegistersArgs} {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hQs : threadIpcFieldsQuiescent st src.val)
    (hQd : threadIpcFieldsQuiescent (suspendIf args.suspendSource st src c) dest.val)
    (h : ipcInvariantFull st)
    (hStep : copyRegistersOnCore dest src args c st = .ok st') : ipcInvariantFull st' := by
  obtain ⟨caller, -, -, -, -, -, rfl⟩ := copyRegistersOnCore_ok hStep
  have hI1 := suspendIf_objects_invExt args.suspendSource st src c hInv
  have h2 := restartIf_ipcInvariantFull (b := args.resumeTarget) (c := c) hI1 hQd
    (suspendIf_ipcInvariantFull hInv hQs h)
  have h3 := writeContext_ipcInvariantFull (tid := dest.val)
    (f := fun rf => Architecture.UserContext.copyUserRegisters
      (contextOf (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c)
        src.val) rf args.transferFrame args.transferInteger)
    (by rw [writeRunningBank_objects]; exact restartIf_objects_invExt _ _ _ _ hI1)
    (writeRunningBank_induct ipcInvariantFull (c := c) (tid := dest.val)
      (f := fun rf => Architecture.UserContext.copyUserRegisters
        (contextOf (restartIf args.resumeTarget (suspendIf args.suspendSource st src c) dest c)
          src.val) rf args.transferFrame args.transferInteger) h2 h2)
  split
  · exact markReschedulePendingOnCore_preserves_ipcInvariantFull _ c h3
  · exact h3

end SeLe4n.Kernel.Lifecycle.TcbRegisters
