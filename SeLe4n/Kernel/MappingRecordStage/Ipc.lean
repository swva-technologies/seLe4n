-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.PageSteps
import SeLe4n.Kernel.Capability.Invariant.Preservation.Bookkeeping
import SeLe4n.Kernel.WritesStage.IpcKept

/-! # The IPC arms keep the mappings recorded

Every IPC step but the capability transfer is a kind-preserving write: the
queue links, IPC states, staged messages, reply links and donation words live in
endpoints, notifications, replies, scheduling contexts and TCBs, none of which
holds a mapping fact or a slot the IPC writes.  Each per-core leg agrees off the
run-queue links with its single-core leg (`OffSchedulerAgrees`), which is a
kind-preserving write, so the leg's stage is read off the two.

The capability transfer inserts each transferred capability into an empty slot
of the receiver's CNode, with a derivation edge and the source's untyped set
full; each of the three keeps the mappings recorded
(`cspaceInsertSlot_preserves_liveMappingsRecorded`,
`cdtAddChild_preserves_liveMappingsRecorded`,
`untypedSourceSetFull_preserves_liveMappingsRecorded`).
-/

namespace SeLe4n.Kernel

variable {H : Prop}

open SeLe4n.Model
open SeLe4n.Model.SystemState (MappingStage)
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)

open SeLe4n.Kernel.LedgerKept in
/-- Closes one ledger-field goal of a step that writes no physical memory. -/
macro "ledger_field" : tactic => `(tactic| first
  | (simp; done) | (ledger_close; done)
  | (rfl))

macro_rules | `(tactic| pending_kept) => `(tactic|
  exact LedgerKept.pending_of_fields (by ledger_field) (by ledger_field))

/-- A per-core leg that agrees off the scheduler links with a kind-preserving
single-core leg, and shrinks no object table, keeps the mappings recorded. -/
theorem MappingStage.of_postAgrees {st r1 st' : SystemState}
    (hI : st.objects.invExt → st'.objects.invExt)
    (hC : st.objects.invExt → st.objects.capacity ≤ st'.objects.capacity)
    (hK : st.objects.invExt → kindPreservingWrite st r1) (hA : OffSchedulerAgrees r1 st')
    (hW : st'.pendingPhysicalWrites = st.pendingPhysicalWrites := by pending_kept) :
    MappingStage H st st' :=
  MappingStage.of_kindPreservingWrite (hW := hW) hI (fun h =>
    ⟨fun oid => ((hK h) oid).trans (hA.objects.kindPreservingAt oid),
      ⟨hA.objectIndex.trans (hK h).ghosts.index, hA.objectIndexSet.trans (hK h).ghosts.indexSet,
        by rw [hA.lifecycle]; exact (hK h).ghosts.types, hC h,
        ⟨hA.idPools.trans (hK h).ghosts.pools.1, by rw [hA.cdt]; exact (hK h).ghosts.pools.2⟩,
        hA.asidPools.trans (hK h).ghosts.asidPools,
        fun h1 => ⟨hI h1, fun oid => (hA.asidPoolAt? oid).trans
          (((hK h).ghosts.asidPoolObjects h1).2 oid)⟩⟩⟩)

/-! ### The per-core legs shrink no object table

A per-core leg agrees with its single-core twin off the scheduler links, which
says nothing of the table's capacity; each leg's writes are inserts and in-place
rewrites, so it keeps a boot-sized store boot-sized on its own. -/

/-- WS-UC UC3: the cross-core signal shrinks no object table. -/
theorem notificationSignalOnCore_objects_capacity_le
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (hObjInv : st.objects.invExt) :
    st.objects.capacity ≤
      (notificationSignalOnCore notificationId badge executingCore st).1.objects.capacity := by
  unfold notificationSignalOnCore
  cases hObjN : st.getNotification? notificationId with
  | none => simp only; split <;> exact Nat.le_refl _
  | some ntfn =>
    simp only
    cases hWaiters : ntfn.waitHead with
    | none =>
      simp only
      cases hStore : storeObject notificationId _ st with
      | error e => simp only; exact Nat.le_refl _
      | ok pair => simp only; exact (storeObject_capacity_le hStore)
    | some waiter =>
      simp only
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hCD : st.objects.capacity ≤ (detachNtfnHead st waiter).objects.capacity :=
        le_detachNtfnHead_objects_capacity st waiter (Nat.le_refl _)
      cases hStore : storeObject notificationId _ (detachNtfnHead st waiter) with
      | error e => simp only; exact Nat.le_refl _
      | ok pair =>
        simp only
        have hC1 := Nat.le_trans hCD (storeObject_capacity_le hStore)
        have hObj1 := storeObject_preserves_objects_invExt' _ notificationId _ pair hD.2.1 hStore
        cases hTcb : storeTcbSignalWoken pair.2 waiter badge with
        | error e => simp only; exact Nat.le_refl _
        | ok st'' =>
          simp only
          have hC2 := (storeTcbSignalWoken_kindPreservingWrite hObj1 hTcb).ghosts.objectsCapacity
          have hObj2 := storeTcbSignalWoken_preserves_objects_invExt pair.2 st'' waiter _ hObj1 hTcb
          show _ ≤ (wakeThread _ waiter executingCore).1.objects.capacity
          exact Nat.le_trans (Nat.le_trans hC1 hC2)
            (wakeThread_kindPreservingWrite _ waiter executingCore hObj2).ghosts.objectsCapacity

/-- WS-UC UC3: the cross-core reply shrinks no object table. -/
theorem endpointReplyOnCore_objects_capacity_le
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage) (executingCore : CoreId)
    (st : SystemState) (hObjInv : st.objects.invExt) :
    st.objects.capacity ≤
      (endpointReplyOnCore replier target msg executingCore st).1.objects.capacity := by
  rcases endpointReplyOnCore_state_eq replier target msg executingCore st with
    hEq | ⟨tcb, st', pre, hLk, hStore, hPost, hTail⟩
  · rw [hEq]; exact Nat.le_refl _
  · rw [hPost]
    have hStore' : storeTcbIpcStateAndMessage st target .ready (some msg) = .ok st' := by
      rw [← storeTcbIpcStateAndMessage_fromTcb_eq hLk]; exact hStore
    have hObj1 := storeTcbIpcStateAndMessage_preserves_objects_invExt st st' target .ready
      (some msg) hObjInv hStore'
    have hC := Nat.le_trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInv
      hStore').ghosts.objectsCapacity
      (wakeThread_kindPreservingWrite st' target executingCore hObj1).ghosts.objectsCapacity
    rcases hTail with ⟨_, hEq⟩ | ⟨rid, _, hCons⟩
    · rw [hEq]; exact hC
    · exact Nat.le_trans hC (removeCallerReplyFrame_kindPreservingWrite _ _ target rid
        (wakeThread_preserves_objects_invExt st' target executingCore hObj1) hCons).ghosts.objectsCapacity


/-! ### The capability transfer -/

theorem ipcTransferSingleCap_mappingStage {cap : Capability} {srcNode : SlotRef}
    {dst : CSpaceAddr} {st st' : SystemState}
    (hSrc : SystemState.lookupSlotCap st srcNode = some cap)
    (h : ipcTransferSingleCap cap srcNode dst st = .ok ((), st')) :
    MappingStage H st st' := fun hInv => by
  have hI' := ipcTransferSingleCap_preserves_objects_invExt _ _ _ _ _ hInv h
  obtain ⟨_, st2, -, -, -, hIns, rfl⟩ := ipcTransferSingleCap_ok_cases h
  have hI2 := cspaceInsertSlot_objects_invExt hInv hIns
  exact ⟨hI', fun hL => untypedSourceSetFull_preserves_liveMappingsRecorded
    ((SystemState.cdtAddChild_reach st2 _ _ _).invExt hI2)
    (cdtAddChild_preserves_liveMappingsRecorded hI2
      (cspaceInsertSlot_preserves_liveMappingsRecorded hInv hIns hL)),
    fun hB => untypedSourceSetFull_preserves_bookkeepingAgrees
    ((SystemState.cdtAddChild_reach st2 _ _ _).invExt hI2)
    (cdtAddChild_preserves_bookkeepingAgrees hI2
      (cspaceInsertSlot_preserves_bookkeepingAgrees hInv hB hIns)),
    SystemState.PageStep.derive hInv hSrc hIns (by simp) (Nat.le_of_eq rfl)⟩

/-- **A word stored at an IPC buffer word the lookup answered lands in a page
the state owns**: the buffer's frame's (`bufferFrameBase_wordWithinFrame`). -/
theorem objectPage_of_bufferWordStore {s : SystemState} {isReceiver : Bool}
    {cell : Option Capability} {buf : SeLe4n.VAddr} {idx : Nat} {pa a : SeLe4n.PAddr} {w : UInt64}
    (h : Architecture.IpcBufferRead.ipcBufferWordPAddrIn? (Architecture.IpcBufferRead.bufferFrameBase? s isReceiver cell buf) idx =
      some pa)
    (hs : (Architecture.PhysicalWrite.storeUserWord pa w).stores a) : s.objectPage a := by
  obtain ⟨-, id, f, -, -, hF, -, hoff⟩ := Architecture.IpcBufferRead.bufferFrameBase_wordWithinFrame h
  obtain ⟨q, v, hq, h1, h2⟩ := hs
  simp only [Architecture.PhysicalWrite.storedWord?, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, -⟩ := hq
  have hp : ownedPage s f.base :=
    ⟨id, .frame f, (SystemState.getFrame?_eq_some_iff s id f).mp hF, rfl⟩
  have e : SeLe4n.PAddr.ofWord (f.base.word + (pa.word - f.base.word)) = pa := by
    rw [UInt64.add_comm, UInt64.sub_add_cancel]; rfl
  exact objectPage_of_store hp hoff (by rw [e]; exact h1) (by rw [e]; exact h2)

/-- A badge's record: its page step: it stores into the receiver's IPC buffer
frame. -/
theorem recordUnwrappedBadge_pageStep (s : SystemState) (rtcb : TCB) (i : Nat)
    (b : SeLe4n.Badge) : SystemState.PageStep H s (recordUnwrappedBadge s rtcb i b) := by
  unfold recordUnwrappedBadge
  split
  · next pa hpa =>
    exact SystemState.PageStep.recordPhysicalWrites fun w hw a hs => by
      simp only [List.mem_singleton] at hw; subst hw
      exact objectPage_of_bufferWordStore hpa hs
  · exact SystemState.PageStep.refl _

/-- A badge's record: a mapping stage. -/
theorem recordUnwrappedBadge_mappingStage (s : SystemState) (rtcb : TCB) (i : Nat)
    (b : SeLe4n.Badge) : MappingStage H s (recordUnwrappedBadge s rtcb i b) :=
  MappingStage.of_objects_eq_page (recordUnwrappedBadge_objects _ _ _ _)
    (recordUnwrappedBadge_ghostsKept _ _ _ _) (recordUnwrappedBadge_pageStep s rtcb i b)

/-- **The unwrap loop is a mapping stage when every capability it may install
is its source slot's content at the loop's start**: it records badges, which
change no object, until it installs one capability, after which it installs no
other. -/
private theorem ipcUnwrapCapsLoop_mappingStage (caps : Array TransferCap)
    (endpointId : Option SeLe4n.ObjId) (rtcb : TCB) :
    ∀ (fuel idx : Nat) (slot? : Option CSpaceAddr) (acc : Array CapTransferResult)
      (st0 st st' : SystemState) (summary : CapTransferSummary),
      st.objects = st0.objects →
      (slot? ≠ none → ∀ tc ∈ caps, SystemState.lookupSlotCap st0 tc.srcSlot = some tc.cap) →
      ipcUnwrapCapsLoop caps endpointId rtcb idx slot? acc fuel st = .ok (summary, st') →
      MappingStage H st st'
  | 0, _, _, _, _, st, st', _, _, _, h => by
    simp only [ipcUnwrapCapsLoop_zero, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact MappingStage.refl _
  | fuel + 1, idx, slot?, acc, st0, st, st', summary, hO, hCaps, h => by
    rw [ipcUnwrapCapsLoop_succ] at h
    cases hC : caps[idx]? with
    | none =>
      simp only [hC, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact MappingStage.refl _
    | some tc =>
      simp only [hC] at h
      split at h
      · exact (recordUnwrappedBadge_mappingStage _ _ _ _).trans
          (ipcUnwrapCapsLoop_mappingStage caps endpointId rtcb fuel _ _ _ st0 _ _ _
            (by rw [recordUnwrappedBadge_objects]; exact hO) hCaps h)
      · cases hS : slot? with
        | none =>
          simp only [hS, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact MappingStage.refl _
        | some dst =>
          simp only [hS] at h
          cases hT : ipcTransferSingleCap tc.cap tc.srcSlot dst st with
          | error e =>
            simp only [hT, Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]; exact MappingStage.refl _
          | ok pair =>
            obtain ⟨⟨⟩, sI⟩ := pair
            simp only [hT] at h
            have hSrc : SystemState.lookupSlotCap st tc.srcSlot = some tc.cap := by
              unfold SystemState.lookupSlotCap SystemState.lookupCNode at *
              rw [hO]
              exact hCaps (by rw [hS]; exact Option.some_ne_none _) tc
                (Array.mem_of_getElem? hC)
            exact (ipcTransferSingleCap_mappingStage hSrc hT).trans
              (ipcUnwrapCapsLoop_mappingStage caps endpointId rtcb fuel _ none _ sI _ _ _ rfl
                (fun hN => absurd rfl hN) h)

theorem ipcUnwrapCaps_mappingStage {caps : Array TransferCap} {endpointId : Option SeLe4n.ObjId}
    {rtcb : TCB} {slot? : Option CSpaceAddr} {st st' : SystemState}
    {summary : CapTransferSummary}
    (hCaps : ∀ tc ∈ caps, SystemState.lookupSlotCap st tc.srcSlot = some tc.cap)
    (h : ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    MappingStage H st st' :=
  ipcUnwrapCapsLoop_mappingStage caps endpointId rtcb _ _ _ _ st _ _ _ rfl (fun _ => hCaps) h

/-- The rendezvous capability transfer is the identity or one unwrap from the
state it starts from. -/
theorem receiveTransferCaps_cases
    {req : Option (Capability × Array SeLe4n.CPtr)} {endpointId : Option SeLe4n.ObjId}
    {target? : Option (TCB × Option CSpaceAddr)} {st st'' : SystemState}
    {summary : CapTransferSummary}
    (h : receiveTransferCaps req endpointId target? st = .ok (summary, st'')) :
    st'' = st ∨ ∃ (caps : Array TransferCap) (rtcb : TCB) (slot? : Option CSpaceAddr),
      (∀ tc ∈ caps, SystemState.lookupSlotCap st tc.srcSlot = some tc.cap) ∧
      ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st'') := by
  unfold receiveTransferCaps at h
  cases req with
  | none => simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact .inl h.2.symm
  | some r =>
      obtain ⟨cr, addrs⟩ := r
      simp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact .inl h.2.symm
      · cases target? with
        | none => simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact .inl h.2.symm
        | some t =>
          obtain ⟨rtcb, slot?⟩ := t
          exact .inr ⟨_, rtcb, slot?, fun tc hc => resolveExtraCaps_slot _ _ _ _ tc hc, h⟩

theorem receiveTransferCaps_mappingStage
    {req : Option (Capability × Array SeLe4n.CPtr)} {endpointId : Option SeLe4n.ObjId}
    {target? : Option (TCB × Option CSpaceAddr)} {st st' : SystemState}
    {summary : CapTransferSummary}
    (h : receiveTransferCaps req endpointId target? st = .ok (summary, st')) :
    MappingStage H st st' := by
  rcases receiveTransferCaps_cases h with rfl | ⟨_, rtcb, slot?, hCaps, hU⟩
  · exact MappingStage.refl _
  · exact ipcUnwrapCaps_mappingStage hCaps hU

/-! ### Send -/

theorem endpointSendOnCore_mappingStage {endpointId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload} {executingCore : CoreId}
    {st : SystemState} :
    MappingStage H st (endpointSendOnCore endpointId sender payload executingCore st).1 :=
  fun hInv => by
    rcases endpointSendOnCore_post_agrees endpointId sender payload executingCore st hInv
      with h | ⟨r1, hS, hA⟩
    · rw [h]; exact ⟨hInv, id, id, .refl _⟩
    · exact MappingStage.of_postAgrees
        (fun h => endpointSendOnCore_preserves_objects_invExt _ _ _ _ _ h)
        (endpointSendOnCore_objects_capacity_le _ _ _ _ _)
        (fun h => endpointSend_kindPreservingWrite _ _ _ _ _ h hS) hA (by pending_kept) hInv

/-- The send with capability transfer keeps the mappings recorded. -/
theorem endpointSendWithCapsOnCore_mappingStage {endpointId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload}
    {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (endpointSendWithCapsOnCore endpointId sender payload
      executingCore st).1 := by
  unfold endpointSendWithCapsOnCore
  have hSend : MappingStage H _ _ := endpointSendOnCore_mappingStage (H := H) (endpointId := endpointId) (sender := sender)
    (payload := payload) (executingCore := executingCore) (st := st)
  generalize endpointSendOnCore endpointId sender payload executingCore st = r at hSend
  obtain ⟨st1, res⟩ := r
  dsimp only at hSend ⊢
  cases res with
  | error _ => exact hSend
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact hSend
      | (rename_i hU; exact hSend.trans (receiveTransferCaps_mappingStage hU))

theorem endpointSendCrossCoreDispatchChecked_mappingStage {ctx : LabelingContext}
    {endpointId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId} {payload : SendPayload}
    {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (endpointSendCrossCoreDispatchChecked ctx endpointId sender payload
      executingCore st).1 := by
  unfold endpointSendCrossCoreDispatchChecked
  split
  · exact endpointSendWithCapsOnCore_mappingStage
  · exact MappingStage.refl _

/-! ### Receive -/

theorem endpointReceiveOnCore_mappingStage {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {replyId : Option SeLe4n.ReplyId} {executingCore : CoreId}
    {st : SystemState} :
    MappingStage H st (endpointReceiveOnCore endpointId receiver replyId executingCore st).1 :=
  fun hInv => by
    rcases endpointReceiveOnCore_post_agrees endpointId receiver replyId executingCore st hInv
      with h | ⟨sender, r1, hS, hA⟩
    · rw [h]; exact ⟨hInv, id, id, .refl _⟩
    · exact MappingStage.of_postAgrees
        (fun h => endpointReceiveOnCore_preserves_objects_invExt _ _ _ _ _ h)
        (endpointReceiveOnCore_objects_capacity_le _ _ _ _ _)
        (fun h => endpointReceive_kindPreservingWrite _ _ _ _ _ _ h hS) hA (by pending_kept) hInv

theorem endpointReceiveWithCapsOnCore_mappingStage {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {replyId : Option SeLe4n.ReplyId}

    {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (endpointReceiveWithCapsOnCore endpointId receiver replyId executingCore st).1 := by
  unfold endpointReceiveWithCapsOnCore
  have hRcv : MappingStage H _ _ := endpointReceiveOnCore_mappingStage (H := H) (endpointId := endpointId)
    (receiver := receiver) (replyId := replyId) (executingCore := executingCore) (st := st)
  generalize endpointReceiveOnCore endpointId receiver replyId executingCore st = r at hRcv
  obtain ⟨st1, res⟩ := r
  dsimp only at hRcv ⊢
  cases res with
  | error _ => exact hRcv
  | ok p =>
    obtain ⟨senderId, sgi⟩ := p
    dsimp only
    repeat' split
    all_goals first
      | exact hRcv
      | (rename_i hU; exact hRcv.trans (receiveTransferCaps_mappingStage hU))

/-! ### The donation lend -/

theorem applyCallDonationOnCore_mappingStage {st st' : SystemState}
    {callerVtid receiverVtid : SeLe4n.ValidThreadId} {donorHome doneeHome : CoreId}
    (h : applyCallDonationOnCore st callerVtid receiverVtid donorHome doneeHome = .ok st') :
    MappingStage H st st' :=
  MappingStage.of_kindPreservingWrite
    (fun hI => applyCallDonationOnCore_preserves_objects_invExt _ _ _ _ _ _ hI h)
    (fun hI => applyCallDonationOnCore_kindPreservingWrite _ _ _ _ _ _ hI h)

theorem applyReceiveRendezvousDonation_mappingStage {st st' : SystemState}
    {receiver dequeued : SeLe4n.ThreadId}
    (h : applyReceiveRendezvousDonation st receiver dequeued = .ok st') :
    MappingStage H st st' := by
  unfold applyReceiveRendezvousDonation at h
  split at h
  · unfold applyRendezvousCallDonation at h
    split at h
    · exact applyCallDonationOnCore_mappingStage h
    · cases h
  · cases h; exact MappingStage.refl _

/-! ### Call -/

theorem endpointCallOnCore_mappingStage {endpointId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {executingCore : CoreId}
    {st : SystemState} :
    MappingStage H st (endpointCallOnCore endpointId caller payload executingCore st).1 :=
  MappingStage.of_kindPreservingWrite
    (endpointCallOnCore_preserves_objects_invExt _ _ _ _ _)
    (endpointCallOnCore_kindPreservingWrite _ _ _ _ _)

theorem endpointCallWithCapsOnCore_mappingStage {endpointId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload}
    {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (endpointCallWithCapsOnCore endpointId caller payload
      executingCore st).1 := by
  unfold endpointCallWithCapsOnCore
  have hC : MappingStage H _ _ := endpointCallOnCore_mappingStage (H := H) (endpointId := endpointId) (caller := caller)
    (payload := payload) (executingCore := executingCore) (st := st)
  generalize endpointCallOnCore endpointId caller payload executingCore st = r at hC
  obtain ⟨st1, res⟩ := r
  dsimp only at hC ⊢
  cases res with
  | error _ => exact hC
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact hC
      | (rename_i hU; exact hC.trans (receiveTransferCaps_mappingStage hU))

theorem endpointCallCrossCoreDispatch_mappingStage {endpointId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload}
    {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (endpointCallCrossCoreDispatch endpointId caller payload
      executingCore st).1 := by
  unfold endpointCallCrossCoreDispatch
  have hC : MappingStage H _ _ := endpointCallWithCapsOnCore_mappingStage (H := H) (endpointId := endpointId)
    (caller := caller) (payload := payload)
    (executingCore := executingCore) (st := st)
  generalize endpointCallWithCapsOnCore endpointId caller payload
    executingCore st = r at hC
  obtain ⟨st1, res⟩ := r
  dsimp only at hC ⊢
  cases res with
  | error _ => exact hC
  | ok p =>
    obtain ⟨summary, sgi⟩ := p
    dsimp only
    repeat' split
    all_goals first
      | exact hC
      | (rename_i hD
         exact (hC.trans ((applyCallDonationOnCore_mappingStage hD))))

theorem endpointCallCrossCoreDispatchChecked_mappingStage {ctx : LabelingContext}
    {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId} {payload : SendPayload}
    {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (endpointCallCrossCoreDispatchChecked ctx endpointId caller payload
      executingCore st).1 := by
  unfold endpointCallCrossCoreDispatchChecked
  split
  · exact endpointCallCrossCoreDispatch_mappingStage
  · exact MappingStage.refl _

/-! ### Return-frame staging and TCB writes -/

/-- A TCB rewrite that keeps the thread's slots and binding code. -/
theorem updateTcb_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ t, (f t).spaceCells = t.spaceCells ∧ (f t).spaceLinks = t.spaceLinks ∧
      (f t).boundNotificationCode = t.boundNotificationCode := by
      intro _; exact ⟨rfl, rfl, rfl⟩)
    (hW : ∀ t, (f t).taintWords = t.taintWords := by taint_words_kept) :
    MappingStage H st (st.updateTcb tid f) :=
  MappingStage.of_kindPreservingWrite (SystemState.updateTcb_preserves_objects_invExt _ _ _)
    (fun h => SystemState.updateTcb_kindPreservingWrite st tid f h hf hW)

theorem writeReturnFrameToTcb_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (frame : Architecture.SyscallReturnFrame) :
    MappingStage H st (Architecture.writeReturnFrameToTcb st tid frame) :=
  updateTcb_mappingStage st tid _

/-- **A delivery's overflow words land in a page the state owns**: each is a
store at a word of the receiver's IPC buffer, inside its frame. -/
theorem objectPage_of_overflowDeliveryWrites (s : SystemState) (tcb : TCB) :
    ∀ (ws : List SeLe4n.RegValue) (idx : Nat) (w : Architecture.PhysicalWrite),
      w ∈ Architecture.overflowDeliveryWrites s tcb ws idx → ∀ a, w.stores a → s.objectPage a
  | [], _, _, h => by simp [Architecture.overflowDeliveryWrites] at h
  | x :: rest, idx, w, h => by
    unfold Architecture.overflowDeliveryWrites at h
    split at h
    · next pa hpa =>
      rcases List.mem_cons.mp h with rfl | h
      · intro a hs
        unfold Architecture.IpcBufferRead.ipcBufferSlotPAddr? at hpa
        split at hpa
        · exact objectPage_of_bufferWordStore hpa hs
        · cases hpa
      · exact objectPage_of_overflowDeliveryWrites s tcb rest (idx + 1) w h
    · cases h

/-- A step keeping every object's mapping facts keeps every page owned. -/
theorem objectPage_of_mappingFactsKept_fwd {s s' : SystemState} (hK : s.mappingFactsKept s')
    {a : SeLe4n.PAddr} (h : s.objectPage a) : s'.objectPage a := by
  obtain ⟨oid, o, p, ho, hp, hw⟩ := h
  rcases hK oid with e | ⟨pre, post, hpre, hq, hT, -, -, hm⟩
  · exact ⟨oid, o, p, e ▸ ho, hp, hw⟩
  · rw [ho] at hpre; cases hpre
    exact ⟨oid, post, p, hq, (KernelObject.ownsPage_of_mappingView_eq hm hT p).mpr hp, hw⟩

/-- **Staging a delivered message: its page step**: the thread's frame written,
then the overflow words stored into its IPC buffer's frame. -/
theorem stageDeliveredMessage_pageStep (st : SystemState) (tid : SeLe4n.ThreadId) (n : Nat)
    (hInv : st.objects.invExt) :
    SystemState.PageStep H st (Architecture.stageDeliveredMessage st tid n) := by
  unfold Architecture.stageDeliveredMessage
  split
  · next tcb hT =>
    split
    · split
      · next msg _ =>
        have hK := Architecture.writeDeliveredFrameToTcb_kindPreservingWrite st tid
          (Architecture.returnFrameOfMessage msg n (Architecture.messageOverflowWrites st tcb msg).length)
          hInv
        refine (SystemState.PageStep.of_mappingFactsKept hK.mappingFactsKept ?_).trans
          (SystemState.PageStep.recordPhysicalWrites fun w hw a hs => ?_)
        · rw [Architecture.writeDeliveredFrameToTcb, SystemState.updateTcb_eq_objects_update]; rfl
        · exact objectPage_of_mappingFactsKept_fwd hK.mappingFactsKept
            (objectPage_of_overflowDeliveryWrites st tcb _ 0 w hw a hs)
      · exact SystemState.PageStep.refl _
    · exact SystemState.PageStep.refl _
  · exact SystemState.PageStep.refl _

theorem stageDeliveredMessage_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId) (n : Nat) :
    MappingStage H st (Architecture.stageDeliveredMessage st tid n) :=
  MappingStage.of_kindPreservingWrite_page (stageDeliveredMessage_objects_invExt st tid n)
    (Architecture.stageDeliveredMessage_kindPreservingWrite st tid n)
    (stageDeliveredMessage_pageStep st tid n)

theorem stageWokenDelivery_mappingStage (st : SystemState) (woken? : Option SeLe4n.ThreadId)
    (n : Nat) : MappingStage H st (Architecture.stageWokenDelivery st woken? n) := by
  cases woken? with
  | none => exact MappingStage.refl _
  | some tid => exact stageDeliveredMessage_mappingStage st tid n

theorem descheduleAtPlacement_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId) :
    MappingStage H st (descheduleAtPlacement st tid) :=
  MappingStage.of_objectsAgreeOffRunLinks (descheduleAtPlacement_preserves_objects_invExt st tid)
    (descheduleAtPlacement_objectsAgreeOffRunLinks st tid)
    ((descheduleAtPlacement_onlyObjectsSchedulerDiffer st tid).ghostsKept
      (by rw [descheduleAtPlacement_objects_capacity]; exact Nat.le_refl _))

theorem migrateSchedContextReplenishment_mappingStage (st : SystemState)
    (scId : SeLe4n.SchedContextId) (fromCore toCore : CoreId) :
    MappingStage H st (migrateSchedContextReplenishment st scId fromCore toCore) :=
  MappingStage.of_kindPreservingWrite
    (migrateSchedContextReplenishment_preserves_objects_invExt st scId fromCore toCore)
    fun _ => (SystemState.objectsAgreeOffSchedulerLinks.of_releaseLinks
      (migrateSchedContextReplenishment_agree st scId fromCore toCore)).kindPreserving
      (migrateSchedContextReplenishment_releaseOnlyWrite st scId fromCore toCore).ghostsKept

theorem returnDonatedSchedContext_mappingStage {st st' : SystemState} {serverTid : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {originalOwner : SeLe4n.ThreadId}
    {newOwner? : Option SeLe4n.ThreadId}
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    MappingStage H st st' :=
  MappingStage.of_kindPreservingWrite
    (fun hI => returnDonatedSchedContext_preserves_objects_invExt _ _ _ _ _ hI _ h)
    (fun hI => returnDonatedSchedContext_kindPreservingWrite hI h)

theorem returnDonatedSchedContextResolved_mappingStage {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {originalOwner : SeLe4n.ThreadId}
    (h : returnDonatedSchedContextResolved st serverTid scId originalOwner = .ok st') :
    MappingStage H st st' := by
  obtain ⟨_, -, hR⟩ := returnDonatedSchedContextResolved_ok_decompose h
  exact returnDonatedSchedContext_mappingStage hR

/-! ### Reply -/

theorem endpointReplyOnCore_mappingStage {replier target : SeLe4n.ThreadId} {msg : IpcMessage}
    {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (endpointReplyOnCore replier target msg executingCore st).1 :=
  fun hInv => by
    rcases endpointReplyOnCore_post_agrees replier target msg executingCore st hInv
      with h | ⟨r1, hS, hA⟩
    · rw [h]; exact ⟨hInv, id, id, .refl _⟩
    · exact MappingStage.of_postAgrees
        (fun h => endpointReplyOnCore_preserves_objects_invExt _ _ _ _ _ h)
        (endpointReplyOnCore_objects_capacity_le _ _ _ _ _)
        (fun h => endpointReply_kindPreservingWrite _ _ _ _ _ h hS) hA (by pending_kept) hInv

/-- **The pop at an unheld head is a mapping stage**: the unheld pop's three
stores keep every object's kind, and the settle writes scheduler links alone;
the sever's two stores keep every kind as well. -/
theorem popUnheldReplyHead_mappingStage {st st' : SystemState} {rid : SeLe4n.ReplyId}
    {target : SeLe4n.ThreadId} {home : CoreId}
    (h : popUnheldReplyHead st rid target home = .ok st') : MappingStage H st st' := by
  rcases popUnheldReplyHead_objects_frame h with ⟨-, rfl⟩ | ⟨_, _, st1, -, -, hP, rfl⟩ |
      ⟨_, _, -, -, hS⟩
  · exact MappingStage.refl _
  rotate_left
  · exact MappingStage.of_kindPreservingWrite
      (fun hI => severUnheldSchedContext_objects_invExt hI hS)
      (fun hI => severUnheldSchedContext_kindPreservingWrite hI hS)
  · exact (MappingStage.of_kindPreservingWrite
      (fun hI => returnUnheldSchedContext_objects_invExt hI hP)
      (fun hI => returnUnheldSchedContext_kindPreservingWrite hI hP)
      (LedgerKept.pending_of_fields (LedgerKept.returnUnheldSchedContext_physicalWrites hP)
        (LedgerKept.returnUnheldSchedContext_physicalWritesDrained hP))).trans
      (MappingStage.of_kindPreservingWrite
        (SchedContextOps.settleReturnedContext_objects_invExt _ _ _)
        fun _ => (SystemState.objectsAgreeOffSchedulerLinks.of_releaseLinks
          (SchedContextOps.settleReturnedContext_agree _ _ _)).kindPreserving
          (SchedContextOps.settleReturnedContext_releaseOnlyWrite _ _ _).ghostsKept)

theorem applyReplyDonationOnCore_mappingStage {st st' : SystemState} {rid : SeLe4n.ReplyId}
    {targetVtid : SeLe4n.ValidThreadId} {ownerHome : CoreId} {keep : Bool} {executingCore : CoreId}
    (h : applyReplyDonationOnCore st rid targetVtid ownerHome keep executingCore = .ok st') :
    MappingStage H st st' := by
  rcases applyReplyDonationOnCore_ok_decompose _ _ _ _ _ h with
    ⟨-, hP⟩ | ⟨_, holderVtid, _, _, -, -, hR, rfl⟩ | ⟨_, _, _, -, -, -, hK⟩
  · exact popUnheldReplyHead_mappingStage hP
  rotate_right
  · exact MappingStage.of_kindPreservingWrite
      (fun hI => keepDonatedSchedContext_objects_invExt hI hK)
      (fun hI => keepDonatedSchedContext_kindPreservingWrite hI hK)
  · exact ((returnDonatedSchedContext_mappingStage hR).trans
      (MappingStage.of_kindPreservingWrite
        (SchedContextOps.settleReturnedContext_objects_invExt _ _ _)
        fun _ => (SystemState.objectsAgreeOffSchedulerLinks.of_releaseLinks
          (SchedContextOps.settleReturnedContext_agree _ _ _)).kindPreserving
          (SchedContextOps.settleReturnedContext_releaseOnlyWrite _ _ _).ghostsKept)).trans
      (descheduleReturnedHolder_induct (fun a b => MappingStage H a b) keep executingCore _ _
        (MappingStage.refl _) (descheduleAtPlacement_mappingStage _ holderVtid.val))

theorem endpointReplyCrossCoreDispatch_mappingStage {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} {executingCore : CoreId} {st : SystemState} (keep : Bool := false) :
    MappingStage H st (endpointReplyCrossCoreDispatch replier target msg executingCore st keep).1 := by
  unfold endpointReplyCrossCoreDispatch
  have hR : MappingStage H _ _ := endpointReplyOnCore_mappingStage (H := H) (replier := replier) (target := target)
    (msg := msg) (executingCore := executingCore) (st := st)
  generalize endpointReplyOnCore replier target msg executingCore st = r at hR
  obtain ⟨st1, res⟩ := r
  dsimp only at hR ⊢
  cases res with
  | error _ => exact MappingStage.refl _
  | ok sgi =>
    dsimp only
    repeat' split
    all_goals first
      | exact MappingStage.refl _
      | exact hR
      | exact hR
      | (rename_i hD
         exact (hR.trans (applyReplyDonationOnCore_mappingStage hD)))
      | (rename_i hD
         exact hR.trans (applyReplyDonationOnCore_mappingStage hD))

theorem endpointReplyCrossCoreDispatchChecked_mappingStage {ctx : LabelingContext}
    {replier target : SeLe4n.ThreadId} {msg : IpcMessage} {executingCore : CoreId}
    {st : SystemState} (keep : Bool := false) :
    MappingStage H st (endpointReplyCrossCoreDispatchChecked ctx replier target msg
      executingCore st keep).1 := by
  unfold endpointReplyCrossCoreDispatchChecked
  split
  · exact endpointReplyCrossCoreDispatch_mappingStage keep
  · exact MappingStage.refl _

/-- The fault reply's decoded outcome is a kind-preserving TCB write: the
restart frame, or the abandon's deschedule and `.Inactive` mark. -/
theorem faultReplyApplyOnCore_mappingStage (st : SystemState) (faulted : SeLe4n.ThreadId)
    (outcome : Architecture.FaultReplyOutcome) :
    MappingStage H st (faultReplyApplyOnCore st faulted outcome) := by
  unfold faultReplyApplyOnCore
  split
  · exact MappingStage.of_kindPreservingWrite
      (fun h => by unfold applyFaultRestart; exact SystemState.updateTcb_preserves_objects_invExt _ _ _ h)
      (fun h => applyFaultRestart_kindPreservingWrite _ _ _ h)
  · exact MappingStage.of_kindPreservingWrite
      (fun h => faultAbandonOnCore_preserves_objects_invExt _ _ _ h)
      (fun h => faultAbandonOnCore_kindPreservingWrite _ _ _ h)

theorem faultReplyOnCore_mappingStage {replier faulted : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {executingCore : CoreId} {st : SystemState}
    (keep : Bool := false) :
    MappingStage H st (faultReplyOnCore replier faulted mi regs executingCore st keep).1 := by
  unfold faultReplyOnCore
  split
  · exact MappingStage.refl _
  split
  · exact MappingStage.refl _
  dsimp only
  have hR : MappingStage H _ _ := endpointReplyCrossCoreDispatch_mappingStage (H := H) (replier := replier) (target := faulted)
    (msg := IpcMessage.empty) (executingCore := executingCore) (st := st) keep
  generalize endpointReplyCrossCoreDispatch replier faulted IpcMessage.empty executingCore st
    keep = r at hR
  obtain ⟨st1, res⟩ := r
  dsimp only at hR ⊢
  cases res with
  | error _ => exact MappingStage.refl _
  | ok sgi =>
    dsimp only
    exact hR.trans (faultReplyApplyOnCore_mappingStage _ _ _)

theorem replyDeliverOnCoreChecked_mappingStage {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo} {regs : Array SeLe4n.RegValue}
    {msg : IpcMessage} {grant : Bool} {executingCore : CoreId} {st st' : SystemState}
    {keep : Bool}
    (h : replyDeliverOnCoreChecked ctx replier callerTid mi regs msg grant executingCore st keep
      = .ok ((), st')) :
    MappingStage H st st' := by
  unfold replyDeliverOnCoreChecked at h
  split at h
  · have hF : MappingStage H _ _ := faultReplyOnCore_mappingStage (H := H) (replier := replier) (faulted := callerTid)
      (mi := mi) (regs := regs) (executingCore := executingCore) (st := st) keep
    revert h hF
    generalize faultReplyOnCore replier callerTid mi regs executingCore st keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro h; cases h
    | ok _ => intro h hF; cases h; exact hF
  · have hR : MappingStage H _ _ := endpointReplyCrossCoreDispatchChecked_mappingStage (H := H) (ctx := ctx)
      (replier := replier) (target := callerTid) (msg := msg) (executingCore := executingCore)
      (st := st) keep
    revert h hR
    generalize endpointReplyCrossCoreDispatchChecked ctx replier callerTid msg executingCore st
      keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro h; cases h
    | ok _ =>
      intro h hR
      simp only [] at h
      cases hX : replyTransferCaps st replier callerTid grant s with
      | error _ => rw [hX] at h; cases h
      | ok p =>
        obtain ⟨summary, sX⟩ := p
        rw [hX] at h
        cases h
        exact (hR.trans (receiveTransferCaps_mappingStage hX)).trans
          (stageDeliveredMessage_mappingStage sX callerTid summary.capInfo)

/-- **The reply's timeout tail keeps the mappings recorded**: the consumed
count's restart in the context's slot, the removal, the timeout Call, the woken
handler's frame and the fault record. -/
theorem replyTimeoutTail_mappingStage (ctx : LabelingContext) (c : CoreId) (st : SystemState)
    (t : SeLe4n.ThreadId) (a : Bool) (hInv : st.objects.invExt) :
    MappingStage H st (replyTimeoutTail ctx c st t a) :=
  replyTimeoutTail_induction (R := MappingStage H) MappingStage.refl
    (fun h₁ h₂ => h₁.trans h₂)
    (fun s scId sc _ hS => by
      unfold SystemState.updateSchedContext
      split
      · rename_i sc' h'
        have hRaw := (SystemState.getSchedContext?_eq_some_iff s scId sc).mp hS
        exact MappingStage.rewriteObject _ _ _
          (fun old hOld => by rw [hRaw] at hOld; cases hOld; rfl)
          (fun old hOld => by rw [hRaw] at hOld; cases hOld; rfl)
      · exact MappingStage.refl _)
    (fun s t _ => descheduleAtPlacement_mappingStage s t)
    (fun s ep t payload c _ => endpointCallWithCapsOnCore_mappingStage (H := H)
      (endpointId := ep) (caller := t) (payload := payload) (executingCore := c) (st := s))
    (fun s w n _ => stageWokenDelivery_mappingStage s w n)
    (fun s t tf _ => updateTcb_mappingStage _ _ _)
    ctx c st t a hInv

theorem replyTransferOnCoreChecked_mappingStage {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo} {regs : Array SeLe4n.RegValue}
    {msg : IpcMessage} {grant : Bool} {executingCore : CoreId} {st st' : SystemState}
    {keep : Bool}
    (h : replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant executingCore st keep
      = .ok ((), st')) :
    MappingStage H st st' := fun hI => by
  obtain ⟨s1, h1, rfl⟩ := replyTransferOnCoreChecked_ok_iff.mp h
  have hS := replyDeliverOnCoreChecked_mappingStage (H := H) h1
  exact (hS.trans (replyTimeoutTail_mappingStage ctx executingCore s1 callerTid _
    (hS hI).1)) hI

/-! ### Notifications -/

theorem wakeThread_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    MappingStage H st (wakeThread st tid c).1 :=
  MappingStage.of_kindPreservingWrite (wakeThread_preserves_objects_invExt st tid c)
    (wakeThread_kindPreservingWrite st tid c)

theorem notificationSignalOnCore_mappingStage {notificationId : SeLe4n.ObjId}
    {badge : SeLe4n.Badge} {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (notificationSignalOnCore notificationId badge executingCore st).1 :=
  fun hInv => by
    rcases notificationSignalOnCore_post_agrees notificationId badge executingCore st hInv
      with h | ⟨r1, hS, hA⟩
    · rw [h]; exact ⟨hInv, id, id, .refl _⟩
    · exact MappingStage.of_postAgrees
        (fun h => notificationSignalOnCore_preserves_objects_invExt _ _ _ _ h)
        (notificationSignalOnCore_objects_capacity_le _ _ _ _)
        (fun h => notificationSignal_kindPreservingWrite _ _ _ _ h hS) hA (by pending_kept) hInv

theorem notificationSignalBoundOnCore_mappingStage {notificationId : SeLe4n.ObjId}
    {badge : SeLe4n.Badge} {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (notificationSignalBoundOnCore notificationId badge executingCore st).1 := by
  unfold notificationSignalBoundOnCore
  split
  · split
    · exact MappingStage.refl _
    · rename_i st1 hR
      have h1 : MappingStage H st st1 := MappingStage.of_kindPreservingWrite
        (fun h => endpointQueueRemoveStep_preserves_objects_invExt _ _ _ _ _ h hR)
        (fun h => endpointQueueRemoveStep_kindPreservingWrite _ _ _ _ _ h hR)
      split
      · exact MappingStage.refl _
      · rename_i st2 hT
        have h2 : MappingStage H st1 st2 := MappingStage.of_kindPreservingWrite
          (fun h => storeTcbSignalBoundWoken_preserves_objects_invExt _ _ _ _ h hT)
          (fun h => storeTcbSignalBoundWoken_kindPreservingWrite h hT)
        exact (h1.trans h2).trans (wakeThread_mappingStage _ _ executingCore)
  · exact notificationSignalOnCore_mappingStage

open SeLe4n.Model.SystemState in
/-- The cross-core wait is a kind-preserving write: the notification's store,
the waiter's, and on the block path its link-in and the deschedule. -/
theorem notificationWaitOnCore_kindPreservingWrite {notificationId : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {executingCore : CoreId} {st : SystemState}
    (hObjInv : st.objects.invExt) :
    kindPreservingWrite st (notificationWaitOnCore notificationId waiter executingCore st).1 := by
  unfold notificationWaitOnCore
  cases hObjN : st.getNotification? notificationId with
  | none => simp only; split <;> exact .refl _
  | some ntfn =>
    have hObjRaw : st.objects[notificationId]? = some (.notification ntfn) :=
      (getNotification?_eq_some_iff st notificationId ntfn).mp hObjN
    simp only
    cases hBadge : ntfn.pendingBadge with
    | some badge =>
      simp only
      cases hStore : storeObject notificationId _ st with
      | error e => exact .refl _
      | ok pair =>
        simp only
        obtain ⟨⟨⟩, st1⟩ := pair
        have hK1 := storeObject_kindPreservingWrite hObjInv hStore hObjRaw rfl
          (by simp [KernelObject.objectType])
        have hObj1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hStore
        cases hTcb : storeTcbIpcState st1 waiter .ready with
        | error e => exact .refl _
        | ok st'' => exact hK1.trans (storeTcbIpcState_kindPreservingWrite hObj1 hTcb)
    | none =>
      simp only
      cases hLk : lookupTcb st waiter with
      | none => exact .refl _
      | some tcb =>
        simp only
        split
        · exact .refl _
        · cases hStore : storeObject notificationId _ st with
          | error e => exact .refl _
          | ok pair =>
            simp only
            have hLk1 := lookupTcb_preserved_by_storeObject_notification hLk hObjRaw hObjInv hStore
            obtain ⟨⟨⟩, st1⟩ := pair
            have hK1 := storeObject_kindPreservingWrite hObjInv hStore hObjRaw rfl
              (by simp [KernelObject.objectType])
            have hObj1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hStore
            have hPre : st1.objects[waiter.toObjId]? = some (.tcb tcb) := by
              unfold lookupTcb at hLk1
              split at hLk1
              · cases hLk1
              · exact (getTcb?_eq_some_iff st1 waiter tcb).mp hLk1
            cases hTcb : storeTcbIpcStateAndMessage_fromTcb st1 waiter tcb
                (.blockedOnNotification notificationId) none with
            | error e => exact .refl _
            | ok st2 =>
              simp only
              have hK2 := storeTcbIpcStateAndMessage_fromTcb_kindPreservingWrite hObj1 hPre hTcb
              have hObj2 : st2.objects.invExt := by
                rw [storeTcbIpcStateAndMessage_fromTcb_eq_state] at hTcb
                cases hTcb
                exact withObjectStored_preserves_objects_invExt _ _ _ hObj1
              exact (hK1.trans hK2).trans
                (((linkNtfnWaiter_linksRewritten st2 waiter _ hObj2).kindPreserving
                  (Nat.le_of_eq (WaitRing.LinkRewrite.insertLinks _ _ _ _).2.1.symm)).trans
                  (removeRunnableOnCore_kindPreservingWrite _ _ _))

theorem notificationWaitOnCore_mappingStage {notificationId : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {executingCore : CoreId} {st : SystemState} :
    MappingStage H st (notificationWaitOnCore notificationId waiter executingCore st).1 :=
  MappingStage.of_kindPreservingWrite
    (fun h => notificationWaitOnCore_preserves_objects_invExt _ _ _ _ h)
    notificationWaitOnCore_kindPreservingWrite

theorem notificationWaitCrossCoreDispatchChecked_mappingStage {ctx : LabelingContext}
    {notificationId : SeLe4n.ObjId} {waiter : SeLe4n.ThreadId} {executingCore : CoreId}
    {st : SystemState} :
    MappingStage H st (notificationWaitCrossCoreDispatchChecked ctx notificationId waiter
      executingCore st).1 := by
  unfold notificationWaitCrossCoreDispatchChecked
  split
  · split
    · exact MappingStage.refl _
    · exact notificationWaitOnCore_mappingStage
  · exact MappingStage.refl _

/-! ### ReplyRecv -/

theorem applyRendezvousCallDonation_mappingStage {st st' : SystemState}
    {receiver donor : SeLe4n.ThreadId}
    (h : applyRendezvousCallDonation st receiver donor = .ok st') : MappingStage H st st' := by
  unfold applyRendezvousCallDonation at h
  split at h
  · exact applyCallDonationOnCore_mappingStage h
  · cases h

theorem replyRecvPopDonation_mappingStage {rid : SeLe4n.ReplyId} {target : SeLe4n.ThreadId}
    {st st' : SystemState} {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)}
    (h : replyRecvPopDonation rid target st = .ok (r, st')) : MappingStage H st st' := by
  unfold replyRecvPopDonation at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
        · rename_i st1 hRet
          cases h
          exact (returnDonatedSchedContextResolved_mappingStage hRet).trans
            (MappingStage.of_kindPreservingWrite
              (SchedContextOps.settleReturnedContext_objects_invExt _ _ _)
              fun _ => (SystemState.objectsAgreeOffSchedulerLinks.of_releaseLinks
                (SchedContextOps.settleReturnedContext_agree _ _ _)).kindPreserving
          (SchedContextOps.settleReturnedContext_releaseOnlyWrite _ _ _).ghostsKept)
      · split at h
        · cases h
        · rename_i st1 hK
          cases h
          exact MappingStage.of_kindPreservingWrite
            (fun hI => keepDonatedSchedContextResolved_objects_invExt hI hK)
            (fun hI => keepDonatedSchedContextResolved_kindPreservingWrite hI hK)
    · cases h
  · split at h
    · cases h
    · rename_i st1 hPop
      cases h
      exact popUnheldReplyHead_mappingStage hPop

theorem replyRecvPostReceiveDonation_mappingStage
    {tid nextThread : SeLe4n.ThreadId}
    {returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)} {st st' : SystemState}
    (h : replyRecvPostReceiveDonation tid nextThread returned? st
      = .ok ((), st')) : MappingStage H st st' := by
  unfold replyRecvPostReceiveDonation at h
  split at h
  · split at h
    · split at h
      · cases h
      · rename_i st2 hD
        cases h
        exact (applyRendezvousCallDonation_mappingStage hD)
    · cases h; exact .refl _
  · rename_i holder
    have hH : MappingStage H st (replyRecvHolderDeschedule tid holder st) := by
      unfold replyRecvHolderDeschedule
      split
      · exact MappingStage.refl _
      · exact descheduleAtPlacement_mappingStage st holder
    split at h
    · split at h
      · cases h
      · rename_i st2 hD
        cases h
        exact (hH.trans (applyRendezvousCallDonation_mappingStage hD))
    · cases h
      exact (descheduleAtPlacement_mappingStage st holder)

/-- The reply leg's answer to its caller: the ordinary staging, or the fault
reply's decoded outcome. -/
theorem replyRecvAnswerCaller_mappingStage (answer : Option Architecture.FaultReplyOutcome)
    (st : SystemState) (prevCaller : SeLe4n.ThreadId) (capInfo : Nat) :
    MappingStage H st (replyRecvAnswerCaller answer st prevCaller capInfo) := by
  cases answer with
  | none => exact stageDeliveredMessage_mappingStage _ _ _
  | some o => exact faultReplyApplyOnCore_mappingStage _ _ o

end SeLe4n.Kernel
