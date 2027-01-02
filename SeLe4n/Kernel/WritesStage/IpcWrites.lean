-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.IpcKept
import SeLe4n.Kernel.IPC.CrossCore.CapTransferInPlace

/-! # The IPC buffer writers outside the message delivery

Three writers store one word into a thread's IPC buffer: an unwrapped badge
(`recordUnwrappedBadge`, `recordBadgeOf`) and an error's fifth payload word
(`recordErrorOverflow`, `recordErrorOverflowWord`).  Each appends exactly the
store its address lookup admits, or nothing; the lemmas state that list, and the
stage lemmas take `P` over it.  The capability unwrap loop appends at most one
badge per turn, so at most its fuel.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture SeLe4n.Kernel.Architecture.IpcBufferRead

/-- The store an unwrapped badge makes: its word at the address the buffer lookup
gives, or nothing. -/
def badgeStores (pa? : Option SeLe4n.PAddr) (b : SeLe4n.Badge) : List PhysicalWrite :=
  pa?.toList.map fun pa => .storeUserWord pa b.word

theorem badgeStores_length_le (pa? : Option SeLe4n.PAddr) (b : SeLe4n.Badge) :
    (badgeStores pa? b).length ≤ 1 := by
  cases pa? <;> simp [badgeStores]

/-- **The unwrapped-badge record appends exactly its store.** -/
theorem recordUnwrappedBadge_pending (st : SystemState) (tcb : TCB) (i : Nat) (b : SeLe4n.Badge) :
    (recordUnwrappedBadge st tcb i b).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++
        badgeStores (ipcBufferWordPAddrIn? (lookupIPCBuffer true st tcb)
          (ipcBufferCapsOrBadgesWord i)) b := by
  unfold recordUnwrappedBadge badgeStores
  split <;> rename_i h <;> simp [h, recordPhysicalWrites_pending]

/-- The fifth payload word's store, or nothing. -/
def errorWordStores (pa? : Option SeLe4n.PAddr) (w : UInt64) : List PhysicalWrite :=
  pa?.toList.map fun pa => .storeUserWord pa w

theorem errorWordStores_length_le (pa? : Option SeLe4n.PAddr) (w : UInt64) :
    (errorWordStores pa? w).length ≤ 1 := by
  cases pa? <;> simp [errorWordStores]

/-- **The error-word record appends exactly its store.** -/
theorem recordErrorOverflow_pending (st : SystemState) (tid : SeLe4n.ThreadId) (e : KernelError) :
    (recordErrorOverflow st tid e).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++ errorWordStores (errorOverflowPAddr? st tid e) (e.payloadWord 4) := by
  unfold recordErrorOverflow errorWordStores
  split <;> rename_i h <;> simp [h]

namespace WritesStage

variable {P : PhysicalWrite → Prop} {k : Nat}

/-- A step whose owed list grows by exactly `ws` is a stage of `ws`'s length. -/
theorem of_pending_append {st st' : SystemState} {ws : List PhysicalWrite}
    (h : st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws) (hLen : ws.length ≤ k)
    (hP : ∀ w ∈ ws, P w) : WritesStage P k st st' :=
  ⟨ws, h, hLen, hP⟩

theorem recordUnwrappedBadge (st : SystemState) (tcb : TCB) (i : Nat) (b : SeLe4n.Badge)
    (hk : 1 ≤ k)
    (hP : ∀ w ∈ badgeStores (ipcBufferWordPAddrIn? (lookupIPCBuffer true st tcb)
      (ipcBufferCapsOrBadgesWord i)) b, P w) :
    WritesStage P k st (Kernel.recordUnwrappedBadge st tcb i b) :=
  of_pending_append (recordUnwrappedBadge_pending st tcb i b)
    (Nat.le_trans (badgeStores_length_le _ _) hk) hP

theorem recordErrorOverflow (st : SystemState) (tid : SeLe4n.ThreadId) (e : KernelError)
    (hk : 1 ≤ k) (hP : ∀ w ∈ errorWordStores (errorOverflowPAddr? st tid e) (e.payloadWord 4), P w) :
    WritesStage P k st (Architecture.recordErrorOverflow st tid e) :=
  of_pending_append (recordErrorOverflow_pending st tid e)
    (Nat.le_trans (errorWordStores_length_le _ _) hk) hP

/-- **The capability unwrap loop appends at most one badge per turn**, so at most
its fuel; each badge is a stage the caller supplies (`recordUnwrappedBadge`). -/
theorem ipcUnwrapCapsLoop {caps : Array TransferCap} {endpointId : Option SeLe4n.ObjId}
    {rtcb : TCB} (hBadge : ∀ s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    ∀ (fuel idx : Nat) (slot? : Option CSpaceAddr) (acc : Array CapTransferResult)
      (st st' : SystemState) (summary : CapTransferSummary),
      Kernel.ipcUnwrapCapsLoop caps endpointId rtcb idx slot? acc fuel st = .ok (summary, st') →
      WritesStage P fuel st st'
  | 0, _, _, _, st, st', _, h => by
    simp only [ipcUnwrapCapsLoop_zero, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact refl P 0 st
  | fuel + 1, idx, slot?, acc, st, st', summary, h => by
    rw [ipcUnwrapCapsLoop_succ] at h
    cases hC : caps[idx]? with
    | none =>
      simp only [hC, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact refl P _ st
    | some tc =>
      simp only [hC] at h
      split at h
      · exact ((hBadge st idx _).trans (ipcUnwrapCapsLoop hBadge fuel _ _ _ _ _ _ h)).mono
          (by omega)
      · cases hS : slot? with
        | none =>
          simp only [hS, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact refl P _ st
        | some dst =>
          simp only [hS] at h
          cases hT : ipcTransferSingleCap tc.cap tc.srcSlot dst st with
          | error e =>
            simp only [hT, Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]; exact refl P _ st
          | ok pair =>
            obtain ⟨⟨⟩, sI⟩ := pair
            simp only [hT] at h
            exact ((of_ledger_eq (k := 0)
              (LedgerKept.ipcTransferSingleCap_physicalWrites hT)
              (LedgerKept.ipcTransferSingleCap_physicalWritesDrained hT)).trans
              (ipcUnwrapCapsLoop hBadge fuel _ _ _ _ _ _ h)).mono (by omega)

/-- **The unwrap appends at most one badge per extra capability.** -/
theorem ipcUnwrapCaps {caps : Array TransferCap} {endpointId : Option SeLe4n.ObjId} {rtcb : TCB}
    {slot? : Option CSpaceAddr} {st st' : SystemState} {summary : CapTransferSummary}
    (hBadge : ∀ s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (h : Kernel.ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    WritesStage P caps.size st st' :=
  ipcUnwrapCapsLoop hBadge _ _ _ _ _ _ _ h

end WritesStage

/-! ### At most three extra capabilities -/

/-- A capability-transfer request names at most `maxExtraCaps` addresses. -/
def CapRequestBounded (req : Option (Capability × Array SeLe4n.CPtr)) : Prop :=
  ∀ root addrs, req = some (root, addrs) → addrs.size ≤ maxExtraCaps

theorem capRequestBounded_none : CapRequestBounded none := fun _ _ h => by cases h

private theorem optionMapM_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ys.length = l.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, -, zs, hz, rfl⟩ := h
    simp [optionMapM_length f xs zs hz]

theorem senderExtraCapAddrs_size_le (st : SystemState) (tcb : TCB) (n : Nat) :
    (senderExtraCapAddrs st tcb n).size ≤ maxExtraCaps := by
  unfold senderExtraCapAddrs
  split
  · rename_i addrs h
    rw [List.size_toArray, optionMapM_length _ _ _ h, List.length_range]
    exact Nat.min_le_right _ _
  · simp

theorem senderFrameCapRequest_bounded (st : SystemState) (sender : SeLe4n.ThreadId) (tcb : TCB)
    (grant : Bool) : CapRequestBounded (senderFrameCapRequest st sender tcb grant) := by
  intro root addrs h
  unfold senderFrameCapRequest at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact senderExtraCapAddrs_size_le _ _ _)

theorem blockedSenderCapRequest_bounded (st : SystemState) (sender : SeLe4n.ThreadId) (tcb : TCB) :
    CapRequestBounded (blockedSenderCapRequest st sender tcb) := by
  unfold blockedSenderCapRequest
  split
  · exact capRequestBounded_none
  · exact senderFrameCapRequest_bounded _ _ _ _

theorem receiveCapRequest_bounded (st : SystemState) (endpointId : SeLe4n.ObjId) :
    CapRequestBounded (receiveCapRequest st endpointId) := by
  unfold receiveCapRequest
  split
  · exact capRequestBounded_none
  · split
    · exact capRequestBounded_none
    · exact blockedSenderCapRequest_bounded _ _ _

theorem sendCapRequest_bounded (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload) :
    CapRequestBounded (sendCapRequest st endpointId sender payload) := by
  unfold sendCapRequest
  split
  · exact capRequestBounded_none
  · split
    · exact capRequestBounded_none
    · cases payload with
      | frame _ g _ => exact senderFrameCapRequest_bounded _ _ _ _
      | fault _ _ _ _ => exact capRequestBounded_none

theorem replyCapRequest_bounded (st : SystemState) (replier : SeLe4n.ThreadId) (grant : Bool) :
    CapRequestBounded (replyCapRequest st replier grant) := by
  unfold replyCapRequest
  split
  · exact capRequestBounded_none
  · exact senderFrameCapRequest_bounded _ _ _ _

private theorem extraCapsFromSlots_size (st : SystemState) :
    ∀ (refs : List SlotRef) (acc : Array TransferCap),
      (extraCapsFromSlots st refs acc).size ≤ acc.size + refs.length
  | [], acc => by simp [extraCapsFromSlots]
  | ref :: rest, acc => by
    simp only [extraCapsFromSlots]
    split
    · simp
    · rename_i cap _
      have := extraCapsFromSlots_size st rest (acc.push (TransferCap.fromSlot cap ref))
      simp at this ⊢; omega

theorem resolveExtraCaps_size_le (root : Capability) (addrs : Array SeLe4n.CPtr) (g : Bool)
    (st : SystemState) : (resolveExtraCaps root addrs g st).size ≤ addrs.size := by
  unfold resolveExtraCaps
  split
  · simp
  · split
    · simp
    · rename_i refs h
      have hl := optionMapM_length _ _ _ h
      have := extraCapsFromSlots_size st refs #[]
      simp at this; rw [hl] at this; simpa using this

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- **A capability transfer appends at most one badge per extra capability**, so
at most three. -/
theorem receiveTransferCaps {req : Option (Capability × Array SeLe4n.CPtr)}
    {endpointId : Option SeLe4n.ObjId} {target? : Option (TCB × Option CSpaceAddr)}
    {st st' : SystemState} {summary : CapTransferSummary} (hReq : CapRequestBounded req)
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (h : Kernel.receiveTransferCaps req endpointId target? st = .ok (summary, st')) :
    WritesStage P maxExtraCaps st st' := by
  unfold Kernel.receiveTransferCaps at h
  split at h
  · cases h; exact refl P _ _
  · rename_i root addrs
    dsimp only at h
    split at h
    · cases h; exact refl P _ _
    · split at h
      · cases h; exact refl P _ _
      · exact (ipcUnwrapCaps (hBadge _) h).mono (Nat.le_trans
          (resolveExtraCaps_size_le _ _ _ _) (hReq _ _ rfl))

theorem replyTransferCaps {pre st st' : SystemState} {replier caller : SeLe4n.ThreadId}
    {grant : Bool} {summary : CapTransferSummary}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (h : Kernel.replyTransferCaps pre replier caller grant st = .ok (summary, st')) :
    WritesStage P maxExtraCaps st st' :=
  receiveTransferCaps (replyCapRequest_bounded _ _ _) hBadge h

end WritesStage

/-! ### The arms that transfer capabilities -/

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- Closes a stage goal over a step that keeps the ledger and its drained flag. -/
macro "writes_kept" : tactic => `(tactic| (apply WritesStage.of_ledger_eq <;> (ledger_close; done)))

/-- Closes a stage goal whose last step is a capability transfer `hR`, every step
before it keeping the ledger. -/
macro "writes_after_transfer " hReq:term:max hB:term:max : tactic =>
  `(tactic| (rename_i hR
             exact ((of_ledger_eq (k := 0) (by ledger_close) (by ledger_close)).trans
               (receiveTransferCaps $hReq $hB hR)).mono (by simp)))

theorem endpointSendWithCapsOnCore {endpointId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId}
    {payload : SendPayload} {c : Concurrency.CoreId} {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    WritesStage P maxExtraCaps st
      (Kernel.endpointSendWithCapsOnCore endpointId sender payload c st).1 := by
  unfold Kernel.endpointSendWithCapsOnCore
  dsimp only
  repeat' split
  all_goals first
    | writes_kept
    | writes_after_transfer (sendCapRequest_bounded _ _ _ _) hBadge

theorem endpointReceiveWithCapsOnCore {endpointId : SeLe4n.ObjId}
    {receiver : SeLe4n.ThreadId} {replyId : Option SeLe4n.ReplyId} {c : Concurrency.CoreId}
    {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    WritesStage P maxExtraCaps st
      (Kernel.endpointReceiveWithCapsOnCore endpointId receiver replyId c st).1 := by
  unfold Kernel.endpointReceiveWithCapsOnCore
  dsimp only
  repeat' split
  all_goals first
    | writes_kept
    | writes_after_transfer (receiveCapRequest_bounded _ _) hBadge

theorem endpointCallWithCapsOnCore {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId}
    {payload : SendPayload} {c : Concurrency.CoreId} {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    WritesStage P maxExtraCaps st
      (Kernel.endpointCallWithCapsOnCore endpointId caller payload c st).1 := by
  unfold Kernel.endpointCallWithCapsOnCore
  dsimp only
  repeat' split
  all_goals first
    | writes_kept
    | writes_after_transfer (sendCapRequest_bounded _ _ _ _) hBadge

theorem endpointSendCrossCoreDispatchChecked {ctx : LabelingContext}
    {endpointId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId} {payload : SendPayload}
    {c : Concurrency.CoreId} {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    WritesStage P maxExtraCaps st
      (Kernel.endpointSendCrossCoreDispatchChecked ctx endpointId sender payload c st).1 := by
  unfold Kernel.endpointSendCrossCoreDispatchChecked
  split
  · exact endpointSendWithCapsOnCore hBadge
  · exact refl P _ _

/-- A stage to a pair's state is a stage to the state a match on the pair names. -/
theorem of_pair {α : Type} {st a : SystemState} {b : α} {p : SystemState × α} {k : Nat}
    (hp : p = (a, b)) (h : WritesStage P k st p.1) : WritesStage P k st a := by
  subst hp; exact h

theorem endpointCallCrossCoreDispatch {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId}
    {payload : SendPayload} {c : Concurrency.CoreId} {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    WritesStage P maxExtraCaps st
      (Kernel.endpointCallCrossCoreDispatch endpointId caller payload c st).1 := by
  have hW := endpointCallWithCapsOnCore (P := P) (endpointId := endpointId) (caller := caller)
    (payload := payload) (c := c) (st := st) hBadge
  unfold Kernel.endpointCallCrossCoreDispatch
  dsimp only
  split
  · rename_i hp; exact of_pair hp hW
  · rename_i hp
    have h1 := of_pair hp hW
    repeat' split
    all_goals first
      | exact h1
      | exact (h1.trans (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).mono
          (by simp)

theorem endpointCallCrossCoreDispatchChecked {ctx : LabelingContext}
    {endpointId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId} {payload : SendPayload}
    {c : Concurrency.CoreId} {st : SystemState}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    WritesStage P maxExtraCaps st
      (Kernel.endpointCallCrossCoreDispatchChecked ctx endpointId caller payload c st).1 := by
  unfold Kernel.endpointCallCrossCoreDispatchChecked
  split
  · exact endpointCallCrossCoreDispatch hBadge
  · exact refl P _ _

/-- **A ReplyRecv's answer stages at most one message's overflow.** -/
theorem replyRecvAnswerCaller (answer : Option FaultReplyOutcome) (st : SystemState)
    (prevCaller : SeLe4n.ThreadId) (capInfo : Nat)
    (hStage : ∀ s tid ci, WritesStage P IpcBufferRead.maxOverflowSlots s
      (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P IpcBufferRead.maxOverflowSlots st
      (Kernel.replyRecvAnswerCaller answer st prevCaller capInfo) := by
  unfold Kernel.replyRecvAnswerCaller
  split
  · exact hStage _ _ _
  · writes_kept

/-- **A checked reply delivery transfers at most three capabilities and stages at most one
message's overflow.** -/
theorem replyDeliverOnCoreChecked {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : Concurrency.CoreId} {keep : Bool} {st st' : SystemState} {u : Unit}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P IpcBufferRead.maxOverflowSlots s
      (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.replyDeliverOnCoreChecked ctx replier callerTid mi regs msg grant c st keep =
      .ok (u, st')) :
    WritesStage P (maxExtraCaps + IpcBufferRead.maxOverflowSlots) st st' := by
  unfold Kernel.replyDeliverOnCoreChecked at h
  split at h
  · split at h
    · cases h; writes_kept
    · cases h
  · split at h
    · split at h
      · rename_i hR
        cases h
        exact ((of_ledger_eq (k := 0) (by ledger_close) (by ledger_close)).trans
          ((replyTransferCaps hBadge hR).trans (hStage _ _ _))).mono (by simp)
      · cases h
    · cases h

/-- The writes a checked reply may hand the HAL: its delivery's capability
transfer and overflow slots, then one timeout fault delivery's (WS-SX SX69.2). -/
def replyTransferWriteBound : Nat :=
  (maxExtraCaps + IpcBufferRead.maxOverflowSlots) + (maxExtraCaps + IpcBufferRead.maxOverflowSlots)

/-- WS-SX SX69.2: **the reply's timeout tail hands the HAL at most one fault
delivery's writes**: the consumed count's restart and the answered thread's
removal write none, the timeout Call at most its capability transfer's, the
woken handler's frame its overflow slots, the record none. -/
theorem replyTimeoutTail {ctx : LabelingContext} {c : Concurrency.CoreId} {st : SystemState}
    {t : SeLe4n.ThreadId} {a : Bool}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P IpcBufferRead.maxOverflowSlots s
      (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P (maxExtraCaps + IpcBufferRead.maxOverflowSlots) st
      (Kernel.replyTimeoutTail ctx c st t a) := by
  rcases replyTimeoutTail_shape ctx c st t a with h | ⟨scId, sc, f, fctx, -, -, h⟩ <;> rw [h]
  · exact refl P _ _
  have h0 : WritesStage P 0 st
      (descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t) :=
    of_ledger_eq
      (by rw [LedgerKept.descheduleAtPlacement_physicalWrites]
          unfold SystemState.updateSchedContext; ledger_pure)
      (by rw [LedgerKept.descheduleAtPlacement_physicalWritesDrained]
          unfold SystemState.updateSchedContext; ledger_pure)
  generalize descheduleAtPlacement (st.updateSchedContext scId SchedContext.updateConsumed) t
    = X at h0
  rcases timeoutFaultDeliverOnCore_shape X t f fctx c with
    hx | ⟨tgt, -, ⟨st', er, hc, hx⟩ | ⟨st', sm, sg, hc, hx⟩⟩ <;> rw [hx]
  · exact h0.mono (by omega)
  · have h1 := endpointCallWithCapsOnCore (P := P) (endpointId := tgt.endpoint) (caller := t)
      (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) (st := X) hBadge
    rw [hc] at h1
    exact (h0.trans h1).mono (by omega)
  · have h1 := endpointCallWithCapsOnCore (P := P) (endpointId := tgt.endpoint) (caller := t)
      (payload := .fault f fctx tgt.cap.badge tgt.cap.canLinkReply) (c := c) (st := X) hBadge
    rw [hc] at h1
    have h2 : WritesStage P IpcBufferRead.maxOverflowSlots st'
        (Architecture.stageWokenDelivery st' ((X.getEndpoint? tgt.endpoint).bind (·.recvHead))
          sm.capInfo) := by
      unfold Architecture.stageWokenDelivery
      split
      · exact hStage _ _ _
      · exact refl P _ _
    exact (((h0.trans h1).trans h2).trans
      (of_ledger_eq (k := 0) (by unfold recordPendingFault; ledger_close)
        (by unfold recordPendingFault; ledger_close))).mono (by omega)

/-- **A checked reply hands the HAL its delivery's writes, then at most one
timeout fault delivery's.** -/
theorem replyTransferOnCoreChecked {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : Concurrency.CoreId} {keep : Bool} {st st' : SystemState} {u : Unit}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P IpcBufferRead.maxOverflowSlots s
      (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep =
      .ok (u, st')) :
    WritesStage P replyTransferWriteBound st st' := by
  obtain ⟨s1, h1, rfl⟩ := replyTransferOnCoreChecked_ok_iff.mp (by cases u; exact h)
  exact (replyDeliverOnCoreChecked hBadge hStage h1).trans (replyTimeoutTail hBadge hStage)

end WritesStage

end SeLe4n.Kernel
