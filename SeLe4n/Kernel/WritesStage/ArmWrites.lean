-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.IpcWrites
import SeLe4n.Kernel.WritesStage.KernelKept.Tail1

/-! # The fault, ReplyRecv and signal arms' physical writes, counted

Each step that reaches a writer is bounded by a `WritesStage` over the writers'
own stages (a badge per extra capability, a message's overflow per delivery),
taken as premises as `IpcWrites.lean` takes them, with every step around them
keeping the ledger (`KernelKept`). -/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture SeLe4n.Kernel.Architecture.IpcBufferRead

namespace WritesStage

variable {P : PhysicalWrite → Prop}

/-- A woken receiver's delivery stages at most one message's overflow. -/
theorem stageWokenDelivery (st : SystemState) (woken? : Option SeLe4n.ThreadId) (capInfo : Nat)
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P maxOverflowSlots st (Architecture.stageWokenDelivery st woken? capInfo) := by
  unfold Architecture.stageWokenDelivery
  split
  · exact hStage _ _ _
  · exact refl P _ _

/-- A ReplyRecv's reply leg transfers at most three capabilities. -/
theorem replyRecvReplyTransfer {answer : Option FaultReplyOutcome} {pre st st' : SystemState}
    {replier prevCaller : SeLe4n.ThreadId} {grant : Bool} {summary : CapTransferSummary}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (h : Kernel.replyRecvReplyTransfer answer pre replier prevCaller grant st = .ok (summary, st')) :
    WritesStage P maxExtraCaps st st' := by
  unfold Kernel.replyRecvReplyTransfer at h
  split at h
  · exact replyTransferCaps hBadge h
  · cases h; exact refl P _ _

/-- **A fault delivery transfers at most three capabilities and stages at most one
message's overflow**: the handler's Call, then the woken receiver's delivery. -/
theorem faultDeliverOnCore {st : SystemState} {tid : SeLe4n.ThreadId} {f : Fault}
    {ctx : FaultContext} {c : Concurrency.CoreId}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st
      (Kernel.faultDeliverOnCore st tid f ctx c).1 := by
  unfold Kernel.faultDeliverOnCore
  dsimp only
  split
  · writes_kept
  · split
    · writes_kept
    · rename_i hp
      have h1 := of_pair hp (endpointCallCrossCoreDispatch (P := P) hBadge)
      exact (h1.trans ((stageWokenDelivery _ _ _ hStage).trans
        (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close)))).mono (by simp)

/-- **A ReplyRecv composite transfers at most three capabilities on each leg and
stages at most one message's overflow**: the reply, the pop, the reply leg's
transfer, the answer's delivery, the receive leg's transfer. -/
theorem endpointReplyRecvAnsweringOnCore {answer : Option FaultReplyOutcome}
    {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId}
    {st st' : SystemState} {summary : CapTransferSummary}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.endpointReplyRecvAnsweringOnCore answer epId tid rid prevCaller msg grant c st =
      .ok (summary, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots + maxExtraCaps) st st' := by
  unfold Kernel.endpointReplyRecvAnsweringOnCore at h
  split at h
  · cases h
  rename_i st1 _ hR
  split at h
  · cases h
  rename_i ret st1q hPop
  split at h
  · cases h
  rename_i rs st1p hT
  split at h
  · cases h
  rename_i st2 _ _ _ hRecv
  split at h
  · cases h
  rename_i hPost
  cases h
  have a : WritesStage P 0 st st1q :=
    of_ledger_eq (by ledger_close) (by ledger_close)
  have b := replyRecvReplyTransfer hBadge hT
  have d := replyRecvAnswerCaller answer st1p prevCaller rs.capInfo hStage
  have e : WritesStage P 0 (Kernel.replyRecvAnswerCaller answer st1p prevCaller rs.capInfo)
      (Kernel.receiveReturnSchedContext true
        (Kernel.replyRecvAnswerCaller answer st1p prevCaller rs.capInfo) tid) :=
    of_ledger_eq (by ledger_close) (by ledger_close)
  have f := of_pair hRecv (endpointReceiveDualWithCapsOnCore (P := P) (endpointId := epId)
    (receiver := tid) (replyId := some rid) (c := c) hBadge)
  have g : WritesStage P 0 st2 st' := of_ledger_eq (by ledger_close) (by ledger_close)
  exact ((((((a.trans b).trans d).trans e).trans f).trans g)).mono (by omega)

/-- The plain ReplyRecv composite: the answering one with no fault answer. -/
theorem endpointReplyRecvOnCore {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage} {grant : Bool}
    {c : Concurrency.CoreId} {st st' : SystemState} {summary : CapTransferSummary}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.endpointReplyRecvOnCore epId tid rid prevCaller msg grant c st = .ok (summary, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots + maxExtraCaps) st st' :=
  endpointReplyRecvAnsweringOnCore hBadge hStage h

/-- The `.replyRecv` arm's transition: the composite at the caller's answer. -/
theorem replyRecvTransferOnCore {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {c : Concurrency.CoreId} {st st' : SystemState} {summary : CapTransferSummary}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.replyRecvTransferOnCore epId tid rid prevCaller label msg grant c st =
      .ok (summary, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots + maxExtraCaps) st st' :=
  endpointReplyRecvAnsweringOnCore hBadge hStage (Kernel.replyRecvTransferOnCore_ok h).2

/-- A checked fault delivery: the gate, then the delivery or the suspension. -/
theorem faultDeliverOnCoreChecked {ctx : LabelingContext} {st : SystemState}
    {tid : SeLe4n.ThreadId} {f : Fault} {fctx : FaultContext} {c : Concurrency.CoreId}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci)) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st
      (Kernel.faultDeliverOnCoreChecked ctx st tid f fctx c).1 := by
  unfold Kernel.faultDeliverOnCoreChecked
  split
  · writes_kept
  · split
    · exact faultDeliverOnCore hBadge hStage
    · writes_kept

end WritesStage

end SeLe4n.Kernel
