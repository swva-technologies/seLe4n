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

/-- Recording declassified hops writes the audit trail alone. -/
theorem recordDeclassifiedHopsFrom {c : Concurrency.CoreId} {actor : DeclassificationActor}
    {tags : TaintWords} {rs : List DeclassifiedHopRecord} {st st' : SystemState}
    (h : Kernel.recordDeclassifiedHopsFrom c actor tags rs st = some st') :
    WritesStage P 0 st st' := by
  induction rs generalizing st tags with
  | nil => exact of_eq (Option.some.inj h).symm
  | cons r rest ih =>
    unfold Kernel.recordDeclassifiedHopsFrom at h
    split at h
    · cases h
    · exact ((of_ledger_eq (k := 0) rfl rfl).trans (ih h)).mono (by omega)

/-- A declassifying signal: the bound signal, then the audit records. -/
theorem notificationSignalDeclassifiedOnCore {ctx : GenericLabelingContext}
    {dp : DeclassificationPolicy} {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge}
    {c : Concurrency.CoreId} {st : SystemState} :
    WritesStage P 0 st (Kernel.notificationSignalDeclassifiedOnCore ctx dp nid badge c st).1 := by
  unfold Kernel.notificationSignalDeclassifiedOnCore
  dsimp only
  split
  · exact refl P 0 st
  split
  · split <;> exact refl P 0 st
  split
  · exact refl P 0 st
  split
  · exact refl P 0 st
  rename_i st1 _ hS
  split
  · exact refl P 0 st
  rename_i st2 hR
  have a : WritesStage P 0 st st1 := of_pair hS (of_ledger_eq (by ledger_close) (by ledger_close))
  exact (a.trans (recordDeclassifiedHopsFrom hR)).mono (by omega)

/-- The declassifying dispatch: the signal, then the donation. -/
theorem notificationSignalDeclassifiedCrossCoreDispatch {ctx : GenericLabelingContext}
    {dp : DeclassificationPolicy} {nid : SeLe4n.ObjId} {badge : SeLe4n.Badge}
    {c : Concurrency.CoreId} {st : SystemState} :
    WritesStage P 0 st
      (Kernel.notificationSignalDeclassifiedCrossCoreDispatch ctx dp nid badge c st).1 := by
  unfold Kernel.notificationSignalDeclassifiedCrossCoreDispatch
  have a := notificationSignalDeclassifiedOnCore (P := P) (ctx := ctx) (dp := dp) (nid := nid)
    (badge := badge) (c := c) (st := st)
  split
  · rename_i st' _ hEq
    rw [hEq] at a
    exact (a.trans (of_ledger_eq (k := 0) (by ledger_close) (by ledger_close))).mono (by omega)
  · rename_i st' _ hEq
    rw [hEq] at a; exact a

/-- The checked bound signal: two flow gates, then seL4's `sendSignal`. -/
theorem notificationSignalBoundCrossCoreDispatchChecked {ctx : LabelingContext}
    {nid : SeLe4n.ObjId} {signaler : SeLe4n.ThreadId} {badge : SeLe4n.Badge}
    {c : Concurrency.CoreId} {st : SystemState} :
    WritesStage P 0 st
      (Kernel.notificationSignalBoundCrossCoreDispatchChecked ctx nid signaler badge c st).1 := by
  unfold Kernel.notificationSignalBoundCrossCoreDispatchChecked
  split
  · split
    · split
      · writes_kept
      · exact refl P 0 st
    · writes_kept
  · exact refl P 0 st

/-- ReplyRecv's reply that completes a pending signal: the checked reply, then
the signal completion, which writes nothing to the ledger. -/
theorem replyRecvCompletesSignalArm {ctx : LabelingContext} {tid prevCaller : SeLe4n.ThreadId}
    {label : Nat} {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId}
    {st st' : SystemState} {u : Unit}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.replyRecvCompletesSignalArm ctx tid prevCaller label msg grant c st = .ok (u, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st st' := by
  unfold Kernel.replyRecvCompletesSignalArm at h
  split at h
  · cases h
  rename_i st1 hT
  have a := replyTransferOnCoreChecked hBadge hStage hT
  split at h
  · exact (a.trans (k' := 0) (of_ledger_eq (LedgerKept.completeSignalArm_physicalWrites h)
      (LedgerKept.completeSignalArm_physicalWritesDrained h))).mono (by omega)
  · cases h; exact a

/-- The scheduling-context bind's label gate reads and refuses; a pass is its
continuation's. -/
theorem schedContextBindLabelGate {ctx : LabelingContext} {xc : Nat} {tid : SeLe4n.ThreadId}
    {scId : SeLe4n.ObjId} {k : Kernel Unit} {n : Nat} {st st' : SystemState} {u : Unit}
    (hk : ∀ {s'} {v : Unit}, k st = .ok (v, s') → WritesStage P n st s')
    (h : Kernel.schedContextBindLabelGate ctx xc tid scId k st = .ok (u, st')) :
    WritesStage P n st st' := by
  unfold Kernel.schedContextBindLabelGate at h
  split at h
  · split at h
    · exact hk h
    · cases h
  · split at h
    · exact hk h
    · split at h
      · exact hk h
      · cases h

/-- The notification bind's arm resolves its capability and hands on to `bind`. -/
theorem tcbBindNotificationArm {bind : SeLe4n.ObjId → SeLe4n.ThreadId → Kernel Unit}
    {tid : SeLe4n.ThreadId} {xc : Nat} {tcbObjId : SeLe4n.ObjId} {n : Nat}
    {st st' : SystemState} {u : Unit}
    (hb : ∀ {nid t s'} {v : Unit}, bind nid t st = .ok (v, s') → WritesStage P n st s')
    (h : Kernel.tcbBindNotificationArm bind tid xc tcbObjId st = .ok (u, st')) :
    WritesStage P n st st' := by
  unfold Kernel.tcbBindNotificationArm at h
  split at h
  · cases h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · exact hb h
  · cases h

/-- A fold of ledger-keeping steps keeps the ledger. -/
theorem foldl_kept {α : Type} (f : SystemState → α → SystemState)
    (hf : ∀ s a, (f s a).physicalWrites = s.physicalWrites ∧
      (f s a).physicalWritesDrained = s.physicalWritesDrained) :
    ∀ (l : List α) (s : SystemState), (l.foldl f s).physicalWrites = s.physicalWrites ∧
      (l.foldl f s).physicalWritesDrained = s.physicalWritesDrained
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, s => by
    obtain ⟨h1, h2⟩ := foldl_kept f hf l (f s a)
    exact ⟨h1.trans (hf s a).1, h2.trans (hf s a).2⟩

/-- A taint join writes an object's taint words alone. -/
theorem joinTaintAt_kept (s : SystemState) (k : SeLe4n.ObjId) (w : TaintWords) :
    (Kernel.joinTaintAt s k w).physicalWrites = s.physicalWrites ∧
      (Kernel.joinTaintAt s k w).physicalWritesDrained = s.physicalWritesDrained := by
  unfold Kernel.joinTaintAt; split <;> exact ⟨by ledger_close, by ledger_close⟩

/-- A taint clear writes an object's taint words alone. -/
theorem clearTaintAt_kept (s : SystemState) (k : SeLe4n.ObjId) :
    (Kernel.clearTaintAt s k).physicalWrites = s.physicalWrites ∧
      (Kernel.clearTaintAt s k).physicalWritesDrained = s.physicalWritesDrained := by
  unfold Kernel.clearTaintAt; split <;> exact ⟨by ledger_close, by ledger_close⟩

/-- A taint step writes taint words alone: its ledger is the arm's. -/
theorem applySyscallTaint {plan : TaintPlan} {pre post : SystemState} :
    WritesStage P 0 post (Kernel.applySyscallTaint plan pre post) := by
  unfold Kernel.applySyscallTaint Kernel.applyTaintStep
  dsimp only
  refine of_ledger_eq ?_ ?_ <;>
  · first
    | exact (foldl_kept _ (fun s p => joinTaintAt_kept s _ _) _ _).1.trans
        ((foldl_kept _ (fun s k => clearTaintAt_kept s k) _ _).1.trans
          (foldl_kept _ (fun s e => joinTaintAt_kept s _ _) _ _).1)
    | exact (foldl_kept _ (fun s p => joinTaintAt_kept s _ _) _ _).2.trans
        ((foldl_kept _ (fun s k => clearTaintAt_kept s k) _ _).2.trans
          (foldl_kept _ (fun s e => joinTaintAt_kept s _ _) _ _).2)

/-- ReplyRecv's two-leg taint writes taint words alone. -/
theorem replyRecvAfterReplyTaint {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {gate : SyscallGate} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {replyBadge : Option SeLe4n.Badge} {replyGrant : Bool}
    {st stPost : SystemState} :
    WritesStage P 0 stPost (Kernel.replyRecvAfterReplyTaint ctx decoded tid c gate rid prevCaller
      replyBadge replyGrant st stPost) := by
  unfold Kernel.replyRecvAfterReplyTaint
  refine WritesStage.trans (k := 0) (k' := 0) ?_ applySyscallTaint |>.mono (by omega)
  split
  · split
    · exact applySyscallTaint
    · exact refl P 0 stPost
  · exact refl P 0 stPost

/-- The checked arm's taint writes taint words alone. -/
theorem checkedArmTaint {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {gate : SyscallGate}
    {st stPost : SystemState} :
    WritesStage P 0 stPost (Kernel.checkedArmTaint ctx decoded tid c gate st stPost) := by
  unfold Kernel.checkedArmTaint
  split
  · split
    · split
      · exact replyRecvAfterReplyTaint
      · exact applySyscallTaint
    · exact applySyscallTaint
  · exact applySyscallTaint

/-- The receive arm on a resolved endpoint: a signal completion, a failed
non-blocking receive, or the rendezvous followed by the delivered message's
staging. -/
theorem receiveResolvedArm {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {gate : SyscallGate} {tid : SeLe4n.ThreadId} {epId : SeLe4n.ObjId} {c : Concurrency.CoreId}
    {st st' : SystemState} {u : Unit}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.receiveResolvedArm ctx decoded gate tid epId c st = .ok (u, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st st' := by
  unfold Kernel.receiveResolvedArm at h
  split at h
  · cases h
  split at h
  · exact of_ledger_eq (LedgerKept.completeSignalArm_physicalWrites h)
      (LedgerKept.completeSignalArm_physicalWritesDrained h)
  split at h
  · cases h; writes_kept
  split at h
  · rename_i st1 _ _ _ hRecv
    split at h
    · cases h
    rename_i stDon hDon
    cases h
    have a : WritesStage P 0 st (Kernel.receiveReturnSchedContext
        (Syscall.wordReceiveBlocks (Kernel.callerSyscallWord st tid)) st tid) :=
      of_ledger_eq (by ledger_close) (by ledger_close)
    have b := of_pair hRecv (endpointReceiveDualWithCapsOnCore (P := P) (endpointId := epId)
      (receiver := tid) (c := c) hBadge)
    have d : WritesStage P 0 st1 stDon := of_ledger_eq (by ledger_close) (by ledger_close)
    exact ((((a.trans b).trans d).trans (hStage _ _ _))).mono (by omega)
  · cases h

/-- The ReplyRecv body with its receive endpoint read between the legs. -/
theorem endpointReplyRecvAnsweringBodyThen {answer : Option FaultReplyOutcome}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage}
    {c : Concurrency.CoreId} {req : Option (Capability × Array SeLe4n.CPtr)}
    {target : Option (TCB × Option CSpaceAddr)} {st st' : SystemState}
    {summary : CapTransferSummary} (hReq : CapRequestBounded req)
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.endpointReplyRecvAnsweringBodyThen answer recvEp tid rid prevCaller msg c req
      target st = .ok (summary, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots + maxExtraCaps) st st' := by
  unfold Kernel.endpointReplyRecvAnsweringBodyThen at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ret st1q hPop
  split at h
  · cases h
  rename_i rs st1p hT
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i st2 _ _ _ hRecv
  split at h
  · cases h
  cases h
  have a : WritesStage P 0 st st1q :=
    of_ledger_eq (by ledger_close) (by ledger_close)
  have b := receiveTransferCaps hReq hBadge hT
  have d := replyRecvAnswerCaller answer st1p prevCaller rs.capInfo hStage
  have e : WritesStage P 0 (Kernel.replyRecvAnswerCaller answer st1p prevCaller rs.capInfo)
      (Kernel.receiveReturnSchedContext true
        (Kernel.replyRecvAnswerCaller answer st1p prevCaller rs.capInfo) tid) :=
    of_ledger_eq (by ledger_close) (by ledger_close)
  have f := of_pair hRecv (endpointReceiveDualWithCapsOnCore (P := P) (receiver := tid)
    (replyId := some rid) (c := c) hBadge)
  have g : WritesStage P 0 st2 st' := of_ledger_eq (by ledger_close) (by ledger_close)
  exact ((((((a.trans b).trans d).trans e).trans f).trans g)).mono (by omega)

/-- The ReplyRecv transfer with its endpoint read between the legs. -/
theorem replyRecvTransferThen {recvEp : SystemState → Except KernelError SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId} {st st' : SystemState}
    {summary : CapTransferSummary}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.replyRecvTransferThen recvEp tid rid prevCaller label msg grant c st =
      .ok (summary, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots + maxExtraCaps) st st' := by
  unfold Kernel.replyRecvTransferThen at h
  split at h
  · refine endpointReplyRecvAnsweringBodyThen ?_ hBadge hStage h
    split
    · exact capRequestBounded_none
    · exact replyCapRequest_bounded st tid grant
  · cases h

/-- ReplyRecv's reply that completes a pending signal, with the endpoint read. -/
theorem replyRecvCompletesSignalArmThen {ctx : LabelingContext}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {tid prevCaller : SeLe4n.ThreadId}
    {label : Nat} {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId}
    {st st' : SystemState} {u : Unit}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.replyRecvCompletesSignalArmThen ctx recvEp tid prevCaller label msg grant c st =
      .ok (u, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots) st st' := by
  unfold Kernel.replyRecvCompletesSignalArmThen at h
  split at h
  · cases h
  rename_i st1 hT
  have a := replyTransferOnCoreChecked hBadge hStage hT
  split at h
  · cases h
  split at h
  · exact (a.trans (k' := 0) (of_ledger_eq (LedgerKept.completeSignalArm_physicalWrites h)
      (LedgerKept.completeSignalArm_physicalWritesDrained h))).mono (by omega)
  · cases h; exact a

/-- ReplyRecv after its reply, when the receive endpoint refuses before the legs. -/
theorem replyRecvAnsweringThen {ctx : LabelingContext}
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {rid : SeLe4n.ReplyId}
    {prevCaller : SeLe4n.ThreadId} {replyBadge : Option SeLe4n.Badge} {replyGrant : Bool}
    {st st' : SystemState} {u : Unit}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (h : Kernel.replyRecvAnsweringThen ctx recvEp decoded tid c rid prevCaller replyBadge
      replyGrant st = .ok (u, st')) :
    WritesStage P (maxExtraCaps + maxOverflowSlots + maxExtraCaps + maxOverflowSlots) st st' := by
  unfold Kernel.replyRecvAnsweringThen at h
  dsimp only at h
  split at h
  · exact (replyRecvCompletesSignalArmThen hBadge hStage h).mono (by omega)
  · split at h
    · rename_i summary st1 hT
      cases h
      exact ((replyRecvTransferThen hBadge hStage hT).trans (hStage _ _ _))
    · cases h

/-- Resolving the invoked capability reads and refuses; a success hands the
state on unchanged. -/
theorem syscallResolveCap_state {gate : SyscallGate} {st st' : SystemState} {cap : Capability}
    (h : Kernel.syscallResolveCap gate st = .ok (cap, st')) : st' = st := by
  unfold Kernel.syscallResolveCap at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · cases h; rfl

/-- A typed invocation resolves its capability, which writes nothing, and
hands on to its operation. -/
theorem syscallInvokeTyped {α : Type} {sid : SyscallId} {gate : SyscallGate}
    {xf : Option (SeLe4n.CPtr × LookupFault)} {op : Capability → Kernel α} {n : Nat}
    {st st' : SystemState} {v : α}
    (hop : ∀ {cap s s'} {w : α}, op cap s = .ok (w, s') → WritesStage P n s s')
    (h : Kernel.syscallInvokeTyped sid gate xf op st = .ok (v, st')) :
    WritesStage P n st st' := by
  unfold Kernel.syscallInvokeTyped at h
  split at h
  · split at h <;> cases h
  rename_i cap s1 hR
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rw [syscallResolveCap_state hR] at h; exact hop h
  · cases h

/-- ReplyRecv after its reply: the checked capability dispatch, or the answering
form when the receive endpoint refuses.  The dispatch's own bound is a premise
until every arm it reaches is counted. -/
theorem dispatchReplyRecvAfterReply {ctx : LabelingContext} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {c : Concurrency.CoreId} {gate : SyscallGate} {n : Nat}
    {st st' : SystemState} {u : Unit}
    (hBadge : ∀ rtcb s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (hStage : ∀ s tid ci, WritesStage P maxOverflowSlots s (Architecture.stageDeliveredMessage s tid ci))
    (hDisp : ∀ {cap s s'} {v : Unit},
      Kernel.dispatchWithCapChecked ctx decoded tid c gate cap s = .ok (v, s') → WritesStage P n s s')
    (h : Kernel.dispatchReplyRecvAfterReply ctx decoded tid c gate st = .ok (u, st')) :
    WritesStage P (max n (maxExtraCaps + maxOverflowSlots + maxExtraCaps + maxOverflowSlots))
      st st' := by
  unfold Kernel.dispatchReplyRecvAfterReply at h
  split at h
  · exact (syscallInvokeTyped hDisp h).mono (Nat.le_max_left _ _)
  · split at h
    · exact (syscallInvokeTyped hDisp h).mono (Nat.le_max_left _ _)
    · exact (replyRecvAnsweringThen hBadge hStage h).mono (Nat.le_max_right _ _)

/-- The capability-only arms' label gates: the notification bind writes nothing
to the ledger, and the other two gates are their continuation's.  The ASID
pool gate's bound is a premise (it is the untyped side's step). -/
theorem dispatchCapabilityOnlyChecked {ctx : LabelingContext} {sid : SyscallId} {xc : Nat}
    {tid : SeLe4n.ThreadId} {cap : Capability} {k : Kernel Unit} {n : Nat}
    {st st' : SystemState} {u : Unit}
    (hk : ∀ {s'} {v : Unit}, k st = .ok (v, s') → WritesStage P n st s')
    (hA : ∀ {pool s'} {v : Unit}, Kernel.asidPoolAssignLabelGate ctx xc tid pool k st = .ok (v, s') →
      WritesStage P n st s')
    (h : Kernel.dispatchCapabilityOnlyChecked ctx sid xc tid cap k st = .ok (u, st')) :
    WritesStage P n st st' := by
  unfold Kernel.dispatchCapabilityOnlyChecked at h
  have hbn : ∀ {nid t s'} {v : Unit}, Kernel.bindNotificationChecked ctx nid t st = .ok (v, s') →
      WritesStage P n st s' := fun hb => of_ledger_eq
    (LedgerKept.bindNotificationChecked_physicalWrites hb)
    (LedgerKept.bindNotificationChecked_physicalWritesDrained hb)
  split at h <;> (revert h; cases cap.target <;> intro h) <;>
    first
    | exact hk h
    | exact tcbBindNotificationArm hbn h
    | exact schedContextBindLabelGate hk h
    | exact hA h

end WritesStage

end SeLe4n.Kernel
