-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RoutedArms.Report
import SeLe4n.Kernel.ReplyRecvReplyWritten

/-!
# The after-reply route, its reply leg in place

The routed reply-receive whose reply answers a caller and whose receive
capability the entry refuses runs the reply step and reads the receive
capability on the state it left (`replyRecvAfterReplyRunR`, seL4's
`handleInvocation` then `handleRecv`).  Here that route is compiled in the
composed style: an unfaulted caller answered by a reply of at most four words
that transfers no capability, on a reply arm whose leg guard passes
(`replyRecvAfterReplyLegCode`), takes the arm's reply leg and pop in place and
the caller's frame written into its saved registers
(`replyRecvAnsweringReplyLegR_arm_inPlace`); the receive capability is then
resolved on the state that leaves in continuation form, and a refusal is handed
on as its words.  Every other shape takes the specification's path.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency

/-- `replyRecvAfterReplyOutcome` with its one question of the entry state --
whether the operand's lookup passed there -- asked before the route runs
(`entryLookupOk`), so the route is handed the state with nothing else holding
it (`replyRecvAfterReplyOutcome_eq_of`). -/
@[inline] noncomputable def replyRecvAfterReplyOutcomeOf {β : Type} (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (gate : SyscallGate) (entryLookupOk : Bool)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SeLe4n.CPtr → KernelError → SystemState → β)
    (r : Except (KernelError × SystemState) (Unit × SystemState)) : β :=
  match r with
  | .ok v => kRes (.ok v)
  | .error (ke, s) =>
    let replyFault := fun (_ : Unit) =>
      match receiveReplyFaults { gate with cspaceRootCap := callerCspaceRoot s tid } decoded s ke with
      | some (replyAddr, lf) => kLook replyAddr (.failedLookup false lf) s
      | none => kRes (.error (ke, s))
    if entryLookupOk then replyFault ()
    else
      match operationOperandLookup decoded.operation gate
          (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) s with
      | .error (a, e) => if e = ke then kLook a e s else replyFault ()
      | .ok _ => replyFault ()

/-- Whether the operand's lookup passes on a state, as a word. -/
noncomputable def replyRecvEntryLookupOk (decoded : SyscallDecodeResult) (gate : SyscallGate)
    (st : SystemState) : Bool :=
  match operationOperandLookup decoded.operation gate
      (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st with
  | .ok _ => true
  | .error _ => false

theorem replyRecvAfterReplyOutcome_eq_of {β : Type} (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (gate : SyscallGate) (st : SystemState)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SeLe4n.CPtr → KernelError → SystemState → β)
    (r : Except (KernelError × SystemState) (Unit × SystemState)) :
    replyRecvAfterReplyOutcome tid decoded gate st kRes kLook r =
      replyRecvAfterReplyOutcomeOf tid decoded gate (replyRecvEntryLookupOk decoded gate st)
        kRes kLook r := by
  unfold replyRecvAfterReplyOutcome replyRecvAfterReplyOutcomeOf replyRecvEntryLookupOk
  rcases r with ⟨ke, s⟩ | v
  · dsimp only
    cases operationOperandLookup decoded.operation gate
        (operationExtraCapCount decoded.operation decoded.msgInfo.extraCaps) st <;> rfl
  · rfl


/-- **The reply arm whose reply leg the after-reply route writes in place**, as
a code read on the pre-state: 1 to 4 for the arm whose reply-leg guard passes
first (`ReplyRecvArm.legGuard`), where the caller `c` carries no fault, its
reply object is the one named and present, and the reply transfers no
capability (`replyRecvReplyInertW`); 0 otherwise.  Out of line, with the state
borrowed (`replyRecvAfterReplyLegCode_spec`). -/
@[noinline] def replyRecvAfterReplyLegCode (st : @& SystemState) (tid c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (grant : Bool) : Nat :=
  match st.getTcb? c with
  | some ct =>
      if SeLe4n.ReplyId.linkIs ct.replyObjectCode rid && (st.getReply? rid).isSome &&
          !threadHasPendingFault st c && replyRecvReplyInertW st tid c grant then
        if ReplyRecvArm.rendezvous.legGuard st tid c rid ct then 1
        else if ReplyRecvArm.donated.legGuard st tid c rid ct then 2
        else if ReplyRecvArm.held.legGuard st tid c rid ct then 3
        else if ReplyRecvArm.unheld.legGuard st tid c rid ct then 4
        else 0
      else 0
  | none => 0

theorem replyRecvAfterReplyLegCode_spec {st : SystemState} {tid c : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {grant : Bool} (h : replyRecvAfterReplyLegCode st tid c rid grant ≠ 0) :
    ∃ (ct : TCB) (rp : Reply),
      (ReplyRecvArm.ofCode (replyRecvAfterReplyLegCode st tid c rid grant)).LegAdmits
        ⟨replyHeadContextCode st rid⟩ (determineTargetCore st c) st tid c rid ct ∧
      st.objects[c.toObjId]? = some (.tcb ct) ∧ ct.replyObject = some rid ∧
      st.objects[rid.toObjId]? = some (.reply rp) ∧ threadHasPendingFault st c = false ∧
      replyTransferInert st tid ct grant = true := by
  unfold replyRecvAfterReplyLegCode at h ⊢
  cases hTc : st.getTcb? c with
  | none => rw [hTc] at h; exact absurd rfl h
  | some ct =>
  rw [hTc] at h
  simp only at h ⊢
  have hCT : st.objects[c.toObjId]? = some (.tcb ct) := (SystemState.getTcb?_eq_some_iff _ _ _).mp hTc
  by_cases hG : (SeLe4n.ReplyId.linkIs ct.replyObjectCode rid && (st.getReply? rid).isSome &&
      !threadHasPendingFault st c && replyRecvReplyInertW st tid c grant) = true
  · have hG' := hG
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG'
    obtain ⟨⟨⟨hRO, hRpS⟩, hF⟩, hIn⟩ := hG'
    obtain ⟨rp, hRp⟩ := Option.isSome_iff_exists.mp hRpS
    have hRO' : ct.replyObject = some rid := by
      exact (SeLe4n.ReplyId.linkIs_iff _ _).mp hRO
    have fin : ∀ arm : ReplyRecvArm, arm.legGuard st tid c rid ct = true →
        ∃ (ct' : TCB) (rp : Reply),
          arm.LegAdmits ⟨replyHeadContextCode st rid⟩ (determineTargetCore st c) st tid c
            rid ct' ∧
          st.objects[c.toObjId]? = some (.tcb ct') ∧ ct'.replyObject = some rid ∧
          st.objects[rid.toObjId]? = some (.reply rp) ∧ threadHasPendingFault st c = false ∧
          replyTransferInert st tid ct' grant = true :=
      fun _ hA => ⟨ct, rp, ReplyRecvArm.legGuard_spec hA, hCT, hRO',
        (SystemState.getReply?_eq_some_iff _ _ _).mp hRp, hF, replyRecvReplyInertW_spec hIn hCT⟩
    simp only [hG, ↓reduceIte] at h ⊢
    by_cases h1 : ReplyRecvArm.rendezvous.legGuard st tid c rid ct = true
    · simp only [h1, ↓reduceIte]; exact fin _ h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h2 : ReplyRecvArm.donated.legGuard st tid c rid ct = true
    · simp only [h2, ↓reduceIte]; exact fin _ h2
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h3 : ReplyRecvArm.held.legGuard st tid c rid ct = true
    · simp only [h3, ↓reduceIte]; exact fin _ h3
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h4 : ReplyRecvArm.unheld.legGuard st tid c rid ct = true
    · simp only [h4, ↓reduceIte]; exact fin _ h4
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd rfl h
  · simp only [hG, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd rfl h

/-- **The after-reply route's reply leg in place, over every arm**: under the
arm's reply-leg guard, a caller carrying no fault, a reply of at most four words
that transfers no capability, the reply step (`replyRecvAnsweringReplyLegR`:
the reply leg, the pop, the reply's capability transfer and the caller's
answer) is the arm's reply leg and pop in place, the caller's frame then
written into its saved registers, and hands back what the arm's pop returns. -/
theorem replyRecvAnsweringReplyLegR_arm_inPlace (arm : ReplyRecvArm) (st : SystemState)
    (tid c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badge : Option SeLe4n.Badge) (grant : Bool)
    (core : CoreId) (ct : TCB) (rp : Reply)
    (hAd : arm.LegAdmits ⟨replyHeadContextCode st rid⟩ (determineTargetCore st c) st tid c
      rid ct)
    (hSz4 : Architecture.regMessageLength layout len ≤ 4)
    (hT : st.objects[c.toObjId]? = some (.tcb ct)) (hRO : ct.replyObject = some rid)
    (hRp : st.objects[rid.toObjId]? = some (.reply rp))
    (hInert : replyTransferInert st tid ct grant = true) :
    replyRecvAnsweringReplyLegR none tid rid c
        { registers := Architecture.regMessageBody layout rf len, badge := badge } core
        (replyCapRequest st tid grant) (receiverCapTarget? st c) st =
      .ok (arm.returned ⟨replyHeadContextCode st rid⟩ tid,
        writeDeliveredFrameIfReady
          (arm.pop (storeReplyLegReady st c rid) c tid ⟨replyHeadContextCode st rid⟩
            (determineTargetCore st c)) c (Architecture.regMessageFrame layout rf len badge)
          (fun _ => arm.pop (storeReplyLegReady st c rid) c tid ⟨replyHeadContextCode st rid⟩
            (determineTargetCore st c))) := by
  have hSz4' : (Architecture.regMessageBody layout rf len).size ≤ 4 := by
    rw [Architecture.regMessageBody_size]; exact hSz4
  have hSz : ¬ (Architecture.regMessageBody layout rf len).size > maxMessageRegisters := by
    have : maxMessageRegisters = 120 := rfl
    omega
  obtain ⟨hNe, -, S1, x, hEq, hPop⟩ := ReplyRecvArm.legPop arm st tid c rid
    { registers := Architecture.regMessageBody layout rf len, badge := badge } core ct rp hAd hSz
    hT hRO hRp
  have hPopR := replyRecvPopDonationR_eq rid c S1
  rw [hPop] at hPopR
  have hPopR' : replyRecvPopDonationR rid c S1 =
      .ok (arm.returned ⟨replyHeadContextCode st rid⟩ tid,
        arm.pop (storeReplyLeg st c rid
          { registers := Architecture.regMessageBody layout rf len, badge := badge }) c tid
          ⟨replyHeadContextCode st rid⟩ (determineTargetCore st c)) := by
    revert hPopR
    cases replyRecvPopDonationR rid c S1 with
    | error es => intro h; cases h
    | ok v => intro h; cases h; rfl
  have hTc : st.getTcb? c = some ct := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hT
  have hXf := replyTransferCaps_of_inert st tid c grant ct hTc hInert
  unfold replyRecvAnsweringReplyLegR
  rw [hEq]
  dsimp only
  rw [replyRecvEntryPopRefusal?_none_of_pop hEq hPop]
  dsimp only
  rw [hPopR']
  dsimp only
  have hDone : ∀ P, receiveTransferCapsDone (replyCapRequest st tid grant) none
      (receiverCapTarget? st c) P = ({ results := #[] }, P) := by
    intro P
    have h1 := receiveTransferCaps_eq_done (replyCapRequest st tid grant) none
      (receiverCapTarget? st c) P
    have h2 := hXf P
    unfold replyTransferCaps at h2
    exact Except.ok.inj (h1.symm.trans h2)
  rw [hDone]
  simp only [replyRecvAnswerCaller, CapTransferSummary.capInfo_empty]
  rw [ReplyRecvArm.pop_leg_hold arm st c tid rid _]
  rw [stageDeliveredMessage_holdMessage _ _ _ hSz4',
    Architecture.returnFrameOfMessage_regMessageBody]
  exact congrArg (fun S => (.ok (arm.returned ⟨replyHeadContextCode st rid⟩ tid, S) :
      ReplyStepResult))
    (writeDeliveredFrameIfReady_of_ready _ _ _
      (arm.pop_callerReady st c tid rid _ _ ct hT (fun e => by
        rw [e, hT] at hRp; cases hRp)).forall)

/-- The gate a reply-receive's receive capability is resolved through, from the
caller's CSpace root `root?` and the operand's address. -/
@[inline] def replyRecvOperandGate (tid : SeLe4n.ThreadId) (root? : Option Capability)
    (capAddr : SeLe4n.CPtr) : SyscallGate :=
  { callerId := tid, cspaceRootCap := root?, capAddr := capAddr,
    requiredRight := operationRequiredRight .replyRecv }

/-- **The receive capability's resolution in continuation form**
(`syscallResolveCap` on `replyRecvOperandGate`): a failed walk to `onFail` as
its fault's words, an empty slot or a reserved object's capability to
`onEmpty`, the capability to `onCap` (`replyRecvSlotK_eq`). -/
@[inline] def replyRecvSlotK {β : Type} (root? : Option Capability) (capAddr : SeLe4n.CPtr)
    (s : SystemState) (onFail : UInt64 → UInt64 → UInt64 → UInt64 → β) (onEmpty : Unit → β)
    (onCap : Capability → β) : β :=
  match root? with
  | some root =>
    lookupSlotFromK root capAddr s onFail fun cn sl =>
      match SystemState.lookupSlotCap s { cnode := cn, slot := sl } with
      | none => onEmpty ()
      | some cap => if SeLe4n.Kernel.capTargetsReservedKernelObject cap then onEmpty () else onCap cap
  | none => onFail 1 0 0 0

theorem replyRecvSlotK_eq {β : Type} (tid : SeLe4n.ThreadId) (root? : Option Capability)
    (capAddr : SeLe4n.CPtr) (s : SystemState) (onFail : UInt64 → UInt64 → UInt64 → UInt64 → β)
    (onEmpty : Unit → β) (onCap : Capability → β) :
    replyRecvSlotK root? capAddr s onFail onEmpty onCap =
      match syscallResolveCap (replyRecvOperandGate tid root? capAddr) s with
      | .error (.failedLookup _ f) => onFail (f.word 0) (f.word 1) (f.word 2) (f.word 3)
      | .error _ => onEmpty ()
      | .ok (cap, _) => onCap cap := by
  unfold replyRecvSlotK syscallResolveCap SyscallGate.lookupSlot replyRecvOperandGate
  cases root? with
  | none => rfl
  | some root =>
    dsimp only
    rw [lookupSlotFromK_eq]
    cases lookupSlotFrom root capAddr s with
    | error f => rfl
    | ok ref =>
      dsimp only
      cases SystemState.lookupSlotCap s ref with
      | none => rfl
      | some cap =>
        dsimp only
        cases SeLe4n.Kernel.capTargetsReservedKernelObject cap <;> rfl

/-- **The receive's endpoint read on a state, in continuation form**
(`replyRecvReceiveEndpoint` on `replyRecvOperandGate`): its refusal handed to
`kErr` as its discriminant and payload words, so none is built
(`replyRecvReceiveEndpointK_eq`). -/
@[inline] def replyRecvReceiveEndpointK {β : Type} (ctx : LabelingContext)
    (root? : Option Capability) (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (s : SystemState)
    (kErr : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → β) (kOk : SeLe4n.ObjId → β) : β :=
  replyRecvSlotK root? capAddr s
    (fun t a b c => kErr (KernelError.failedLookup false .invalidRoot).toDiscriminant 0 t a b c)
    (fun _ => kErr (KernelError.invalidCapability 0).toDiscriminant 0 0 0 0 0)
    fun cap =>
      if !operationTargetAccepted .replyRecv s cap then
        kErr (KernelError.invalidCapability 0).toDiscriminant 0 0 0 0 0
      else if !cap.admitsRight (operationRequiredRight .replyRecv) then
        kErr (operationMissingRightError .replyRecv).toDiscriminant 0 0 0 0 0
      else
        match cap.target with
        | .object epId =>
          if endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) then
            kOk epId
          else kErr KernelError.flowDenied.toDiscriminant 0 0 0 0 0
        | _ => kErr (KernelError.invalidCapability 0).toDiscriminant 0 0 0 0 0

theorem replyRecvReceiveEndpointK_eq {β : Type} (ctx : LabelingContext)
    (root? : Option Capability) (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (s : SystemState)
    (kErr : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → β) (kOk : SeLe4n.ObjId → β) :
    replyRecvReceiveEndpointK ctx root? capAddr tid s kErr kOk =
      match replyRecvReceiveEndpoint ctx (replyRecvOperandGate tid root? capAddr) tid s with
      | .ok epId => kOk epId
      | .error e => kErr e.toDiscriminant (e.payloadWord 0) (e.payloadWord 1) (e.payloadWord 2)
          (e.payloadWord 3) (e.payloadWord 4) := by
  unfold replyRecvReceiveEndpointK replyRecvSlotK replyRecvReceiveEndpoint syscallResolveCap
    SyscallGate.lookupSlot replyRecvOperandGate
  cases root? with
  | none => rfl
  | some root =>
    dsimp only
    rw [lookupSlotFromK_eq]
    cases lookupSlotFrom root capAddr s with
    | error f => rfl
    | ok ref =>
      dsimp only
      cases SystemState.lookupSlotCap s ref with
      | none => rfl
      | some cap =>
        dsimp only
        cases SeLe4n.Kernel.capTargetsReservedKernelObject cap
        · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          dsimp only
          cases operationTargetAccepted .replyRecv s cap
          · rfl
          · cases cap.admitsRight (operationRequiredRight .replyRecv)
            · rfl
            · cases cap.target with
              | object epId =>
                rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
                dsimp only
                cases endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) <;>
                  rfl
              | _ => rfl
        · rfl

/-- **An operand resolves through the root's words as through the root.** -/
theorem syscallResolveCap_rootOfWords (tid : SeLe4n.ThreadId) (r : Option Capability)
    (a : SeLe4n.CPtr) :
    syscallResolveCap (replyRecvOperandGate tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r)) a) =
      syscallResolveCap (replyRecvOperandGate tid r a) := by
  funext st
  have h : SyscallGate.lookupSlot (replyRecvOperandGate tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r)) a) st =
      SyscallGate.lookupSlot (replyRecvOperandGate tid r a) st :=
    SyscallGate.lookupSlot_rootOfWords tid r a _ st
  unfold syscallResolveCap
  rw [h]

/-- The receive's endpoint is read through the root's words as through the
slot. -/
theorem replyRecvReceiveEndpoint_rootOfWords (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (r : Option Capability) (a : SeLe4n.CPtr) (tid' : SeLe4n.ThreadId) :
    replyRecvReceiveEndpoint ctx (replyRecvOperandGate tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r)) a) tid' =
      replyRecvReceiveEndpoint ctx (replyRecvOperandGate tid r a) tid' := by
  funext st
  unfold replyRecvReceiveEndpoint
  rw [syscallResolveCap_rootOfWords]
  rfl

/-- The operand's lookup passes through the root's words as through the slot. -/
theorem operationOperandLookup_rootOfWords (sid : OperationId) (tid : SeLe4n.ThreadId)
    (r : Option Capability) (a : SeLe4n.CPtr) (xc : Nat) :
    operationOperandLookup sid (replyRecvOperandGate tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r)) a) xc =
      operationOperandLookup sid (replyRecvOperandGate tid r a) xc := by
  funext st
  unfold operationOperandLookup
  rw [syscallResolveCap_rootOfWords]
  rfl

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The receive's endpoint read on a state, its refusal made where it is
returned** (`replyRecvReceiveEndpoint` on `replyRecvOperandGate`,
`replyRecvReceiveEndpointR_eq`): no gate and no capability is built. -/
@[inline] def replyRecvReceiveEndpointR (ctx : LabelingContext)
    (root? : Option Capability) (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (s : SystemState) :
    Except KernelError SeLe4n.ObjId :=
  replyRecvSlotK root? capAddr s
    (fun t a b c => .error (.lookupRefused t a b c))
    (fun _ => .error (.invalidCapability 0))
    fun cap =>
      if !operationTargetAccepted .replyRecv s cap then .error .invalidCapabilityZero
      else if !cap.admitsRight (operationRequiredRight .replyRecv) then
        .error (operationMissingRightError .replyRecv)
      else
        match cap.target with
        | .object epId =>
          if endpointFlowGate ctx epId (ctx.endpointLabelOf epId) (ctx.threadLabelOf tid) then
            .ok epId
          else .error .flowDenied
        | _ => .error .invalidCapabilityZero

theorem replyRecvReceiveEndpointR_eq (ctx : LabelingContext) (root? : Option Capability)
    (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (s : SystemState) :
    replyRecvReceiveEndpointR ctx root? capAddr tid s =
      replyRecvReceiveEndpoint ctx (replyRecvOperandGate tid root? capAddr) tid s := by
  unfold replyRecvReceiveEndpointR replyRecvSlotK replyRecvReceiveEndpoint syscallResolveCap
    SyscallGate.lookupSlot replyRecvOperandGate
  cases root? with
  | none => rfl
  | some root =>
    dsimp only
    rw [lookupSlotFromK_eq]
    cases lookupSlotFrom root capAddr s with
    | error f => simp only [KernelError.lookupRefused_word]
    | ok ref =>
      dsimp only
      cases SystemState.lookupSlotCap s ref with
      | none => rfl
      | some cap =>
        dsimp only
        cases SeLe4n.Kernel.capTargetsReservedKernelObject cap
        · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          dsimp only
          cases operationTargetAccepted .replyRecv s cap
          · rfl
          · cases cap.admitsRight (operationRequiredRight .replyRecv)
            · rfl
            · cases cap.target with
              | object epId =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              | _ => rfl
        · rfl

/-- **Whether the operand's lookup passes on a state**, in continuation form,
with the state borrowed (`replyRecvEntryLookupOkW_eq`). -/
@[noinline] def replyRecvEntryLookupOkW (tid : SeLe4n.ThreadId) (rh : Bool) (rn : SeLe4n.ObjId) (rg
    : UInt64) (rz : UInt8)
    (capAddr : SeLe4n.CPtr) (st : @& SystemState) : Bool :=
  replyRecvSlotK (rootOfWords rh rn rg rz) capAddr st (fun _ _ _ _ => false) (fun _ => false)
    fun cap => !receiveGateRefuses .replyRecv tid st cap

theorem replyRecvEntryLookupOkW_eq (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (capAddr : SeLe4n.CPtr) (st :
        SystemState)
    (hSid : decoded.operation = .replyRecv) :
    replyRecvEntryLookupOkW tid rh rn rg rz capAddr st =
      replyRecvEntryLookupOk decoded (replyRecvOperandGate tid (rootOfWords rh rn rg rz) capAddr)
          st := by
  unfold replyRecvEntryLookupOkW replyRecvEntryLookupOk
  rw [replyRecvSlotK_eq tid, hSid]
  unfold operationOperandLookup operationExtraCapCount
  dsimp only [operationReceivesOnCap]
  erw [show (if true = true then 0 else decoded.msgInfo.extraCaps) = 0 from rfl,
    callerExtraCapsFault?_zero]
  cases hR : syscallResolveCap (replyRecvOperandGate tid (rootOfWords rh rn rg rz) capAddr) st with
  | error e => cases e <;> rfl
  | ok p =>
    obtain ⟨cap, _⟩ := p
    unfold replyRecvOperandGate
    dsimp only
    cases receiveGateRefuses .replyRecv tid st cap <;> rfl

/-- The refusal a reply-receive's after-reply route hands on, its reply
capability's own failed lookup told apart (`replyLookupRefusalW`), as a report:
the capability fault at the reply capability's address where the refusal is
that lookup's failure, the refusal itself under kind `1` otherwise. -/
@[inline] def replyRecvAfterReplyReplyW (tid : SeLe4n.ThreadId) (replyAddr : SeLe4n.CPtr) :
    Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SystemState → SystemState :=
  replyLookupRefusalW true tid replyAddr (entryReportPushErrorW 1)
    (entryReportPushLookupAtW replyAddr.word)

theorem replyRecvAfterReplyReplyW_eq (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult)
    (gate : SyscallGate) (hSid : decoded.operation = .replyRecv) (hG : gate.callerId = tid)
    (ke : KernelError) (s : SystemState) :
    replyRecvAfterReplyReplyW tid decoded.replyCPtr ke.toDiscriminant (ke.payloadWord 0)
        (ke.payloadWord 1) (ke.payloadWord 2) (ke.payloadWord 3) (ke.payloadWord 4) s =
      match receiveReplyFaults { gate with cspaceRootCap := callerCspaceRoot s tid } decoded s ke with
      | some (replyAddr, lf) => entryReportLookupFor replyAddr (.failedLookup false lf) s
      | none => entryReportResolved (.error (ke, s)) := by
  have h := congrFun (liftReport_replyLookupRefusalW true tid decoded.replyCPtr (entryReportPushOk 1)
    (entryReportPushErrorW 1) (entryReportPushLookupAtW decoded.replyCPtr.word)
    (entryReportLookupAt decoded.replyCPtr.word) (fun _ _ => rfl)) (.error (ke, s))
  unfold replyRecvAfterReplyReplyW
  refine h.trans ?_
  rw [liftReport_entryReportResolved]
  unfold receiveReplyFaults receiveReplyFault? receiveReplyAddr?
  rw [hSid]
  dsimp only
  have hC : lookupReplyCap { { gate with cspaceRootCap := callerCspaceRoot s tid } with
      capAddr := decoded.replyCPtr } s =
      lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) decoded.replyCPtr) s :=
    lookupReplyCap_congr _ _ hG rfl rfl
  rw [hC]
  cases ke with
  | failedLookup w lf =>
    cases w with
    | true =>
      unfold replyLookupRefusal
      dsimp -failIfUnchanged only
      cases lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) decoded.replyCPtr) s with
      | ok _ => rfl
      | error lf' =>
        dsimp only
        rw [ite_eq_right (by simp)]
        rfl
    | false =>
      unfold replyLookupRefusal
      dsimp -failIfUnchanged only
      cases lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) decoded.replyCPtr) s with
      | ok _ => rfl
      | error lf' =>
        dsimp only
        by_cases hE : lf' = lf
        · subst hE
          rw [ite_eq_left rfl, ite_eq_left rfl]
          rfl
        · rw [ite_eq_right hE, ite_eq_right (fun h => hE (KernelError.failedLookup.inj h).2.symm)]
          rfl
  | _ =>
    unfold replyLookupRefusal
    dsimp -failIfUnchanged only
    cases lookupReplyCap (replyCapGate tid (callerCspaceRoot s tid) decoded.replyCPtr) s with
    | ok _ => rfl
    | error lf' => dsimp only; rw [ite_eq_right (by simp)]

/-- **The after-reply route's outcome, on words** (`replyRecvAfterReplyOutcomeOf`
into the routed arm's reports): where the operand's lookup passed on the entry
state, the refusal with its reply capability's own failed lookup told apart;
otherwise the operand's lookup re-read on the refusal's state, in continuation
form, its failure reported at the operand's address where it is the refusal.
Out of line, the refusal its words and the state owned. -/
@[noinline] def replyRecvAfterReplyOutcomeW (tid : SeLe4n.ThreadId) (rh : Bool) (rn : SeLe4n.ObjId)
    (rg : UInt64) (rz : UInt8)
    (capAddr replyAddr : SeLe4n.CPtr) (entryOk : Bool) (d : Nat) (w0 w1 w2 w3 w4 : UInt64)
    (s : SystemState) : SystemState :=
  if entryOk then replyRecvAfterReplyReplyW tid replyAddr d w0 w1 w2 w3 w4 s
  else
    replyRecvSlotK (rootOfWords rh rn rg rz) capAddr s
      (fun t a b c =>
        if KernelError.lookupRefusalMatches t a b c d w0 w1 w2 w3 w4 then entryReportLookupAtW capAddr t a b c s
        else replyRecvAfterReplyReplyW tid replyAddr d w0 w1 w2 w3 w4 s)
      (fun _ =>
        if (KernelError.invalidCapability 0).matchesWords d w0 w1 w2 w3 w4 then
          entryReportPushErrorW 2 d w0 w1 w2 w3 w4 s
        else replyRecvAfterReplyReplyW tid replyAddr d w0 w1 w2 w3 w4 s)
      fun cap =>
        if receiveGateRefuses .replyRecv tid s cap &&
            (KernelError.invalidCapability 0).matchesWords d w0 w1 w2 w3 w4 then
          entryReportPushErrorW 2 d w0 w1 w2 w3 w4 s
        else replyRecvAfterReplyReplyW tid replyAddr d w0 w1 w2 w3 w4 s

theorem replyRecvAfterReplyOutcomeW_eq (tid : SeLe4n.ThreadId) (rh : Bool) (rn : SeLe4n.ObjId) (rg
    : UInt64) (rz : UInt8)
    (capAddr : SeLe4n.CPtr) (decoded : SyscallDecodeResult) (hSid : decoded.operation = .replyRecv)
    (entryOk : Bool) (ke : KernelError) (s : SystemState) :
    replyRecvAfterReplyOutcomeW tid rh rn rg rz capAddr decoded.replyCPtr entryOk ke.toDiscriminant
        (ke.payloadWord 0) (ke.payloadWord 1) (ke.payloadWord 2) (ke.payloadWord 3)
        (ke.payloadWord 4) s =
      replyRecvAfterReplyOutcomeOf tid decoded (replyRecvOperandGate tid (rootOfWords rh rn rg rz)
          capAddr) entryOk
        entryReportResolved entryReportLookupFor (.error (ke, s)) := by
  have hW := replyRecvAfterReplyReplyW_eq tid decoded (replyRecvOperandGate tid (rootOfWords rh rn
      rg rz) capAddr) hSid
    rfl ke s
  unfold replyRecvAfterReplyOutcomeW replyRecvAfterReplyOutcomeOf
  dsimp only
  cases entryOk
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hW]
    unfold replyRecvSlotK operationOperandLookup syscallResolveCap SyscallGate.lookupSlot
    rw [hSid]
    dsimp only [operationExtraCapCount, operationReceivesOnCap, replyRecvOperandGate]
    erw [ite_eq_left rfl, callerExtraCapsFault?_zero]
    have hIC : ∀ (k : SystemState),
        (if (KernelError.invalidCapability 0).matchesWords ke.toDiscriminant (ke.payloadWord 0)
            (ke.payloadWord 1) (ke.payloadWord 2) (ke.payloadWord 3) (ke.payloadWord 4) = true then
          entryReportPushErrorW 2 ke.toDiscriminant (ke.payloadWord 0) (ke.payloadWord 1)
            (ke.payloadWord 2) (ke.payloadWord 3) (ke.payloadWord 4) s
        else k) =
        (if KernelError.invalidCapability 0 = ke then
          entryReportLookupFor capAddr (KernelError.invalidCapability 0) s else k) := by
      intro k
      by_cases hE : KernelError.invalidCapability 0 = ke
      · subst hE; rw [ite_eq_left ((KernelError.matchesWords_iff _ _).mpr rfl), ite_eq_left rfl]; rfl
      · rw [ite_eq_right (fun h => hE ((KernelError.matchesWords_iff _ _).mp h)), ite_eq_right hE]
    have hFL : ∀ (f : LookupFault) (k : SystemState),
        (if KernelError.lookupRefusalMatches (f.word 0) (f.word 1) (f.word 2) (f.word 3) ke.toDiscriminant
            (ke.payloadWord 0) (ke.payloadWord 1) (ke.payloadWord 2) (ke.payloadWord 3)
            (ke.payloadWord 4) = true then
          entryReportLookupAtW capAddr (f.word 0) (f.word 1) (f.word 2) (f.word 3) s else k) =
        (if KernelError.failedLookup false f = ke then
          entryReportLookupFor capAddr (KernelError.failedLookup false f) s else k) := by
      intro f k
      rw [KernelError.lookupRefusalMatches_eq]
      by_cases hE : KernelError.failedLookup false f = ke
      · subst hE
        rw [ite_eq_left ((KernelError.matchesWords_iff _ _).mpr rfl), ite_eq_left rfl,
          entryReportLookupAtW_eq, LookupFault.ofWords_word]
        rfl
      · rw [ite_eq_right (fun h => hE ((KernelError.matchesWords_iff _ _).mp h)), ite_eq_right hE]
    generalize rootOfWords rh rn rg rz = root?
    cases root? with
    | none => exact hFL .invalidRoot _
    | some root =>
      dsimp only
      rw [lookupSlotFromK_eq]
      cases lookupSlotFrom root capAddr s with
      | error f => exact hFL f _
      | ok ref =>
        dsimp only
        cases SystemState.lookupSlotCap s ref with
        | none => exact hIC _
        | some cap =>
          dsimp only
          cases hRes : SeLe4n.Kernel.capTargetsReservedKernelObject cap
          · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
            dsimp only
            obtain ⟨g, hg⟩ : ∃ g, receiveGateRefuses .replyRecv tid s cap = g := ⟨_, rfl⟩
            simp only [hg]
            cases g
            · rw [Bool.false_and, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
            · rw [Bool.true_and, ite_eq_left rfl]
              exact hIC _
          · rw [ite_eq_left rfl, ite_eq_left rfl]
            exact hIC _
  · rw [ite_eq_left rfl, ite_eq_left rfl, hW]

/-- **The nothing-received outcome over an arm's pop** (`replyRecvNothingReceived`
on what the arm's pop returns, `ReplyRecvArm.returned`): the donated arm's
holder descheduled keeping the core; every
other arm the walk alone.  Nothing is built for the pop's return. -/
@[inline] def replyRecvNothingReceivedArm (arm : ReplyRecvArm) (tid : SeLe4n.ThreadId)
    (core : CoreId) (stA : SystemState) : SystemState :=
  match arm with
  | .donated =>
    (descheduleKeepingCurrentOnCore stA tid core)
  | _ => stA

theorem replyRecvNothingReceivedArm_eq (arm : ReplyRecvArm) (scId : SeLe4n.SchedContextId)
    (tid : SeLe4n.ThreadId) (core : CoreId) (stA : SystemState) :
    replyRecvNothingReceivedArm arm tid core stA =
      replyRecvNothingReceived core (arm.returned scId tid) stA := by
  cases arm <;> rfl

/-- The decode the after-reply route's specification reads, from the routed
operands, its message words the long reply's where `long`. -/
@[inline] noncomputable def replyRecvAfterReplyDecode (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (rf : SeLe4n.RegisterFile) (long : Bool) (len extraCaps label : Nat) (st : SystemState) :
    SyscallDecodeResult :=
  replyRecvRoutedDecode capAddr
    (cond long (longReplyRegs st tid rf len) (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf))
    (replyRecvReplyAddr rf) len extraCaps label

/-- A caller whose frame routes as a reply-receive asks for the count its
message-info word names. -/
theorem replyFrameCounted_of_routedReplyRecv {st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} {op : Nat} {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRt : Architecture.RegisterDecode.registerRoutedSyscall op SeLe4n.arm64DefaultLayout
      tcb.registerContext 32 = .replyRecv capAddr mi) :
    ReplyFrameCounted st tid := by
  obtain ⟨d, hD, hId, -⟩ :=
    Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecv st tid _ _ _
      capAddr mi hRt
  exact ReplyFrameCounted.of_decode (frameOf hObj) hD (by rw [hId]; rfl)

/-- As `replyFrameCounted_of_routedReplyRecv`, for a long reply-receive. -/
theorem replyFrameCounted_of_routedReplyRecvLong {st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} {op : Nat} {capAddr : SeLe4n.CPtr} {mi : MessageInfo}
    (hObj : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRt : Architecture.RegisterDecode.registerRoutedSyscall op SeLe4n.arm64DefaultLayout
      tcb.registerContext 32 = .replyRecvLong capAddr mi) :
    ReplyFrameCounted st tid := by
  obtain ⟨-, -, hD⟩ :=
    Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedReplyRecvLong st tid _ _ _
      capAddr mi hRt
  obtain ⟨d, hd⟩ := Architecture.RegisterDecode.mergeOverflowWords_ok st tid _
  rw [hd] at hD
  have hId : d.operation = .replyRecv := by
    unfold Architecture.RegisterDecode.mergeOverflowWords at hd
    split at hd
    · dsimp only at hd
      split at hd <;> cases hd <;> rfl
    · cases hd; rfl
  exact ReplyFrameCounted.of_decode (frameOf hObj) hD (by rw [hId]; rfl)


/-- **An answering reply names its caller**: the reply object a reply-receive
answers records the caller it answers, the replier may flow to it, and the
reply delivers no badge. -/
theorem replyRecvAnsweringReply?_answers {ctx : LabelingContext} {gate : SyscallGate}
    {decoded : SyscallDecodeResult} {tid : SeLe4n.ThreadId} {st : SystemState}
    {rid : SeLe4n.ReplyId} {c : SeLe4n.ThreadId} {badge : Option SeLe4n.Badge} {grant : Bool}
    (h : replyRecvAnsweringReply? ctx gate decoded tid st = some (rid, c, badge, grant)) :
    replyAnsweredCaller? st rid = some c ∧
      securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true ∧ badge = none := by
  unfold replyRecvAnsweringReply? at h
  split at h
  · cases h
  split at h
  · next rid' c' b' g' hRes =>
    split at h
    · next hA =>
      cases h
      unfold resolveReplyRecvReply at hRes
      split at hRes
      · cases hRes
      · split at hRes
        · next c'' hC =>
          cases hRes
          exact ⟨hC, ((Bool.and_eq_true _ _).mp hA).1, rfl⟩
        · cases hRes
    · cases h
  · cases h

/-- What a long reply-receive's routing gives its after-reply route: the frame
routes as a long reply-receive of the message it names, every overflow slot it
counts reads, and the caller's TCB holds the register file it was decoded
from. -/
def ReplyRecvLongRouted (st : SystemState) (tid : SeLe4n.ThreadId) (rf : SeLe4n.RegisterFile)
    (len extraCaps label : Nat) : Prop :=
  ∃ op capAddr mi, Architecture.RegisterDecode.registerRoutedSyscall op SeLe4n.arm64DefaultLayout
      rf 32 = .replyRecvLong capAddr mi ∧
    mi.length = len ∧ mi.extraCaps = extraCaps ∧ mi.label = label ∧
    (∀ j, j < len - 4 → ∃ w, Architecture.IpcBufferRead.ipcBufferReadMr st tid j = .ok w) ∧
    (∀ stcb, st.getTcb? tid = some stcb → stcb.registerContext = rf)

/-- **The after-reply route's specification run, written past its signal
branch**: `replyRecvAfterReplyRunWith`, its reply step where the pop is
admitted the reply step's checks on the entry state and its writes
(`replyRecvReplyStepK` over `replyRecvReplyWritten`, or
`replyRecvReplyWrittenLong` where `long`), the receive leg at the code of what
the pop returns (`replyRecvReceiveLegCode`).  It is `replyRecvAfterReplyRunR`
on the route's decode (`replyRecvAfterReplyRunW_eq`); the compiled route runs it
in continuation form (`replyRecvAfterReplyRunK`), so this is the proofs' reading. -/
noncomputable def replyRecvAfterReplyRunW (ctx : LabelingContext)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (capAddr : SeLe4n.CPtr)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (replyGrant : Bool) (rf : SeLe4n.RegisterFile) (long : Bool) : RefusalCarrying Unit := fun st =>
  withTaintWordsAt st tid.toObjId fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
  if receiveCompletesSignal ctx st tid then
    let len := decoded.msgInfo.length
    let label := decoded.msgInfo.label
    let code := cond long
      (replyArmLongRefusalCode ctx rf len label tid executingCore rid SeLe4n.Badge.zero false replyGrant true st)
      (replyArmRefusalCode ctx SeLe4n.arm64DefaultLayout rf len label tid executingCore rid SeLe4n.Badge.zero false
        replyGrant true st)
    if code != 0 then
      .error (replyArmErrorOf code, replyRecvRefusalTaintStep prevCaller
        ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st)
    else
      let st1 := cond long
        (replyArmLongWritten ctx rf len label tid executingCore rid SeLe4n.Badge.zero false replyGrant true st)
        (replyArmWritten ctx SeLe4n.arm64DefaultLayout rf len label tid executingCore rid SeLe4n.Badge.zero false
          replyGrant true st)
      match replyRecvReceiveEndpointR ctx (rootOfWords rh rn rg rz) capAddr tid st1 with
      | .error e =>
        .error (e, replyRecvRefusalTaintStep prevCaller
          ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st1)
      | .ok epId =>
        let sc := boundSignalTaintCode st1 tid
        let so := receiveLegSourceCode st1 epId
        withTaintWordsAt st1 (notifObjOfCode sc) fun n0 n1 n2 n3 n4 n5 n6 n7 nc ns =>
        withTaintWordsAt st1 (threadObjOfCode so) fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
        if receiveCompletesSignal ctx st1 tid && receiverIpcReady st1 tid &&
            completeSignalAdmits st1 tid then
          match completeSignalArm ctx tid (receiverBoundNotification st1 tid) executingCore st1 with
          | .ok ((), s) =>
            .ok ((), joinTaintAt
              (receiveTaintStep sc so tid ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩
                ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s) prevCaller.toObjId ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩)
          | .error e =>
            .error (e, replyRecvRefusalTaintStep prevCaller
              ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st1)
        else
          .ok ((), joinTaintAt
            (receiveTaintStep sc so tid ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩
              ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ st1) prevCaller.toObjId ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩)
  else if replyRecvPopAdmits st rid prevCaller then
    replyRecvReplyStepK prevCaller rid st
      (fun s => cond long
        (replyRecvReplyWrittenLong s tid prevCaller rid replyGrant rf decoded.msgInfo.length
          decoded.msgInfo.label SeLe4n.Badge.zero false
          executingCore)
        (replyRecvReplyWritten s tid prevCaller rid replyGrant SeLe4n.arm64DefaultLayout rf
          decoded.msgInfo.length decoded.msgInfo.label SeLe4n.Badge.zero
          false executingCore))
      (fun e => .error (e, replyRecvRefusalTaintStep prevCaller
        ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st))
      fun code stA =>
      match replyRecvReceiveEndpointR ctx (rootOfWords rh rn rg rz) capAddr tid stA with
      | .error e =>
        .error (e, replyRecvRefusalTaintStep prevCaller
          ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
          (replyRecvNothingReceivedCode executingCore code stA))
      | .ok epId =>
        let sc := boundSignalTaintCode stA tid
        let so := receiveLegSourceCode stA epId
        let aw := senderAwaitsReceiveOfCode stA so
        withTaintWordsAt stA (notifObjOfCode sc) fun n0 n1 n2 n3 n4 n5 n6 n7 nc ns =>
        withTaintWordsAt stA (threadObjOfCode so) fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
        match replyRecvReceiveLegCode epId tid rid executingCore code stA with
        | .error (e, s) =>
          .error (e, replyRecvRefusalTaintStep prevCaller
            ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
            (receiveLegRefusalTaintStep so aw tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s))
        | .ok ((), s) =>
          .ok ((), joinTaintAt
            (receiveTaintStep sc so tid ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩
              ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s) prevCaller.toObjId
              ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩)
  else
    .error (.invalidArgument 0, replyRecvRefusalTaintStep prevCaller
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st)

/-- A function of the reply step's answer is the reply step into that function
of each continuation. -/
theorem replyRecvReplyStepK_comp {β γ : Type} (f : β → γ) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (st : SystemState) (write : SystemState → SystemState)
    (kErr : KernelError → β) (kOk : UInt32 → SystemState → β) :
    f (replyRecvReplyStepK c rid st write kErr kOk) =
      replyRecvReplyStepK c rid st write (fun e => f (kErr e)) (fun x s => f (kOk x s)) := by
  unfold replyRecvReplyStepK
  repeat' split
  all_goals rfl

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The written run in continuation form** (`replyRecvAfterReplyRunW` under
`liftReport`, `replyRecvAfterReplyRunK_eq`): its result handed to `kOk`, and each
refusal to `kErr` as its discriminant and payload words.  The receive's endpoint
read hands its refusal on through `replyRecvReceiveEndpointK`, so no lookup
refusal is built. -/
@[inline] def replyRecvAfterReplyRunK {β : Type} (ctx : LabelingContext)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (capAddr : SeLe4n.CPtr)
    (len label : Nat) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (replyGrant : Bool) (rf : SeLe4n.RegisterFile) (long : Bool) (kOk : SystemState → β)
    (kErr : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SystemState → β)
    (st : SystemState) : β :=
  withTaintWordsAt st tid.toObjId fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
  if receiveCompletesSignal ctx st tid then
    let code := cond long
      (replyArmLongRefusalCode ctx rf len label tid executingCore rid SeLe4n.Badge.zero false replyGrant true st)
      (replyArmRefusalCode ctx SeLe4n.arm64DefaultLayout rf len label tid executingCore rid SeLe4n.Badge.zero false
        replyGrant true st)
    if code != 0 then
      let e := replyArmErrorOf code
      kErr e.toDiscriminant (e.payloadWord 0) (e.payloadWord 1) (e.payloadWord 2) (e.payloadWord 3)
        (e.payloadWord 4) (replyRecvRefusalTaintStep prevCaller
          ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st)
    else
      let st1 := cond long
        (replyArmLongWritten ctx rf len label tid executingCore rid SeLe4n.Badge.zero false replyGrant true st)
        (replyArmWritten ctx SeLe4n.arm64DefaultLayout rf len label tid executingCore rid SeLe4n.Badge.zero false
          replyGrant true st)
      replyRecvReceiveEndpointK ctx (rootOfWords rh rn rg rz) capAddr tid st1
        (fun d w0 w1 w2 w3 w4 => kErr d w0 w1 w2 w3 w4 (replyRecvRefusalTaintStep prevCaller
          ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st1))
        fun epId =>
        let sc := boundSignalTaintCode st1 tid
        let so := receiveLegSourceCode st1 epId
        withTaintWordsAt st1 (notifObjOfCode sc) fun n0 n1 n2 n3 n4 n5 n6 n7 nc ns =>
        withTaintWordsAt st1 (threadObjOfCode so) fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
        if receiveCompletesSignal ctx st1 tid && receiverIpcReady st1 tid &&
            completeSignalAdmits st1 tid then
          match completeSignalArm ctx tid (receiverBoundNotification st1 tid) executingCore st1 with
          | .ok ((), s) =>
            kOk (joinTaintAt
              (receiveTaintStep sc so tid ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩
                ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s) prevCaller.toObjId ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩)
          | .error e =>
            kErr e.toDiscriminant (e.payloadWord 0) (e.payloadWord 1) (e.payloadWord 2)
              (e.payloadWord 3) (e.payloadWord 4) (replyRecvRefusalTaintStep prevCaller
                ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st1)
        else
          kOk (joinTaintAt
            (receiveTaintStep sc so tid ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩
              ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ st1) prevCaller.toObjId ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩)
  else if replyRecvPopAdmits st rid prevCaller then
    replyRecvReplyStepK prevCaller rid st
      (fun s => cond long
        (replyRecvReplyWrittenLong s tid prevCaller rid replyGrant rf len
          label SeLe4n.Badge.zero false
          executingCore)
        (replyRecvReplyWritten s tid prevCaller rid replyGrant SeLe4n.arm64DefaultLayout rf
          len label SeLe4n.Badge.zero
          false executingCore))
      (fun e => kErr e.toDiscriminant (e.payloadWord 0) (e.payloadWord 1) (e.payloadWord 2)
        (e.payloadWord 3) (e.payloadWord 4) (replyRecvRefusalTaintStep prevCaller
          ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st))
      fun code stA =>
      replyRecvReceiveEndpointK ctx (rootOfWords rh rn rg rz) capAddr tid stA
        (fun d w0 w1 w2 w3 w4 => kErr d w0 w1 w2 w3 w4 (replyRecvRefusalTaintStep prevCaller
          ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
          (replyRecvNothingReceivedCode executingCore code stA)))
        fun epId =>
        let sc := boundSignalTaintCode stA tid
        let so := receiveLegSourceCode stA epId
        let aw := senderAwaitsReceiveOfCode stA so
        withTaintWordsAt stA (notifObjOfCode sc) fun n0 n1 n2 n3 n4 n5 n6 n7 nc ns =>
        withTaintWordsAt stA (threadObjOfCode so) fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
        match replyRecvReceiveLegCode epId tid rid executingCore code stA with
        | .error (e, s) =>
          kErr e.toDiscriminant (e.payloadWord 0) (e.payloadWord 1) (e.payloadWord 2)
            (e.payloadWord 3) (e.payloadWord 4) (replyRecvRefusalTaintStep prevCaller
              ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
              (receiveLegRefusalTaintStep so aw tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s))
        | .ok ((), s) =>
          kOk (joinTaintAt
            (receiveTaintStep sc so tid ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩
              ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s) prevCaller.toObjId
              ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩)
  else
    let e := KernelError.invalidArgument 0
    kErr e.toDiscriminant (e.payloadWord 0) (e.payloadWord 1) (e.payloadWord 2) (e.payloadWord 3)
      (e.payloadWord 4) (replyRecvRefusalTaintStep prevCaller
        ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ st)

/-- The continuation form is the written run, its result taken apart
(`liftReport`). -/
theorem replyRecvAfterReplyRunK_eq {β : Type} (ctx : LabelingContext)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (capAddr : SeLe4n.CPtr)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (replyGrant : Bool) (rf : SeLe4n.RegisterFile) (long : Bool) (kOk : SystemState → β)
    (kErr : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SystemState → β)
    (st : SystemState) :
    replyRecvAfterReplyRunK ctx rh rn rg rz capAddr decoded.msgInfo.length decoded.msgInfo.label
        tid executingCore rid prevCaller replyGrant rf long kOk kErr st =
      liftReport kOk kErr (replyRecvAfterReplyRunW ctx rh rn rg rz capAddr decoded tid
        executingCore rid prevCaller replyGrant rf long st) := by
  unfold replyRecvAfterReplyRunK replyRecvAfterReplyRunW
  simp only [withTaintWordsAt_eq, replyRecvReceiveEndpointK_eq, replyRecvReceiveEndpointR_eq]
  split
  · split
    · rfl
    · generalize replyRecvReceiveEndpoint ctx _ tid _ = r
      cases r with
      | error e => rfl
      | ok epId =>
        dsimp only
        split
        · split <;> rfl
        · rfl
  · split
    · rw [replyRecvReplyStepK_comp (liftReport kOk kErr)]
      congr 1
      · funext code stA
        generalize replyRecvReceiveEndpoint ctx _ tid stA = r
        cases r with
        | error e => rfl
        | ok epId =>
          dsimp only
          split <;> rfl
    · rfl

/-- **The written run is the specification's** on the route's decode: a reply
of at most four words in the registers from a replier whose frame asks for the
count its message-info word names, or a long one of at most the message
registers from a replier holding a TCB that asks for its routed count. -/
theorem replyRecvAfterReplyRunW_eq (ctx : LabelingContext) (rh : Bool) (rn : SeLe4n.ObjId)
    (rg : UInt64) (rz : UInt8) (recvAddr capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId) (grant : Bool)
    (rf : SeLe4n.RegisterFile) (long : Bool) (len extraCaps label : Nat) (st : SystemState)
    (hShort : long = false → ReplyFrameCounted st tid)
    (hLong : long = true → 4 ≤ len ∧ len ≤ maxMessageRegisters ∧
      (st.getTcb? tid).isSome = true ∧ ∀ stcb, st.getTcb? tid = some stcb →
        replyCapRequest st tid true = frameCapRequestOf st stcb (routedExtraCaps rf))
    (hLongW : long = true → ReplyRecvLongRouted st tid rf len extraCaps label)
    (hAns : replyAnsweredCaller? st rid = some c)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true) :
    replyRecvAfterReplyRunW ctx rh rn rg rz recvAddr
        (replyRecvAfterReplyDecode capAddr tid rf long len extraCaps label st) tid executingCore rid c grant rf long st =
      replyRecvAfterReplyRunR ctx
        (replyRecvOperandGate tid (rootOfWords rh rn rg rz) recvAddr) (replyRecvAfterReplyDecode capAddr tid rf long len extraCaps
        label st) tid executingCore rid c none grant st := by
  unfold replyRecvAfterReplyRunR replyRecvAfterReplyRunWith replyRecvAfterReplyRunW
  simp only [replyRecvReceiveEndpointR_eq]
  generalize replyRecvOperandGate tid (rootOfWords rh rn rg rz) recvAddr = gate
  rw [replyRecvAnsweringReceiveLegS_eq_legC]
  rw [withTaintWordsAt_eq, withTaintWordsAt_eq]
  by_cases hSig : receiveCompletesSignal ctx st tid = true
  · rw [ite_eq_left hSig, ite_eq_left hSig]
    cases long with
    | false =>
      have hRq := hShort rfl
      unfold replyRecvAfterReplyDecode replyRecvRoutedDecode
      dsimp only [Bool.cond_false]
      have hExtR : Architecture.RegisterDecode.extractMessageRegisters
          (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf)
          { length := len, extraCaps := extraCaps, label := label } =
          Architecture.regMessageBody SeLe4n.arm64DefaultLayout rf len := rfl
      rw [hExtR]
      have h := endpointReplyArmCheckedR_eq_transfer ctx SeLe4n.arm64DefaultLayout rf len label
        tid executingCore rid c grant st hAns hFlow (Nat.le_refl _) hRq
      unfold endpointReplyArmCheckedR at h
      dsimp only at h
      by_cases hc : (replyArmRefusalCode ctx SeLe4n.arm64DefaultLayout rf len label tid
          executingCore rid SeLe4n.Badge.zero false grant true st != 0) = true
      · rw [ite_eq_left hc] at h ⊢
        split at h
        · cases h
        · next e heq =>
          rw [heq]
          simp only [Except.error.injEq, Prod.mk.injEq] at h
          rw [h.1]
      · rw [ite_eq_right hc] at h ⊢
        split at h
        · next r heq =>
          rw [heq]
          simp only [Except.ok.injEq] at h
          subst h
          rfl
        · cases h
    | true =>
      obtain ⟨hGe, hMax, -, -⟩ := hLong rfl
      obtain ⟨op, capAddr', mi, hRt, hl, he, hb, hRead, hRf⟩ := hLongW rfl
      subst hl he hb
      unfold replyRecvAfterReplyDecode replyRecvRoutedDecode
      dsimp only [Bool.cond_true]
      have hE : Architecture.RegisterDecode.extractMessageRegisters
          (longReplyRegs st tid rf mi.length)
          { length := mi.length, extraCaps := mi.extraCaps, label := mi.label } =
          longReplyRecvRegs rf st tid mi.length :=
        congrArg IpcMessage.registers (longMessageDecode_message .replyRecv st tid rf capAddr
          { length := mi.length, extraCaps := mi.extraCaps, label := mi.label } none hGe hMax)
      simp only [hE]
      have h := endpointReplyLongArmCheckedR_eq_transfer ctx rf capAddr'
        mi tid executingCore rid c
        grant st hRt hRead hRf hAns hFlow
      unfold endpointReplyLongArmCheckedR at h
      dsimp only at h
      by_cases hc : (replyArmLongRefusalCode ctx rf mi.length mi.label tid executingCore rid
          SeLe4n.Badge.zero false grant true st != 0) = true
      · rw [ite_eq_left hc] at h ⊢
        split at h
        · cases h
        · next e heq =>
          rw [heq]
          simp only [Except.error.injEq, Prod.mk.injEq] at h
          rw [h.1]
      · rw [ite_eq_right hc] at h ⊢
        split at h
        · next r heq =>
          rw [heq]
          simp only [Except.ok.injEq] at h
          subst h
          rfl
        · cases h
  rw [ite_eq_right hSig, ite_eq_right hSig]
  by_cases hA : replyRecvPopAdmits st rid c = false
  · rw [ite_eq_right (by rw [hA]; exact Bool.false_ne_true), ite_eq_right (by rw [hA]; exact Bool.false_ne_true)]
  have hA' : replyRecvPopAdmits st rid c = true := by simpa using hA
  rw [ite_eq_left hA', ite_eq_left hA']
  cases long with
  | false =>
    have hRq := hShort rfl
    unfold replyRecvAfterReplyDecode replyRecvRoutedDecode
    dsimp only [Bool.cond_false]
    rw [replyRecvAnsweringReplyLegR_eq_stepK (layout := SeLe4n.arm64DefaultLayout) (rf := rf)
      (len := len) (badgeWord := SeLe4n.Badge.zero) (badged := false)
      (msg :=
        { registers := Architecture.RegisterDecode.extractMessageRegisters
            (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf)
            { length := len, extraCaps := extraCaps, label := label },
          badge := none })
      (hMsg := rfl) (hA := hA') (hL := Nat.le_refl _) (hRq := hRq)]
    unfold replyRecvReplyStepK
    by_cases h1 : c.isReserved = true
    · simp only [h1, ↓reduceIte]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases st.getTcb? c with
    | none => rfl
    | some ct =>
    dsimp only
    cases ct.ipcState <;> try rfl
    dsimp only
    cases ct.replyObject <;> try rfl
    dsimp only
    split
    · rfl
    · simp only [replyRecvReceiveLegCode_eq, replyRecvNothingReceivedCode_eq]
      rfl
  | true =>
    obtain ⟨hGe, hMax, hTid, hReqOf⟩ := hLong rfl
    obtain ⟨stcb, hS⟩ := Option.isSome_iff_exists.mp hTid
    have hSzL : ¬ (longReplyRecvRegs rf st tid len).size > maxMessageRegisters := by
      rw [longReplyRecvRegs_size rf st tid len hGe]; omega
    unfold replyRecvAfterReplyDecode replyRecvRoutedDecode
    dsimp only [Bool.cond_true]
    have hM : ({ registers :=
                  Architecture.RegisterDecode.extractMessageRegisters (longReplyRegs st tid rf len)
                    { length := len, extraCaps := extraCaps, label := label },
                 badge := none } : IpcMessage) =
        { registers := longReplyRecvRegs rf st tid len, badge := none } := by
      have h := longMessageDecode_message .replyRecv st tid rf capAddr
        { length := len, extraCaps := extraCaps, label := label } none hGe hMax
      exact h
    simp only [hM]
    rw [replyRecvAnsweringReplyLegR_eq_stepKLong (rf := rf) (len := len)
      (badgeWord := SeLe4n.Badge.zero) (badged := false)
      (msg := { registers := longReplyRecvRegs rf st tid len, badge := none })
      (hMsg := rfl) (hA := hA') (hLen := hGe) (hSzL := hSzL) (hS := hS)
      (hReq := hReqOf stcb hS)]
    unfold replyRecvReplyStepK
    by_cases h1 : c.isReserved = true
    · simp only [h1, ↓reduceIte]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases st.getTcb? c with
    | none => rfl
    | some ct =>
    dsimp only
    cases ct.ipcState <;> try rfl
    dsimp only
    cases ct.replyObject <;> try rfl
    dsimp only
    split
    · rfl
    · simp only [replyRecvReceiveLegCode_eq, replyRecvNothingReceivedCode_eq]
      rfl


/-- The receive leg handed the arm's returned context is the word-reading leg
over whether the arm donates: the holder it names is the server either way. -/
theorem replyRecvAnsweringReceiveLegS_returned (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (executingCore : CoreId) (arm : ReplyRecvArm)
    (scId : SeLe4n.SchedContextId) :
    replyRecvAnsweringReceiveLegS epId tid rid executingCore (arm.returned scId tid) =
      replyRecvReceiveLegW epId tid rid executingCore arm.donates tid := by
  rw [replyRecvAnsweringReceiveLegS_eq_legC, replyRecvReceiveLegC_eq_words]
  cases arm <;> rfl

/-- **The after-reply route, compiled** (WS-SX SX38): `replyRecvAfterReplyRunR`
reported (`replyRecvAfterReplyRoute_eq`).  An unfaulted caller answered by a
reply of at most four words that transfers no capability, on a reply arm whose
leg guard passes and a receive that completes no bound notification, takes the
arm's reply leg and pop in place and its frame written into the caller's saved
registers (`replyRecvAnsweringReplyLegR_arm_inPlace`); the receive's endpoint is
then read on that state in continuation form, a refusal taking the
nothing-received outcome and the reply leg's refusal step on words captured
before the reply, then handed on as its words (`replyRecvAfterReplyOutcomeW`).
Every other shape takes the specification's path.  Out of line, the caller's
register file and CSpace root handed in, so the caller's TCB is not held. -/
@[noinline] def replyRecvAfterReplyRouteOn (ctx : LabelingContext) (executingCore : CoreId)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (rf : SeLe4n.RegisterFile)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (long : Bool) (len label :
        Nat) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (grant : Bool) (entryOk : Bool)
    (scCode : UInt32) (home : CoreId) (st : SystemState) : SystemState :=
  let capAddr := SeLe4n.CPtr.ofWord capWord
  let replyAddr := replyRecvReplyAddr rf
  let code := replyRecvAfterReplyLegCode st tid c rid grant
  if !long && decide (Architecture.regMessageLength SeLe4n.arm64DefaultLayout len ≤ 4) &&
      !receiveCompletesSignal ctx st tid && code != 0 then
    withTaintWordsAt st tid.toObjId fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
    let arm := ReplyRecvArm.ofCode code
    let scId : SeLe4n.SchedContextId := ⟨scCode⟩
    let X := arm.pop (storeReplyLegReady st c rid) c tid scId home
    let stA := writeDeliveredFrameIfReady X c
      (Architecture.regMessageFrame SeLe4n.arm64DefaultLayout rf len none)
      (fun _ => X)
    replyRecvReceiveEndpointK ctx (rootOfWords rh rn rg rz) capAddr tid stA
      (fun d w0 w1 w2 w3 w4 =>
        replyRecvAfterReplyOutcomeW tid rh rn rg rz capAddr replyAddr entryOk d w0 w1 w2 w3 w4
          (replyRecvRefusalTaintStep c ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
            (replyRecvNothingReceivedArm arm tid executingCore stA)))
      fun epId =>
        let sc := boundSignalTaintCode stA tid
        let so := receiveLegSourceCode stA epId
        let aw := senderAwaitsReceiveOfCode stA so
        withTaintWordsAt stA (notifObjOfCode sc) fun n0 n1 n2 n3 n4 n5 n6 n7 nc ns =>
        withTaintWordsAt stA (threadObjOfCode so) fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
        match replyRecvReceiveLegW epId tid rid executingCore arm.donates tid stA with
        | .error (e, s) =>
          replyRecvAfterReplyOutcomeW tid rh rn rg rz capAddr replyAddr entryOk e.toDiscriminant
            (e.payloadWord 0) (e.payloadWord 1) (e.payloadWord 2) (e.payloadWord 3)
            (e.payloadWord 4)
            (replyRecvRefusalTaintStep c ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
              (receiveLegRefusalTaintStep so aw tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s))
        | .ok ((), s) =>
          entryReportPushOk 1 (joinTaintAt
            (receiveTaintStep sc so tid ⟨n0, n1, n2, n3, n4, n5, n6, n7, nc, ns⟩
              ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ s) c.toObjId
              ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩)
  else
    replyRecvAfterReplyRunK ctx rh rn rg rz capAddr len label tid executingCore rid
      c grant rf long (entryReportPushOk 1)
      (fun d w0 w1 w2 w3 w4 s =>
        replyRecvAfterReplyOutcomeW tid rh rn rg rz capAddr replyAddr entryOk d w0 w1 w2 w3 w4 s) st

/-- **The after-reply route** (`replyRecvAfterReplyRouteOn`), what it reads of
the entry state after its first write -- the operand's lookup there, the
reply's context head and the caller's home core -- read first and handed in as
words, so the entry state is not held across the writes. -/
@[noinline] def replyRecvAfterReplyRoute (ctx : LabelingContext) (executingCore : CoreId)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (rf : SeLe4n.RegisterFile)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (long : Bool) (len label :
        Nat) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (grant : Bool) (st : SystemState) :
    SystemState :=
  replyRecvAfterReplyRouteOn ctx executingCore tid capWord rf rh rn rg rz long len label
      rid
    c grant (replyRecvEntryLookupOkW tid rh rn rg rz (SeLe4n.CPtr.ofWord capWord) st)
    (replyHeadContextCode st rid) (determineTargetCore st c) st

theorem replyRecvAfterReplyRoute_eq (ctx : LabelingContext) (executingCore : CoreId)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (rf : SeLe4n.RegisterFile)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (long : Bool) (len extraCaps label :
        Nat) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) (grant : Bool) (st : SystemState)
    (hShort : long = false → ReplyFrameCounted st tid)
    (hLong : long = true → 4 ≤ len ∧ len ≤ maxMessageRegisters ∧
      (st.getTcb? tid).isSome = true ∧ ∀ stcb, st.getTcb? tid = some stcb →
        replyCapRequest st tid true = frameCapRequestOf st stcb (routedExtraCaps rf))
    (hLongW : long = true → ReplyRecvLongRouted st tid rf len extraCaps label)
    (hAns : replyAnsweredCaller? st rid = some c)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf c) = true) :
    replyRecvAfterReplyRoute ctx executingCore tid capWord rf rh rn rg rz long len label
        rid c
        grant st =
      liftReport (entryReportPushOk 1)
        (fun d w0 w1 w2 w3 w4 s =>
          replyRecvAfterReplyOutcomeW tid rh rn rg rz (SeLe4n.CPtr.ofWord capWord)
              (replyRecvReplyAddr rf)
            (replyRecvEntryLookupOkW tid rh rn rg rz (SeLe4n.CPtr.ofWord capWord) st) d w0 w1 w2 w3
                w4 s)
        (replyRecvAfterReplyRunR ctx (replyRecvOperandGate tid (rootOfWords rh rn rg rz)
            (SeLe4n.CPtr.ofWord capWord))
          (replyRecvAfterReplyDecode (SeLe4n.CPtr.ofWord capWord) tid rf long len extraCaps label
            st) tid executingCore rid c none grant st) := by
  unfold replyRecvAfterReplyRoute replyRecvAfterReplyRouteOn
  dsimp only
  by_cases hG : (!long && decide (Architecture.regMessageLength SeLe4n.arm64DefaultLayout len ≤ 4) &&
      !receiveCompletesSignal ctx st tid && replyRecvAfterReplyLegCode st tid c rid grant != 0) = true
  · rw [ite_eq_left hG]
    have hG' := hG
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at hG'
    obtain ⟨⟨⟨hLong, hLen⟩, hSig⟩, hCode⟩ := hG'
    subst hLong
    obtain ⟨ct, rp, hAd, hT, hRO, hRp, hF, hIn⟩ := replyRecvAfterReplyLegCode_spec hCode
    have hLeg := replyRecvAnsweringReplyLegR_arm_inPlace
      (ReplyRecvArm.ofCode (replyRecvAfterReplyLegCode st tid c rid grant)) st tid c rid
      SeLe4n.arm64DefaultLayout rf len none grant executingCore ct rp hAd hLen hT hRO hRp hIn
    have hPop := hAd.popAdmits hT hRO
    generalize writeDeliveredFrameIfReady
      ((ReplyRecvArm.ofCode (replyRecvAfterReplyLegCode st tid c rid grant)).pop
        (storeReplyLegReady st c rid)
        c tid ⟨replyHeadContextCode st rid⟩ (determineTargetCore st c)) c
      (Architecture.regMessageFrame SeLe4n.arm64DefaultLayout rf len none)
      (fun _ => (ReplyRecvArm.ofCode (replyRecvAfterReplyLegCode st tid c rid grant)).pop
        (storeReplyLegReady st c rid) c tid ⟨replyHeadContextCode st rid⟩
        (determineTargetCore st c)) = stA at hLeg ⊢
    unfold replyRecvAfterReplyRunR replyRecvAfterReplyRunWith replyRecvAfterReplyDecode replyRecvRoutedDecode
    rw [withTaintWordsAt_eq, withTaintWordsAt_eq]
    dsimp only [Bool.cond_false]
    rw [ite_eq_right (by rw [hSig]; exact Bool.false_ne_true), ite_eq_left hPop,
      replyRecvCallerFaultAnswer?_eq_none _ _ _ _ hF]
    dsimp only [replyRecvLegMessage, Option.isSome_none]
    rw [ite_eq_right Bool.false_ne_true]
    have hLeg' : replyRecvAnsweringReplyLegR none tid rid c
        { registers := Architecture.RegisterDecode.extractMessageRegisters
            (Architecture.regMessageRegs SeLe4n.arm64DefaultLayout rf)
            { length := len, extraCaps := extraCaps, label := label }, badge := none }
        executingCore (replyCapRequest st tid grant) (receiverCapTarget? st c) st =
        .ok ((ReplyRecvArm.ofCode (replyRecvAfterReplyLegCode st tid c rid grant)).returned
          ⟨replyHeadContextCode st rid⟩ tid, stA) := hLeg
    rw [hLeg']
    dsimp only
    rw [replyRecvReceiveEndpointK_eq]
    cases replyRecvReceiveEndpoint ctx (replyRecvOperandGate tid (rootOfWords rh rn rg rz)
        (SeLe4n.CPtr.ofWord capWord))
        tid stA with
    | error e =>
      dsimp only [liftReport]
      rw [replyRecvNothingReceivedArm_eq _ ⟨replyHeadContextCode st rid⟩]
    | ok epId =>
      dsimp only
      rw [withTaintWordsAt_eq, withTaintWordsAt_eq, withTaintWordsAt_eq, withTaintWordsAt_eq]
      rw [replyRecvAnsweringReceiveLegS_returned]
      cases replyRecvReceiveLegW epId tid rid executingCore
          (ReplyRecvArm.ofCode (replyRecvAfterReplyLegCode st tid c rid grant)).donates tid stA with
      | error es => obtain ⟨e, s⟩ := es; rfl
      | ok r => obtain ⟨u, s⟩ := r; rfl
  · -- The general branch reads only the decode's length and label.
    rw [ite_eq_right hG]
    refine (replyRecvAfterReplyRunK_eq (decoded := replyRecvAfterReplyDecode
        (SeLe4n.CPtr.ofWord capWord) tid rf long len extraCaps label st) ..).trans ?_
    rw [replyRecvAfterReplyRunW_eq ctx rh rn rg rz _ _ tid executingCore rid c grant rf long len
      extraCaps label st hShort hLong hLongW hAns hFlow]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **Whether a reply-receive's reply answers a caller, its answer handed on**
(`replyRecvAnsweringReply?` through the caller's gate, in continuation form):
`k` on the reply object, the caller it answers, the reply's badge and grant
where no extra capability of the reply fails and the reply capability at
`replyWord` resolves to a reply object whose caller the reply answers, `fb`
otherwise.  The reply is resolved once, and nothing is built
(`replyRecvAfterReplyOr_eq`). -/
@[inline] def replyRecvAfterReplyOr {β : Type} (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (replyWord : UInt64) (extraCaps : Nat) (st : SystemState) (fb : Unit → β)
    (k : SeLe4n.ReplyId → SeLe4n.ThreadId → Option SeLe4n.Badge → Bool → β) : β :=
  callerExtraCapsFailK st tid extraCaps (fun _ => fb ()) fun _ =>
    resolveReplyRecvK st tid (SeLe4n.CPtr.ofWord replyWord)
      (fun c => replyRecvReplyAnswers ctx st tid c) (fun _ => fb ()) (fun _ => fb ())
      (fun _ rid c b g => k rid c b g)

theorem replyRecvAfterReplyOr_eq {β : Type} (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (tcb : TCB) (st : SystemState)
    (replyWord : UInt64) (fb : Unit → β)
    (k : SeLe4n.ReplyId → SeLe4n.ThreadId → Option SeLe4n.Badge → Bool → β)
    (hT : st.getObject? tid.toObjId = some (.tcb tcb))
    (hW : decoded.replyCPtr = SeLe4n.CPtr.ofWord replyWord) :
    replyRecvAfterReplyOr ctx tid replyWord decoded.msgInfo.extraCaps st fb k =
      match replyRecvAnsweringReply? ctx (replyRecvCallerGate decoded tid tcb) decoded tid st with
      | some (rid, c, b, g) => k rid c b g
      | none => fb () := by
  unfold replyRecvAfterReplyOr replyRecvAnsweringReply?
  rw [callerExtraCapsFailK_eq]
  cases callerExtraCapsFault? st tid decoded.msgInfo.extraCaps with
  | some _ => rfl
  | none =>
    dsimp only
    rw [resolveReplyRecvK_eq_of st tid _ _ _ _ _ (fun rid c b g => k rid c b g)
        (fun _ _ _ _ _ _ => rfl),
      ← hW, resolveReplyRecvReplyR_eq st tid (replyRecvCallerGate decoded tid tcb) decoded rfl
        (by simp only [replyRecvCallerGate, callerCspaceRoot, hT])]
    cases resolveReplyRecvReply (replyRecvCallerGate decoded tid tcb) decoded st with
    | error e => rfl
    | ok r =>
      cases r with
      | none => rfl
      | some q =>
        obtain ⟨rid, c, b, g⟩ := q
        dsimp only
        cases replyRecvReplyAnswers ctx st tid c <;> rfl

/-- The after-reply route's run reads the root's words as the root. -/
theorem replyRecvAfterReplyRunR_rootOfWords (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (r : Option Capability) (a : SeLe4n.CPtr) :
    replyRecvAfterReplyRunR ctx (replyRecvOperandGate tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r)) a) =
      replyRecvAfterReplyRunR ctx (replyRecvOperandGate tid r a) := by
  funext decoded t core rid c badge grant st
  unfold replyRecvAfterReplyRunR replyRecvAfterReplyRunWith
  simp only [replyRecvReceiveEndpoint_rootOfWords]

/-- Whether the operand's lookup passes is read of the root's words as of the
root. -/
theorem replyRecvEntryLookupOk_rootOfWords (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (r : Option Capability) (a : SeLe4n.CPtr) (st : SystemState) :
    replyRecvEntryLookupOk decoded (replyRecvOperandGate tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r)) a) st =
      replyRecvEntryLookupOk decoded (replyRecvOperandGate tid r a) st := by
  unfold replyRecvEntryLookupOk
  rw [operationOperandLookup_rootOfWords]

/-- The route's outcome is told apart at the root's words as at the root. -/
theorem replyRecvAfterReplyOutcomeOf_rootOfWords {β : Type} (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (r : Option Capability) (a : SeLe4n.CPtr) (ok : Bool)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SeLe4n.CPtr → KernelError → SystemState → β)
    (x : Except (KernelError × SystemState) (Unit × SystemState)) :
    replyRecvAfterReplyOutcomeOf tid decoded (replyRecvOperandGate tid
        (rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r)) a) ok kRes kLook x =
      replyRecvAfterReplyOutcomeOf tid decoded (replyRecvOperandGate tid r a) ok kRes kLook x := by
  unfold replyRecvAfterReplyOutcomeOf
  simp only [operationOperandLookup_rootOfWords]
  rfl

/-- **The compiled after-reply route is the specification's routed
reply-receive** (`replyRecvRoutedK`) where the entry's order is refused
(`replyRecvRefusedOnEntry?`) on a running caller, its root and register file
the caller's.  Unconditional in the route. -/
theorem replyRecvAfterReplyRoute_routedK (ctx : LabelingContext)
    (executingCore : CoreId) (tid : SeLe4n.ThreadId) (capWord : UInt64) (tcb : TCB)
    (long : Bool) (len extraCaps label : Nat) (st : SystemState) (gate : SyscallGate)
    (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId) (badge : Option SeLe4n.Badge) (grant : Bool)
    (k : SystemState)
    (hT : st.getObject? tid.toObjId = some (.tcb tcb))
    (hR : replyRecvRefusedOnEntry? ctx
      (replyRecvAfterReplyDecode (SeLe4n.CPtr.ofWord capWord) tid tcb.registerContext long len
        extraCaps label st) tid st = some (gate, rid, c, badge, grant))
    (hCur : (st.scheduler.currentOnCore executingCore).isEqSome tid = true)
    (hShort : long = false → ReplyFrameCounted st tid)
    (hLong : long = true → 4 ≤ len ∧ len ≤ maxMessageRegisters ∧
      (st.getTcb? tid).isSome = true ∧ ∀ stcb, st.getTcb? tid = some stcb →
        replyCapRequest st tid true = frameCapRequestOf st stcb
          (routedExtraCaps tcb.registerContext))
    (hLongW : long = true → ReplyRecvLongRouted st tid tcb.registerContext len extraCaps label) :
    replyRecvAfterReplyRoute ctx executingCore tid capWord tcb.registerContext
        (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
        (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
        long len label rid c grant st =
      replyRecvRoutedK ctx
        (replyRecvAfterReplyDecode (SeLe4n.CPtr.ofWord capWord) tid tcb.registerContext long len
          extraCaps label st) tid executingCore st entryReportResolved entryReportLookupFor k := by
  obtain ⟨tcb', -, hT', hG, hA, -⟩ := replyRecvRefusedOnEntry?_some hR
  rw [hT] at hT'
  cases hT'
  have hGate : replyRecvCallerGate (replyRecvAfterReplyDecode (SeLe4n.CPtr.ofWord capWord) tid
      tcb.registerContext long len extraCaps label st) tid tcb =
      replyRecvOperandGate tid tcb.cspaceRootCap (SeLe4n.CPtr.ofWord capWord) := rfl
  obtain ⟨hAns, hFlow, rfl⟩ := replyRecvAnsweringReply?_answers hA
  rw [replyRecvAfterReplyRoute_eq (hShort := hShort) (hLong := hLong) (hLongW := hLongW)
    (hAns := hAns) (hFlow := hFlow), replyRecvAfterReplyRunR_rootOfWords]
  unfold replyRecvRoutedK
  rw [hR]
  dsimp only
  rw [replyRecvAfterReplyOutcome_eq_of]
  unfold replyRecvRoutedR
  rw [hR]
  dsimp only
  rw [hCur, Bool.not_true, ite_eq_right Bool.false_ne_true,
    replyRecvAfterReplyRunR_eq (replyRecvReplyLegEdges_of_answering hT (hG ▸ hA)), hG, hGate,
    ← replyRecvEntryLookupOk_rootOfWords, ← replyRecvEntryLookupOkW_eq _ tid _ _ _ _ _ st rfl]
  rcases replyRecvAnsweringThenR ctx (replyRecvReceiveEndpoint ctx (replyRecvOperandGate tid
      tcb.cspaceRootCap (SeLe4n.CPtr.ofWord capWord)) tid)
      (replyRecvAfterReplyDecode (SeLe4n.CPtr.ofWord capWord) tid
      tcb.registerContext long len extraCaps label st) tid executingCore rid c none grant st with
    ⟨ke, s⟩ | ⟨⟨⟩, s⟩
  · dsimp only [liftReport]
    rw [← replyRecvAfterReplyOutcomeOf_rootOfWords]
    exact replyRecvAfterReplyOutcomeW_eq tid _ _ _ _ (SeLe4n.CPtr.ofWord capWord)
      (replyRecvAfterReplyDecode (SeLe4n.CPtr.ofWord capWord) tid tcb.registerContext long len
        extraCaps label st) rfl _ ke _
  · rfl

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The after-reply route where the reply answers, `fb` where it does not**:
`replyRecvAfterReplyOr` on the reply register's word, continued in the
compiled route (`replyRecvAfterReplyRoute`) on the state it is handed. -/
@[inline] def replyRecvAfterReplyRouted (ctx : LabelingContext) (executingCore : CoreId)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (rf : SeLe4n.RegisterFile)
    (rh : Bool) (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8) (long : Bool) (len extraCaps label :
        Nat) (s : SystemState)
    (fb : Unit → SystemState) : SystemState :=
  replyRecvAfterReplyOr ctx tid (SeLe4n.readRegWord rf SeLe4n.arm64DefaultLayout.replyReg)
    extraCaps s fb fun rid c _ g =>
      replyRecvAfterReplyRoute ctx executingCore tid capWord rf rh rn rg rz long len
          label rid
        c g s

end SeLe4n.Kernel
